import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4309255)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 17043571204103))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646))) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263)))) (.fork (.fork (leaf 4342031) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 15944596496389) (leaf 29139004497941))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293))) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4243733))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 48934106112023))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4342039) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 17044242358287))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 708149458509379421723259224078) (leaf 4325663)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56628003266567))) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 34638307647527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 31339370061833) (leaf 57727649128457)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 34637770711055)))) (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 31339772813363) (.fork (leaf 4325683) (leaf 4374835))) (.fork (leaf 99509359501333) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837))) (.fork (leaf 30239992635415) (.fork (leaf 100609005248535) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 4210999)))) (.fork (.fork (leaf 4325687) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558569))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305)))) (.fork (.fork (leaf 35737953443865) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 69823350956091))) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705591)) (.fork (leaf 69823216705583) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 70927023349823) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (.fork (leaf 46734412128261) (leaf 55530505150469))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)))) (.fork (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4391239) (.fork (leaf 57729259987013) (leaf 57730333745221))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4391243) (leaf 51132458688581))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689952847) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 53331750412365))) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 44535523123217))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 50033618231379) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211027) (leaf 4391251)) (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4325717))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4276567) (leaf 53332287348821))) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 53332287348809))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 48933972287513)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (leaf 50033349713947) (.fork (leaf 67626072694811) (leaf 67626072629275))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 51133398294605) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725718556749) (leaf 68725718556701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718491165) (leaf 70926889394269)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 69825364451407) (leaf 69825364418639))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023611999) (leaf 70925010313305)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801348558915) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 64328209031237) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 56631493189671))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 57731273269289)) (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121)))) (.fork (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4358505) (.fork (leaf 59930565173323) (leaf 67627146567755))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 69826438324303)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 4334095))) (.fork (leaf 64329148555347) (.fork (leaf 67627683438675) (leaf 63228563054643))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64329148440629) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4325749) (leaf 69826975260727))) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 4301323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4391293))) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 70927023824959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889394241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4571527))) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 114912455172233))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198713999) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 79724190736521) (leaf 88520417992845)))) (.fork (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 88520417992721))) (.fork (leaf 114909770817673) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 99516339626117) (leaf 117110136283269))) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4473237))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1005271996146404661023355322390) (leaf 1005271995260933923337441165334)) (.fork (leaf 4407703) (.fork (leaf 4473239) (leaf 87421711769627)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 121506840682651) (.fork (leaf 105014166282395) (leaf 105014032031895)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424097) (leaf 4538785)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 100617059360903))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (leaf 4506027) (.fork (leaf 95119232770093) (leaf 103915460059181))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 131404458746023)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407727) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4571573) (leaf 135802505322675))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 1089462194798065810292098662456))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303955857593) (leaf 4473273)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 4407743)) (.fork (leaf 4555199) (.fork (leaf 106115691421857) (leaf 106115691389089))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197744825) (leaf 141300197744801)) (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 119311307448517) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [106, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)) (.fork (leaf 1124119076801887445821395845190) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 122609976598727) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 131405532684431) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 132505178595529) (leaf 114912858284177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 120410953392339) (leaf 119311441764563)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 121510599237781) (leaf 121510599237717))) (.fork (leaf 134704738771029) (.fork (leaf 121510330671189) (leaf 121510330277973))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 136905641107669) (leaf 139104664395989)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 110, 122, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 136905775325399) (leaf 4407767)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (leaf 136903762026697) (.fork (leaf 1168683104938148213610415063128) (leaf 4473305))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407855771) (.fork (leaf 139103053766869) (leaf 139103053717661)))) (.fork (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4587997) (.fork (leaf 122610245099727) (leaf 4563499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197))) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4473317) (leaf 4588005))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136905372803273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4506095) (leaf 132507192107241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135806129692899) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 139104933028083))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 136905775554793))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956283609) (leaf 136905641238745)) (.fork (leaf 136905641238713) (.fork (leaf 136905641107641) (leaf 136904835801273)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163835))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751857))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 99515533533201) (leaf 100615045177361)))) (.fork (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000722780211))) (.fork (leaf 100617461096501) (.fork (leaf 138000856997941) (leaf 138000991215671))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 26 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 12214255627) (leaf 12885426187)))) (.fork (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 16643981323))))) :=
  ⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) :=
  ⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796))))) :=
  ⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 13825630286)))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 12080930868))))) :=
  ⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 548899) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))) :=
  ⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 0 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 136351119769646) (leaf 138550143057966))))) :=
  ⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 109963377180726))))) :=
  ⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116560447045686) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13422362691))))) :=
  ⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))) :=
  ⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 136353267253326)))) (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 136353804124246))))) :=
  ⟨⟨⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552827412566) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187))) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 2728075) (leaf 2744331)))) (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 1 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169739)))) (.fork (.fork (leaf 4169867) (.fork (leaf 18858770448) (leaf 19127205904))) (.fork (leaf 19932512272) (.fork (leaf 20737818640) (leaf 20872036368))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 13 0 (by decide))⟩⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22482649104) (.fork (leaf 23690608656) (leaf 28925100048)))) (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩,⟨(endpointC h 7 0 38 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2891923))) (.fork (leaf 3121299) (.fork (leaf 3580051) (leaf 3596435))))) :=
  ⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107)))) (.fork (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579))) (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187))))) :=
  ⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971))) (.fork (leaf 2744355) (.fork (leaf 2891811) (leaf 3285027))))) :=
  ⟨⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩,⟨(endpointC h 16 0 38 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285155) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 4071459)))) (.fork (.fork (leaf 4071587) (leaf 4169763)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) :=
  ⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 23690854446) (.fork (leaf 26912079918) (leaf 30133305390)))) (.fork (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34159837230))) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 34159886388))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 22482960438)))) (.fork (.fork (leaf 23690919990) (.fork (leaf 26912145462) (leaf 30133370934))) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18322292800))))) :=
  ⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22483042368)))) (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 26912227392) (.fork (leaf 30133452864) (leaf 33354678336))))) :=
  ⟨⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243))) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))))) :=
  ⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 2891843)))) (.fork (.fork (leaf 2891971) (.fork (leaf 3121219) (leaf 3137603))) (.fork (leaf 3285187) (.fork (leaf 3530819) (leaf 3678275))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 62 0 (by decide))⟩⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137027)))) (.fork (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322358344))) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20335624264))))) :=
  ⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 61 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 22348890184)))) (.fork (.fork (leaf 22483107912) (leaf 23691067464)) (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28925558856))))) :=
  ⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 38 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328212040) (leaf 29462429768)) (.fork (leaf 30133518408) (.fork (leaf 32549437512) (leaf 33354743880)))) (.fork (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))))) :=
  ⟨⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 26 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 49 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691116622) (leaf 26912342094)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (leaf 22080553044) (.fork (leaf 25570213972) (leaf 26912391252))))) :=
  ⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133616724) (leaf 33354842196)) (.fork (leaf 33891713108) (.fork (leaf 34160148564) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (leaf 23691182166) (.fork (leaf 30133633110) (leaf 33354858582))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨(endpointC h 42 0 47 0 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160164950) (leaf 17517445240)) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 19933364344)))) (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 22349283448) (leaf 22483501176))))) :=
  ⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 59 0 1 0 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),⟨(endpointC h 59 0 37 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 28925952120) (.fork (leaf 30133911672) (leaf 30670782584)))) (.fork (.fork (leaf 31073435768) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (leaf 17517478012) (.fork (leaf 18322784380) (leaf 18859655292))))) :=
  ⟨⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 38 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨(endpointC h 61 0 1 0 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19128090748) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22349316220))) (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 23020404860))))) :=
  ⟨⟨⟨(endpointC h 61 0 13 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691493500) (leaf 24094146684)) (.fork (leaf 26912718972) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (leaf 31476121724) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 50 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 26 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩,⟨(endpointC h 61 0 41 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4309255)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646))) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263)))) (.fork (.fork (leaf 4342031) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293))) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4342039) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 708149458509379421723259224078) (leaf 4325663)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56628003266567))) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 34638307647527))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 31339370061833) (leaf 57727649128457)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797)))))) (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 34637770711055)))) (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 31339772813363) (.fork (leaf 4325683) (leaf 4374835))) (.fork (leaf 99509359501333) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837))) (.fork (leaf 30239992635415) (.fork (leaf 100609005248535) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 4210999)))) (.fork (.fork (leaf 4325687) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305)))) (.fork (.fork (leaf 35737953443865) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 69823350956091))) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705591)) (.fork (leaf 69823216705583) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 70927023349823) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (.fork (leaf 46734412128261) (leaf 55530505150469))))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)))) (.fork (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4391239) (.fork (leaf 57729259987013) (leaf 57730333745221))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4391243) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093)))))) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 53331750412365))) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 44535523123217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 50033618231379) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4391251)) (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4325717)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4276567) (leaf 53332287348821))) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 48933972287513)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (leaf 50033349713947) (.fork (leaf 67626072694811) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 51133398294605) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725718556749) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 70926889394269)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 69825364451407) (leaf 69825364418639)))))) (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 70925010313305)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801348558915) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 64328209031237) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 57731273269289)) (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121)))) (.fork (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4358505) (.fork (leaf 59930565173323) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 69826438324303)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 4334095))) (.fork (leaf 64329148555347) (.fork (leaf 67627683438675) (leaf 63228563054643))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4325749) (leaf 69826975260727))) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 4301323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4391293))) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 70927023824959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4571527))) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 114912455172233)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 79724190736521) (leaf 88520417992845)))) (.fork (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 88520417992721))) (.fork (leaf 114909770817673) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 99516339626117) (leaf 117110136283269))) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 1005271996146404661023355322390) (leaf 1005271995260933923337441165334)) (.fork (leaf 4407703) (.fork (leaf 4473239) (leaf 87421711769627)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 121506840682651) (.fork (leaf 105014166282395) (leaf 105014032031895)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4538785)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (leaf 4506027) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 131404458746023)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4571573) (leaf 135802505322675)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 1089462194798065810292098662456))))) (.fork (.fork (.fork (leaf 141303955857593) (leaf 4473273)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 4407743)) (.fork (leaf 4555199) (.fork (leaf 106115691421857) (leaf 106115691389089))))) (.fork (.fork (.fork (leaf 141300197744825) (leaf 141300197744801)) (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 119311307448517) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)) (.fork (leaf 1124119076801887445821395845190) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 122609976598727) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 132506789224649) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 131405532684431) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 132505178595529) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 120410953392339) (leaf 119311441764563)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 121510599237781) (leaf 121510599237717))) (.fork (leaf 134704738771029) (.fork (leaf 121510330671189) (leaf 121510330277973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 136905641107669) (leaf 139104664395989)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 136905775325399) (leaf 4407767)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (leaf 136903762026697) (.fork (leaf 1168683104938148213610415063128) (leaf 4473305)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407855771) (.fork (leaf 139103053766869) (leaf 139103053717661)))) (.fork (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4587997) (.fork (leaf 122610245099727) (leaf 4563499))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197))) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4473317) (leaf 4588005))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4506095) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135806129692899) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 141303956283609) (leaf 136905641238745)) (.fork (leaf 136905641238713) (.fork (leaf 136905641107641) (leaf 136904835801273)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 99515533533201) (leaf 100615045177361)))) (.fork (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000722780211))) (.fork (leaf 100617461096501) (.fork (leaf 138000856997941) (leaf 138000991215671))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 12214255627) (leaf 12885426187)))) (.fork (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 16643981323)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 13825630286)))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 548899) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 109963377180726)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 136353267253326)))) (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187))) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 2728075) (leaf 2744331)))) (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219))))) (.fork (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169739)))) (.fork (.fork (leaf 4169867) (.fork (leaf 18858770448) (leaf 19127205904))) (.fork (leaf 19932512272) (.fork (leaf 20737818640) (leaf 20872036368))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22482649104) (.fork (leaf 23690608656) (leaf 28925100048)))) (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440))))) (.fork (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2891923))) (.fork (leaf 3121299) (.fork (leaf 3580051) (leaf 3596435)))))) (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107)))) (.fork (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579))) (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187))))) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971))) (.fork (leaf 2744355) (.fork (leaf 2891811) (leaf 3285027))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 4071459)))) (.fork (.fork (leaf 4071587) (leaf 4169763)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 23690854446) (.fork (leaf 26912079918) (leaf 30133305390)))) (.fork (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34159837230))) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404)))))) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 34159886388))))) (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 22482960438)))) (.fork (.fork (leaf 23690919990) (.fork (leaf 26912145462) (leaf 30133370934))) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18322292800))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22483042368)))) (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 26912227392) (.fork (leaf 30133452864) (leaf 33354678336))))) (.fork (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243))) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827)))))) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 2891843)))) (.fork (.fork (leaf 2891971) (.fork (leaf 3121219) (leaf 3137603))) (.fork (leaf 3285187) (.fork (leaf 3530819) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137027)))) (.fork (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322358344))) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20335624264)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 22348890184)))) (.fork (.fork (leaf 22483107912) (leaf 23691067464)) (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29328212040) (leaf 29462429768)) (.fork (leaf 30133518408) (.fork (leaf 32549437512) (leaf 33354743880)))) (.fork (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886)))))) (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 26912342094)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (leaf 22080553044) (.fork (leaf 25570213972) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 33354842196)) (.fork (leaf 33891713108) (.fork (leaf 34160148564) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (leaf 23691182166) (.fork (leaf 30133633110) (leaf 33354858582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 17517445240)) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 19933364344)))) (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 22349283448) (leaf 22483501176))))) (.fork (.fork (.fork (leaf 23691460728) (leaf 26912686200)) (.fork (leaf 28925952120) (.fork (leaf 30133911672) (leaf 30670782584)))) (.fork (.fork (leaf 31073435768) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (leaf 17517478012) (.fork (leaf 18322784380) (leaf 18859655292)))))) (.fork (.fork (.fork (.fork (leaf 19128090748) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22349316220))) (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 23020404860))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 24094146684)) (.fork (leaf 26912718972) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (leaf 31476121724) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31584537099585700466689,304685907207265507668430850,43893531317140859200334999466348548,1862084285640941804983915515913,2416720113589386319141960028180,15659842670925289361162544214577178,2416720107538710112580162195486,26611551472501694385986224773140513,170161711646017024453073155569078505506,20771574467875787060727238515757096,186104251986542214890497141950568992809,186104251986539797038821883895200616490,43974660955555465882030788471492651,4476666847251496850742612987948,204715715923834479875035254791665913904,26611551468874179003327384360587315,180786690887054981592196098807461842996,22717804197570936019325552790081590,43567507215594198805125342282715196,42512821916204311943080085215842365,1980881787940040924049445228608,17525962981982469060043605337935941,17525943174941840493959206415011914,32886730854116157514563312765433374896712696565838,36348583891762914624401709066096721,25151990491887668129870123727786067,329669314529127012267222960764056244308,170160738040838447749610000645591928917,252573765135816229811517976824885186647,40161567950068951842328705229721690,334986226631124635566015799560618381403,170160738001191720624795248080247591005,204715716399240931661029344854877540447,180781498580256658232740009300354928737,43567269502090665129625028923592803,206045106198743160584691743550461382849,252573765581478272060221599536183152840,18012919138707878290834009507958998,1022715908238163323998064711583534032037436143179472150607336856039310898732035867002426986732,745385210328604288218759286164478646520705502933160179,186104251986542214742670987781759832309,196739373710084838569004015051107209462,180786691055414826934773596026428461303,180786691055414826935007816193742737656,180786691055417244786412825285314744569,20446124838219156074047722805956862,3169205089899514502266808701183,334986226631124635566015735788138664192,145237709057,143085244674,110339657988,337644439194149424428049649083057312007,41216362200273177183272971102195978,337644682622678749505226878858565652749,24989711405599679413259709092335887,147387617552,111951057170,42269670743487100654289191162679572,26449559607646075569163022626820375,149531234584,129667010841,146314006810,139865002267,20122051957483014270628282619662621,3347527697054309484932488565022,129667797280,146311647521,146312696098,139864215843,142013272356,142011240741,3288099320137791868688260272422,3288099321908733349556975440167,135597482567435767297804055553811812648,3268289863133344097525284802857,304677643984648196863725867,28337441763843861025069,233962301564917945434128989302559871278,37930847710032401535280,291116590919579592779886721049558716721,25680515974948810166579,212692057929625910616795628322530791738,233962301564951795799709967101868380477,233962301564954213651349200758264303934,10750260574350600693509881534595928048521974081,30402882629356229726530,6154882267793533346930356730734165266135311712500276597061,162180745131974368052331511499049046346,165503733912548318768011936215374139728,289791906223162394432705172794662064466,196739374274607258476056057037340283219,20771574467875786934626448950464853,25962752021863400093065536457970007,2416750340277336151345822830936,36348613611995264012430942070116728,212692056859963508390201584337504178557,19229546761166655046053559698624996,827664421749662602431537450975595932193255,24015492156778941693797094019338728,1644360053834124851057981014944967000494569,186104251986504735976065453041321021930,757356370195472797045317198388194342794760157261500917,196739374185455023761037313553412002295,15239595303240080125932611769581739421746843053548858422814797755126045954241992954360,24016036828635119678110564402598394,289792231345829581923871926201192419839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 130426333880495052680350611493279782834656822721234050013193740225707469091237288283406764096957588849092245413521717937718141288225962950931310549744392327048210149193665172498176103272516289276846583231866312886733611718330953727555977423863462822819047618737662766235575177822064069333488131811309777601905978438840092362838275338469152283082850350681511311644454140894495019994574312436579156085806570957499581716424508501910834173046273454710556398993740672788247660967292139740919788203401669965344544129339475288100162189095711526480346067316018881975136433201871858488022292108324634060601849381393972033929346279375644918386536415690719208123372051695296735702765204668340184292612534143625181684129532348767348313871082914225874157768252115916749615026885620642546650036727549570772045898262320013638851867221691887670417493539236374811479041467902922268478176244343794513790000188870659382937119925893183595557839181894656778419360755293206741856002646661125421315509000457637156681165654331575394825763081559152245811941990758837429916428962787243405114032631691490200282599870326750148781675617990743380249602918243496116018155627792782951754532903501557336990967122902410613794614529875045906731683315216956250991419808335758483336261140216667968809052229195880165196617465880146872416639836352000627024910780348895281328427689816229036441245155268831033583358809094842045391933302996351497781652667350814995287414429735475662959533075473089112384864030159575886917495415988447026782433816440977397383464446735948361275488772048423024139830101142957767789305762862285055667431599364267158708231259495513682387005846546686131803780354377935568985059767523039528403666469767908329392730402974422817477157525974404743283216652255990987310906968792551325339344914290361777487260055780284372871697244187175552993613251514809243177155633927395640531304405170398774032759428975466210805194125759787909893535548108667978177768129539698820717310854903990832264236993340698533145668769327655662705078696087578482659420018377091668038317908210359017725560376289493850947830787371102142935946059426202529409498055712904777412861861169991156277100625711033855865909435167474058937248329096551122444861105245918968783319934237130629678534716823514893491376151041199115586565334406636482580967638062126991053717735402274896149411165076613906801620140180948328230906176322046178559715217351186809953072258606714621765618392965499743232700791233039667919741338334892238540668203957339255001518028310905833851631482589790632559933125861662199042999646702651410022614452116953188465067256488418420022637112784551999040826711853176695932579272369523905464885943597650672948237442277745634809646167319661900799734099378234850371856602937965924269596855610356815571823138013598014310599020798658953832339250711457821519228581901642355043227008717718350218942816862661312645420816727432101976989222924644686265524608035755579691041691315085490215443688234692244832245733314699969358118349584042962270361450683498979003298863328578762417153781606812417814651968138241205115032842383983733416827961129389721212129884875339058707784549191096040469218858730549444978175341428480454044283298794449694379235976588016944158186931095137668604923002825446889148005110807073655854)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [204715715834702797636837746145349112336,3169205088866370713557492830748,26936109646286007343011323707789873,186104252075671479867369263687937561138,43162096766047774152942870219264565,24989711368122979023220606944547383,751328401830199965595201289394025873053751355124290163,43242750948432238402841872903017314,180786690857339584946068513693184037731,61873980822817709363727590869100337615408095113630253840601957,1807715528375983369304425462182405211591529,289792231345834419250932274953537065968,111011352338857111472192376510784054587073382615049786372336902468025031952148501008090074945903760369,111011352338857111472259086323901530479843877790561412991277011137436008083682734862916149952177607666,112104977701248617677308591740521241458391683317300629137986216173122556323775039699795253395892311027,110464539657661358369682443380645187976911756738406434005452648312682526922860466020062318879727260660,105543225526899580447093066920412120493766315039066944340153526115593894922605913839467202496627315701,329669314529127012267078777397937968118,334986226591504507318584238012697940983,297767842154862020708585894520412967929,212690516010896621932307325074059301884,25962722349988821341376621411570687]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 156224601106473166733092651800652586468466368757893613986106116881916153063063141750279531882330927528848794978913684825899002067069522402451262963130726282147809819247279071355236253421078572749871482533711191367930437263864922974685884166942940354189746980355382021387612877634337617726488355419116755619506575335740829677448575957296532069737671504137825595746347457057068518973829678072144872033098749145078516871395660190552382992966153965192436964015313088409457295647087776675569116190421259683212578265877295552459696296242248806439890286166765729088697030956645389936703025524892883140392498611793915915851825774171185622980996013794482270896440909874270402271515537571129523291258326167322561769291325775657395779292294828227236338824658766657112487483309911694466801256175043797589872762267796197676837228196242237507719067739459128809843848747665757959189115963081263619913233066396668692239258625835518326904391197337610496106235167358783714386834915236913052089498519227914977965273920446978443696635299411643813720075628984458999784330662717455167911429402033971293382722966228092996404774976373315323359353138015642112834417966710453424092992731154074728579172813566294078383963762839651990823142579261375185915873976789828827757511892872999623198887038168102430242263574795505191575936907696989903081606123039683978254597654860745550199964156134789335834086055602034127234350217183974705823600885331616441983835046781284046587332547692784982552901640750875869208450834138279790528702765616082064666041261849307719144295497808781781830024022132812824596685781297635757889484170506196705364453190335022392501902483558491735926193062904564070526438777139877193263976185187289292781417254177806770456635513912128308462950322264214648552077027418414489397053641199645752919726857561694862275662192612749680686559865446616744062374743511953715893324694451671328286595307423011478649537912480662667735621680567906766096285487592447718283644771607660994970997343162328368953923935878595274421569057031034953141559847537239843712758500725070573011051816901664328873263280242694901786644473065778526112225439040902529557400970692347937438561207881681897783045517868790816749422220099808972971715913106524166702738385452665288935008719986829896945780023547321880561034842740953372917408913977475050346133652106831791097992007935084793115857506695220279587448847232671881699060368952167167446406273227059840667100943226295713067095189501754162125207651636447610923220359713845577613558261661958504956249865768477808354693992549615680162678443958304406626274013869268754834544711522487084153440101543475216823838738854788676695166842993487560452411400534182422232950490208418856350848198499757175418531118077886367816636350755184307877110280497011243715024521948717689861663443700784127034767565385307711194089018913262862530235196666761548274819756174648388188229086126640300551190510506582596371018523165716198770850891127590764)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2911758290802637286683556647939,289791500535351403257753963260164871174,309095864752880692239943469884724179074353202467258514648413135739822235901759607895375630408509961622600696192930824,4912455596463784758257670165514,233962301564954213651421275946368668684,4437082994599965164110731023373,37731410416772917136238048274527221239133643529089003637539054498971506180769586713654851994731222013184292525071,2341300881777161219535163002771723456517136,34887794776707811614253449079100434,22068687848796335998934887491474453,41657524977320113908159717963498964063937754141721,122047429718497046194311240301905140033911867413534,42594189297145527381072347183256608,35374632025900666463176820036080674,13484440876179365035361626389238914547962860929981254151056231483481753774763240480964637997765667,4575714140242945341170752361508,4912455596463820795857493038117,2177964678688214697677821434996383518561320,152295709769136460330555302025051277178190311624409360168754372827606640280492574198369796655495091241,44542568424457712653901311507502124,41945152189828673927506035142104109,38133366589275718217158620500137013,334986226591504507170974256626002564150,20908427126315667467088715758768546380464681736205436662251217380068032157426824156958878094407439913700311364641826839565373,30830530399281991810323858977592384,30830976061325863755319075577107523,200727545010068633427437175704557556806,150108459044353448406182799797933655812837142193516147732328602221196687281293198275146283478472037448,233962301564954213651421278145123488842,26611551472501694331934218119287883,2674044785497858175912212894796,904031575804392245143645056591249485087655456158094414,24502874146735860711267074377716815,110356576607101797108096338200095887757124739273815,1481004570367263352856031381048371540399193,289791419692923541869961864077247124572,149014833681961943901094566823131101998726417463623589002671095156290513185264508404192038258156344416,25962752096817538833002882751960163,42837340469862738669863241236419690,43486615319706200879726026239841389,149835052703755573372734255158300210010733856000208543666330759133694245559964274375400855699539989617,150928678066147079334920506271859020693410440715655149884543644436899222059563962337012612288051516530,45434994447018386152554990564086904,138791064697,138791326842,138792375419,138790016124,138790278269,138790802558,138791851135,138791982208,138792113281,138792244354,41944676733798531495709248820712579,41944914447302065171209562179835012,139867362437,139863954567,139865789576,139866051721,42269195287456958222492404841288842,42269433000960491897992718200411275,145238496396,145237447821,145239020686,145236923535,145238234256,145238758545,145239807122,145240069267,147921208319570436481810297570816034447483972762622935295902831614786734282093822351922770301448983700,147921208319570437938908315709572291316049832748176982784458209853085536685664820442580281669644817557,43893452030941640426186517068977302,146312959128,44218049870799285927118155486925977,140937696411,140937827484,140938351773,140939400350,140939859103,140940448928,42593713841115384949275560861865121,142011307172,142012093605,142013142182,142013207719,42918232394773811676058716882441384,42918707850803954107855503203833001,143087670442,143085311147,143086884012,143085049005,143084983471,143086752944,143087015089,143087277234,43242988661935772078342186262140083,144159052980,144159970485,144159904950,144158790839,144159577273,144160363706,147385390267,147386438844,147386045629,147386569918,147385914559,147384341698,147384407235,147385521348,148457952454,148461098183,148459787464,148459656393,148461032651,151202084406744954368369050911492466495513726908962753950541487524401663780892886236758040066983564493,44867086978116139380684467528078542,44867007691916920606535985130706127,149531694288,149532218577,152295709769136461787653320163807534046756171609963407657309751065905442684063572289027308023690925267,150607008980,150606615765,150605436118,153389335131527966292741553138610087860866896339855966386967258130811616780092262159981553244006618329,153389335131527967749839571277366344729432756325410013875522636369110419183663260250639064612202452186,41864200768830801872999792976762075,42269848960903835281478738002482396,42594367514562262008261894023058653,42918886068220688735045050043634910,43243404621879115461828206064211167,43567923175537542188611362084787424,164834981778104946304777385899448243425,167493437809288859307717168816780907746,42918905877679464124297081197401315,42513475589652959781402306807207140,42837994143311386508185462827783397,42270086674409139736314939791774950,103691467250351550634766848806026089703,167495384920639827629739691174061806824,42838013952770161861408697499456745,8762595218031459531729811590747370,167501388513913947975489988836631713003,44542112777886345611356556604085484,45191149885203199064922868645237997,45515668438861625791706024665814254,44542132587345121000604190248211695,44866651141003547727387346268787952,45515688248320401180953658309940465,44217990394058842542234905365320946,44867027501375695995801217406473459,45435014256477161523720047385777396,44542588233916488025066368329192693,162184964378319170115823908562999186678,37192095212952838640887,25963197756440607443559670334100728,40242836246231619887554211526120697,13551190471051893490257858460789069163461106276251194625529407039553836908221252564464119402566906,13551190471051893490266001748523136044902817113105641234286744523612793955527677595570818011731195,26936753373896771997326899487872252,36672854840490146402280107889759485,5031294213900534324130001360126,30830976061325863755319075576124671,2931508511770125558515583161600,26936753373896771997313700248065282,3169281252668908119266956416259,3169281252668872081673844430084,4437086614293784211702045218053,4437086614293820249297304687879,3763492480381300689683561190664,4417277155518394959670354580745,2674044787859293618926168249610,216680227991626147812073671582868935947,4516285764802221305012859180300,4516285765982939033117443495181,4516285765982939033116906624270,4912455596463784758257938601231,3307908780684068547398021354768,3307889435804919377075756274961,3307908780684086572792720856338,4674732419752592854441660257555,2753282622960706511864854680852,2733473164185317259833700914454,4357848779192263241168394654999,2931567749578026538715247285528,2931509719957967308410813945113,3248480404358026903089242707226,3248480404358026903088705836315,216680227991626146631373964474400740636,3347527697054273456135469602077,5031297842006212819711761978654,4516285765982812925730270483743,4516285765982939033117445461280,4516266421989107470946063881505,3565412400770423373424914339107,3288099321908733349558586053924,3288099321908679299764377228581,3684259481425906158219733636390,4575714142308998702820921644327,4575714142308998702819847902504,4912455596463820795851050587433,4912437462133768681051288769834,4892646137688395506226247963947,4971874301383395579727426819372,4714346501600092891192249685293,4437086614293820240499064182062,4437086614293820249297305212207,4437086614293820249295157204272,3307908780684086572791647114545,3307908780684086572792722691378,2674006099871630507778622297395,2931567749577900431328611145012,2931567749578026538715785073973,2931567749578026538715784156470,2931567748397308810611199841591,3248480404358026903089244673336,3248461060364195340917863093561,3248480403177309174984658392378,3248480404357900795702069695803,4496476307207549781085215987004,4496476307207549783285583385917,4476666848432160529054062220606,41216362206317068411627154429089088,24014927634359034497631122274653505,28559851265248772635984480359683394,36348613611995264012428742509991235,220665883688486002845391156710414390596,36348613544294680262278551577204037,40242836246231324739633639013782854,3307929330356966659838521578823,220668399459958907385740074008964404552,41216391921713714539212265485669705,2931530272877618485211369182538,24015403004544226530929624579446091,220665883688486002845391156707193165132,1287202962678927056298359362745851655836206944544625997,4549711394572603867728902718383357571207632207,26611551472501989533895802172478800,999812544253998590460794385441513639343217746919920977,35374939035030261663501614721930579,233962301564954213651403246153889748309,354244615838900883189965544579389298007,34238985495089327314007140776121691,36347989618887365047954577283880285,285803330275256584802972368094839117150,10544766670267242386942714080437423178983288814222006818143,26936753373896771997313699174061410,30830976061325863755319075576911205,1227448751749165657069864110484837014170774805497204480627293337182397026287465611922780700092867213890920,36997412993724048735567014506141034,36997244631460116396829827500610923,2814898823222011153470953464510555282019692,30830530399283615249872336041448814,372203474579307724337596985681841821040,3288214172222996153545508918641,3479275619725248328983523385117586881175983475,1484762178059136712309388905867018780776934723655472501,212690516020836410021178806148493481335,212690516020761455292052988652118087032,233962301564954213651421260552936101241,233962301564954213651421258353375974778,1229688496491343452825987108797665672632558184757180555005525873264437397474086330946001774626595517076859,13470597561009150779875443102776468853170017662,34887626399937359663845067264857472,37159692087263968966286125012456833,110356576607101797108096338201424233487612941473154,1256565433397477103352676416164487003970017930723996349424325742476002899928248262290572304545854802466180,285799435537612702230394078295844394373,20908427125083302626374305606098634101855723049035767083463681466964264616038784901075728339998365647509273198413624035612040,2880193821469335973430541766318724724397449,904041075565377921909525143115272847847696676619228554,25962752094399687139712835882325387,37731410423493791967721632398723019115022431833457061130176079073825266401755220869347165364059528361613329536398,37731410425733537143812551461304725803721840569209091068508501903143157960412582557831588074990838869515781117329,372204367015233805325378681560091399571,233962301564917944105729211220783797653,334986226631124637632339372797094270358,26936109651121710621469840138179992,26611383109028836191610010159289754,28559851265248772599960081387230620,334986226631124635565961729976810870173,26286993318060046824709804441834910,204715715834672574343773432228915320223,2918337352985941592883281858904180409832867,4516285765982921018718397142438,334986226631124635566015755579347965351,3288099320875715681430851163560,43486476661956663344217073532376489,41216391921715633288841700593538475,37731410430213026694925903893499861203621515536769019450598203371075500562883195987361647707915658416168045221293,233962301564954213651331188558778078638,212690516010896621932289288684243522991,372204042546194121397460360335843202481,233962301564954217783582020451196474804,24014927625896553688260121381279157,265862476172013705378482625205320029622,180786690887019922300633359198328100280,36997412994933269703086823031707065,24014927634359181999515117696554427,562241828691555811005632577552006825063417095038897615188198600557092097747484904895220588941300413339068,38182514110632074177795531549723181992020529408918236619304223023370191801744106648691595461212980468737298765246,353595011675925481313622101479824364991,904041075565377917918433631717740013201130757940319680,40891873363221060705815666282468802,41216391921715633288755936536466883,2931567749430452586125570872773,2373973971095984761285114265297955621311942,24015403004543931401038843735184839,13484440876179365035361626941378622291207963924761723133218267679570471548394164893966575901709768,285803329839493228493781202322612229577,3248592836820578435619356939722,36348613616830967308897256181634508,36348613616830967416983647238526414,10073608163257085589994918111284310225427264918671084717616353999235598355529177799947765484881368638799582671,36348613544294680244259755021211088,36997412993724048735567014504175058,45191318289781158529746954191279572,2532113324055598630829343398785858980934429761827760739522173931232657236334493459783420068492894768960630688366932891094,36997412993724048717539406822774231,26449272401930183902095359579624921,36348613544294532688325962169226715,2853011777545171869053897302618575758235100,329669314608361220295993045049566205406,36348613611995264138558121526695391,233962301257902770029004739477326796256,2931567749430542671314674816481,2931530272730134617810258925028,337644682622688423272516633379289798117,36348613611995264138558122063566310,70713415545545460784008519118240854196401973908633625456547308,36348613611995263976402144514282990,122050016604940076801370105238994228886808928982513,334986226591469448026535107444248155634,3308016377443467720003590493683,25962128096456822748526503732975092,200727545178486508242608070025156171255,40242836246231324307301269463537144,181245383063859461951829717348181540571412602197500,334986226591503298392206174830169167358,3049094187148236516265884678856758157972991]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3545114879467128868691962190082179802715389776151910112901138278841841711598161754095162139795132152691700239027998220666299131018077444885451114110406563674243185074742221430045454819415649144320057710932773336897161208713109016737447648098197118157721395078539800204180199304433148990673623309893059570281602256404208823962620441403200375294092268382182776762762217743038060519723437047791523058463227866516033777104207634319952476107121982276369283513383110525420978862179045475037418701556323553849388403055410492690107625249014284442032503617570565388430821257611628983805663208861415647791032281953470976228794879365334874628223676017261697341204162212965398384967010069389065267996348774504810936065166614980845153255859255775038519298996357971544369886593518777703305644546295732910797545671319404037879981625622074750541960887883108289525904786380764311623867300645644543388871089540921352395015428444672629173471072643253970698349015683844406718750989377729226536739463919110925024650751821275070725858970097213520224469437224199373178060000926063161111513354822281261707750387408946166507206383353852584182064381010297554273840162330069786854242976967774602120145905572337679219277101630889135741360291475179856862220770532687167294355999730639751226686100300600777013440537481064138384312404435908057225302812274094868432139140035683375815099090440473970878039922054373929739840073421673578429919689454304511409316629472834740797091492778938468123730750192329554185290460094649040018248618632387425022945957346200706322798043555895590458510582604623682367929193371948080729090875816212235822214608923822903161990868947916332934280495930356552409235054131254140180166392992906119220934171073699263514532902271335274476616164176058038031583940693693872184315200721753214215607834712882286677567816502215803717169418482423528608474828836228354886054976229010349518396615755656403293544255642619745016524310815278010895496525204622755822430751657734180891369877908990094857162360668666002697302614376072858819161248309875090302223919362892614483280454046816751677501609882069998473507852838463475929863469263346116018243919486767564388306467577948685249408073061837952414978785252754778575895569914807571122270336889406554229182352578198378865349790648135578991355888635256084077691676829498026739185698261992086736409435992006452624251034565414965871098075641829625487667159212295230460305789960556260412861456158076512428483596607782838274473888069101477019654288573982497050335080606908538963535619635653853250543510675502212015631848589328535047792602683767824482675765316717285451305470917944924306214439630620050437171829955024136737223864459739703339715399868587232369177843795373841495133056153452407427500171284900980563897598205158622171149099408626038317264143132540349112825871228000931886614188270308793813302332575853517230510727167151089362854225083343003388645931831204365631060603083484954609203035635677517458651475288175207763567330414472601588214318337641600985135561376541704102643939659638120898898026870410985786902473605997735443317936184669615514067636994653725366359857405717095455233595782939667006465929721364510877758358685808867954548231876574957836195070792424601623193482488788845195870171460284846026679012737729705790650491862763748915599358591854550417329794638865513481864290669857806461632244148852666679608459239870286019750042916390764318540502339749861489693023349632857558737578958539205597570447432605759131382550315437506148596863973682510841129917704738632245670389164002532785699117391270031076222302176483125684287748428352414699528660717919489231094655005135220484735297582694111098425468661639123658702150763425046577573709992072217592993395257618427000579778591046767815982086384020701034994798686829214259088937361769101026497934612423147639944074757826026351168922631153731017161266631994396037482154208830927967732472345591700502757866342919314975728724702503134820235182502767938547018956348583228795598141182226601265129250499895772835958635519174390201966108833868634196119476466489217178530929016442610394036224894008566764386143587268249304465961552885024660604762046412653006398286678733636921554850305286555359671108791030282432361078749467776504688389051133821808153243881885815082204856990087473240684368103334444194202267901015287226180879865266944398181745027753163231343229777715486136390814292137870000492908499052965092536679217890442327686704722859764468311674830)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30830520495764334128664042811561472,334986226591506929302600452734422095361,334985983202585639082281626363433326082,40242806545342526317200218160272900,40242806545342526317202417183528454,26611393006504373730557868005103111,204715715527663444600999124053932512778,11330096293040006539402480719477573655202960907,3248480404358008888690196354573,5476929649892202222477537252878,5358087406120805716087221327375,397739251164516792961963538,1030085803425866628615685379606,24015403025094932410672598896252440,52093929536524157818396,138253991962742876746046859520825103902,2532112090187397014979068720075093607735675569307789850400090366611465171394389396033241389074470596553338171243708388895,1400916559340949263020880701721657102993421545244988960,354245183993966258135752028319805183522,289791500535351403848500148974770361892,196739779833637423912077283177338770981,218001829662727834747198721987784578598,26449272401930184010181749831210535,28559851264039846780347651235780137,233962301555014424824607943530302182954,289791500574969112473386972039515608619,2814900155290158316873581431276759979202092,343615741612568149783125404800753407533,289791500535351403996074101564446774831,79197345328,128983942544662694295178733459481759675131256477237,26611551483382321910427464744834614,3971604240612295381216374363704,40242836255903469112283620210808380,269408099157023010857464874322448136472502234062624319,337644682622696886934710375181049501248,362234832558000212017263669949102102082,3307889435804919377075757356612,25962128096455789640779783964759622,36997502145959058812132676432303687,269415772397458143863466829732639541073837354066744905,24015403000916416018380015402784331,334986226591504509679803576414528869966,334986226631124635565997741180838483537,186104251986539796595883853344057595476,20716295686446119215372446245299280544738169610989595182429494348703323331099111804127409229778627459229740349093162429528764058001577560,36348583901434321181318742463747674,12163081962518817783149456122192284835645991449880456336990,200727545634048443732645679314963469920,353584951521513355536728045205090014819,22124680549787531966599505094049096421189523046,993845963730354090201080174089524756296421469681981031,25962752096817538850997489246410345,206045106109543777319787973784808134251,22717804196362452921568692107744877,24015403000916416018380011912566382,26611551471292030570492455897831024,3169205089899388377286107469426,35374939035030409237454178627524211,24014917728420868575359661779752564,27098557110553816461373319265326710,329668746621658110463587248389175547513,107069113233770075964654000251119853755270839671903934306424445,24016086405474498940258565040117375,372203474579310141894088338353777874561,4437078158896686718790319642244,329669314529122173022133540928552867467,1287202962679106736687261877917840783126101621098419853,24014927634359181999515119844038287,25962752021862366931282223063635602,212690516020836410021160769758677702291,24014917718748576448615305640973972,196739779833647096794409754901029820054,40242766921589124199874298682840728,353584951580955029456525739244800513690,24014927625896258540359344638301852,24015095995414188626730668753360541,353584951561122601090581810463697344159,297767842590622959166011719239675057824,186104251956814728986137381747525162659,40242836246231619959664587495085732,269408099157033899893044085076450046244453651451057830,22717804197571231167230731606038184,4605885060641325458540151570262082108991472770117774584553301358467782520181327554593336891863495940323251882,26611551472501694331934220267067051,3288119872614595078127415236272,350936555684355638941192705867319154354,40242836260739172552926703639762611,24989711416483701102559725712348853,334986226631124637632339366196803278518,27098557110553226165562959485933239,26936099727048771907200412662765241,36348613611995264102518327780742842,24015403004542750683297541253535420,24014927634358739277657348667315903,24014927634359919941346655232825024,354245183993957794326849152608494524098,180789044280397931634582743388680099524,24502874167286566609022247913330374,289791906767859638938543304787067803338,24014897915335315691232747059418828,24014917721167018437698118224189133,212690516020836410021178788556307437262,22124680539817591831485038769703506774580434639,36348583891762914624417102766184147,3049095516376232303599166139747339716335317,1611636444846032052761212015524481206032087,36997412994933269685059215350306520,3307908780684068547398826661599,334986226631124637632033121417578682081,351586159847331051444157930458828609250,30830520495764333570149508827223779,289791500574969112473224703885473126117,311559842919046692059765990954167374853679129532467920205706918269947190002925960687899908676131088742846023973574374,227315350279731086245170045999448266472,354245183993957793293813470082250151658,36997502145959058920225662143010540,186104252075673897719044521743305938669,180781498580257865239828013289903986415,180786691055417244786412825283704100592,186104252075656972757155570375173871345,197406584807195290302797400315611322100,359053624936848659371366135,41468604950067456087804,2703702151933648721566110947069,24015403004542750683273349849847550,26611551472500956462171267321206527,2703962104782417766923493152513,162184233775764140360870569237741704963,25962752021862366931282220647487237,751328401830199965595201289394024101842014922589968134,22717804193947110417871014550345480,7552976174660364912564403182263224806568370985550567708425,196739779833645886687998519554443843339,2931567749135250637747737106188,186104252075671479424431233136794539789,186104252075673897571218367574496777998,41216362206317068285482379026274063,206045106109574001498440136028421134096,233962301564954213651421278132505646865,204715715834672573900997489475398571794,233962301564954213651421278145392121619,40891804028902583452531050313160471,22068687851210498055109441380161304,206045106109543777467506034965490145049,233962301555048275485498989095393695514,2177954044864248418350395662832740449392412,36997412994932974555168432090945310,329669314608361220295884897078341965599,22124680549787531966617639276617321827729315616,334986226591490000061138881075369219873,233962301564954213651187057966533351202,233962301564951795799818071074105235236,334986226591490000208748862462601467685,334986226591490000208748882253810767654,886076297394590633977636705971720177801356552846808873,48371428931205703371168287244152161307705646510914400900590304869512124205,26449272401929003310474641363015470,4912455596463820795849171539760,233962301555048275485498986883753482033,40242806535669791036232736749164338,36348613544294975410161736666748724,28559851261621995177147189905332022,13732644744760477662857886165045544297675492750495447062329,40242836246230734389795478748698426,40891873363221060489669272447751996,28559851264043978941089957041674045,24015403025095670316473141196265279,24014927624687332720740317417150273,904041075565377933208449875214025093337189220350170947,116933333969600480352173641170382078465030152787780,40242687687381390667784777257948997,116933333969600480352173627871164810813612474242887,4912451970867007538901256017738,30830530399281401352353118770599756,25962722349988821143202841154590542,4912447133983083493446827644752,22124517209599111930889837118966118070140540757,34888101777375073651259213396514646,265862475835275876673440246468148991832,289792231296310772607553017854593472345,26611551471292030678585444024489818,24015403025097441221909818387502940,354244615838900884223001227105633671005,5797046794722860128326353770939874973328542862633225148048680883328862,204720989895025047185262673179035080543,5659251084710254874311003183810731753545307069742352405106739875379388132289365402923817162417309060718143445454951651172,334985658634503496242735626774791329637,25962762000337853134059480454010726,28559851265248772599962280142051176,351586728002387962581041538487933835114,108524213413721979672592350405842613943800015460213,42269383506330724808859309045880694,24096928833340609729432554819557245,373685108501890012284585885606670446067531241540162422505143390541059180974241652176114233426617398679511253866417686248218007459,1236407730717876873912093842551831658798962291348369319630800011240488568457031674924747405038891963619297,13247470273136470256880532799456103688979978219,1236420307810151956849050491884901447416981386794169885491175402738029399393559070245841853335882044643309,180786691055414826935007816193742739446,1236420307810151956849050491884900122039038342269584518379736789553242595573314166909946550216020646270967,1617207916728975627924390128092873129990137,835975979560412147729404487297313678244174676485859003241039403002,2766012489218947391676883348121083565217791]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 726579480977306164358678589802328848973596975702636200286025096450463568679251826638883432698225576146500530339496610052818728400645732421699761170475693190280193249783848586459059308481737346136165429114211338281867350011234102408662899931246011901172829698291107600521793047553416752957633622316701425940778389577400019944998256932548216531136369499466007694790792234937145273853199354234831544243545699294241117164949338493236353479403484760244726311230700304388086529594734889815020410651154525930281121856220305755166105865554864319067400314727198965812061619908538265084965864471324296193214111489399338685758843602815806155279578169613114345206298846710430574729605801140994410957932007103619048720909951419260006761817424426952972836795841484693256096031502819406281721634258790835810569025315306228853248594650494962812454243545850631477225586614434567442807775346234593535879386664908962698143252662989985955656002169460622481219945379730984210498148875524054995143618736311587333888539956606098059693997311265677065300934738539133662603100478680488337983139625038029288930349630026452272592286228981159528410081749075552386547433537632646835842854781812578502530968645674453094357855876699894203922096338445896548041577250090610777864292063319626411335301342130320119722166093200010365120415809205848355232849170255991294935174388880142813332542071154425670460967086954538792349975676370514311303053607413779899484275994191798946339353243684197121918788857103340228679164266092383719253535859176899027533807424305676921472707777179795011169253389573171128140959429814960207985143400413822121754697465597372959179220415302661740706106466809352889399528864608573514091637069841718414683513680937089010891707804214840794031484646368836761291831781236617351740522494064238958250697598168937658642132907162451761254820912671241606312128090550920756500900323470576522134758121706284882278908845175816067761076114418761417130644556020704082299394652583805678441690239639013303349756067021121275551691386742756888316303330700641430219347664973504688944075005313219018696417985515008723361122493832169681786619819256461082210127321114332938734727957780726037861112413011414903468026082696528730314412971845186919108811574644114992954392181672751398870326298307960571024757496339536497317160525855636680638519485040878448820595764233219550388263129512165052830708732898392366234657890212002733307529136958185782992182237757281998025475148902684751619603774492623221973254526237289987761464392902091919498703111239852467427649869587972305344346932695719737926346734388769014743888477255741158480388981528432673519440928903128776584797078618798550088033611656443280598870859258341863553642872947936941424763738282767399015609602748764884785715655849253653820675004282214599885140239028017676511012109960126062697726941361770289908183803585234488484047377807101114557429281190460904904516150834233653961408070387310286747911896904732340615988836205886947371169242749381761442355061127462384448185655082516755376753357822794145983827665880204525486039331956883865969722877969052413823484027144013838468780440079873732959537649476640711003463507225061181222166246066739588953544478319828537969694474015271400629597741968284272924039935667675233580934314704837144378300013770913204335890535580613118193802688295263631406811104208800690227316157773968798844030941808238654093429543464538762474742291195008363270018094753095425417674709303867119569833683894649441881295284604815009372991061747033233094527004048754164592258291402181599985480701182612654574306748733698376427884982053569886413657108200767939216569288232455132194)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [679723090052084374308801944991122746661207688252491475451239167863859483625725640052279085064515406340619432731187214,150930213355731440045050108872668471928593547640330141403776463560533094867181852036722719532727244834,36348613616838051020773140957501478,42269383506330724898931301593290791,2814873565942712498890772699196012143679528,24096265268464152016776454828300329,10147000118968767853922032663920143972311406729184208176136630841253899689349133620124329753678381930596374579,5397724465529006885500142131252,36348613616830967290882857672153142,36673023200336669877675822262917175,233962301257905188618603805864622856248,40891873363221059931159129799432249,1617090934604280951630382024084050654894147,359057019408000589192337516,82977532829997741764958240358129576076152553762715743014383688072761217289797229118880250283838770464656350877809,82977532928547057300245017280347344741232110157596241194572534920857380593980031924034417421204857906942233909380,18424098310025810552374280868245663077220892045938737964328181586979137557029034672451503849052293,1236407730717876873912093879607110791283261387486143078766893293586252193772186255704304210065953642354828,36997581374121425610610668426500237,1617090935334497216172339394222357060098196,1617122836806396023924830194307322808998039,13470597561009150779865771253335516076518250648,26936109651121710621469832621758625,1617090935334517023212967960256175226853548,233962301564954213651421278147269630125,265859879686846611030567468710196943022,186104251956814728838563429157848750257,679760967401907798878291947375042453527967204447644051680557291907530381044727814537849395595834272844163248872855731,359054658098656165780101303,81210128004036600778265710235636903741019676892199245007182176119300853224054872638523604124936804544,467724286200686755679452945265439550059860297901404480666188454507677722187991,359086538053597608091556059,200732819238884918937041060379077351647,108527603393843324901081932257036904599456342710539,665273368609067833574884883558508182099957156948900252114619164197955945969823990497687257333227264776508,6794395326403707330073297422629686647789157337184434349170182070573414,7318626879688005258970236084499424036661171342738912921718006332513493548963499915045103618871898165452674965727280124353223330590913248861893289790811188337151]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 112508240548744397055659809414849918399008947324517198771523920890555754999254896823925989065764507161343402995304845950533187331955184271945936576490522919369413633941942941614547722610685706982385100056087042727205707751326803579471632125870470596341358316667365160153119939226312395937075520971018278511479288584677159072661120441710271486787797787482804785887834283786006230063071320270949314293951375722330577171320783594148915463562839523425260409126294652865335124252744060379332645449284178130096541022827077914694581194225600378952909298539846304609412770330446082948945383468484224720857794024433391144334896040925665632161695388010074038756643116912633240191868581120749617016756424202700873664772266763057650461385710578047526225781135980663045664708708235301705969162480282847295700396208854156205647911928509286632476465191522047730927877042585443383434728640459226976925987854754552524919420540126445148693749589470600279000854939808080979495758594532060543036081844505607564845486510405716979850851597186001483352381104785351330516351577788204594504125163779254887429727078630289139251009626166585529079440715187565528519031059660577212463109077563802104156107174221249388859041799745765931378907450350327719800997849009383785641112708423032064900140656077927595491220895191498079723044166347473715191534224740231984156909999303167547360028092174500996713200724388630544707397249695977644607543871351705521696550578343818404098888223122714864972747007739002947772944794823234490442519676178550945201052474851039719415581346141953169265677540573044935304000817919023904342310452932750971154099644928958124122400766784403591416696884141165783660646532757735087993626953361594610787978899445400573419305649259338878781007815275763434588555776809341729291543422959124715494813139271952360519628266466496200444527908178456946557307847381035296328956243184572023608611952204508852887251604303929461224833071656323131180867435215940462902872042096778513466946266591632085741846488293348321964003513481443531239886699802416868071741771446062514027676194180396189670819133148128007850586749374941321553060151086409166779726384044609451504460845781136775143272234000245314176339712143894366114316799828727701664343316947297855161521394896903245268229647404175433693065944368353753741004360704595135145732022494504254159383663698339932600566737954695346260056968495169528421462798734665239837151730910631816996123677716065087314272990005636111769516888858026291753446558103979640200197446055126950386658764507258480756188931959734349007216014187427963605278200095788887108454446109168340864775206859997967558413471058355699377116566316971474598742272599121150454278576468174191504984024552126421225988715419751873571207032511071802277265253824618876188189872304505153909287775709686139400596259614273362671155998171012004296020894588715385633515330212016852022153356939977550747813)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [367552069099320913967103495404497476235,27422946905149826026989546490665612,484814970777868088527395469,21905774882800077508576728058010256,23853123972658047252902510973786769,21905457970150020451226353882208914,203386325559850936588295129537867520659,36835133924361464179372770690439828,36835133924361464179374987162000021,26936753379942138965160792841165464,26936753379942138965160789619939993,4437086614293694133112160033435,24016086405474351366305971874011806,3169281252668745956693143198367,2931508511770089520916028693152,4912451969686361943163406817953,1617117519894333644009566118595196396608162,4437082994599965161911707769507,5199430377267353556949168986789,5239044458524485725745940961958,5110298694438806177156432042663,5239046876671308893378708740776,5476886125610784634690838174377,5437327665273008792122359421610,5546266388730122256313482353323,5159845313771883211573554453164,5229169955971864506967905409709,5189555874714732338171133434542,5556111869978225804651614345903,5516497788721093635854842370736,5229172374118651645804191095473,5556114288125048972284382124722,5437269626206829298261298420403,5159816296010221388152397011636,5318272621038750063339484912309,28559851265248772473837299709254327,22068687852418981315028874801879736,28559851227771334232054041976773305,40891843652658051298917663467379386,3248480405686318590380841638587,2931508511032147689380639906492,24015403025097441167866622859057853,197398795817199366765743537970797976254,197398795817201784617382716648928156351,11683579128112548269898104159214272,20445897028229885302797323232221889,20121338831472439782021949282228930,20445896999212123640973902074780355,20445897059669336607606599421467332,19797969284462789320779285712345797,37731410430213847247728267942801249926475886619794997797071248970620742161131948072591283669046349444293131868870,35374988619123491063346348387080904,180786691055417244786412842878306065097,14274088619335996136739944808491798195021060810,309095864752880692239910082859601926383578384681173105672591027392630722267481120589534172506899907578026880634297035,82974010016123580848242424925674163410791954172822487205142415667515187015654228330096475448929548916653968956109,110356576607101797108096330946540970069349691235022,110356576607101796620902541725073395621210079107791,110356576607101798487359603907814437536325272083152,690804152540957483873339709010360871932042113391345721225884686424665641684849095834577982851905779876568346124196561,1484751216127785373919611343037419485392744503099005651,1676260544721728074391595157167801099542558120644516564,48552154674371923909333,43829788191502278695638,27422946905149825990960749471701720,26773830569670458164952863059581657,8762981469831269181649889574099674,43893452080509369971880380652952283,15745110173908939150254142969809128699843418844,707647313808942886758588106803519180170626963419207819733783550686,186104251976636276724034412144899627744,26611363294734209913816903898602211,135576197860,11419359170177820790388746603412444163606321895,233962301257901561250759077438902246132,81210161386983176079985966713774880758005407577785697387696235761373406924280387607645236332956064508,43242939167307185580800907216591614,25962752096817538832985289760185088,3169280043742926342063968492290,388070205934956382462778120,233962301564954217783582002856862948105,27098557094836009810795287969995532,26611551472500956498200064340237069,186104251986503528821133269484504783630,43242770778445114142980012639427343,3495972896744041673226151107344,212686864563104971939007338585323510545,23773421985572761190621173329161529265876048661,94768503575,981854341903915320165893668404780526834376466741074713,291121134763639718960558638954847083291,40242806545342526425350395924060956,2177945404801116451703865372547618703940381,4714346501600092891179362196255,36672854840491326939714692990802720,36672854840489556052283616873847585,16226997374348261615735405216668450,26936753379942138965162995085646627,1053712003611705592288799963523620009300319538963028772,4605885061735151094160706408727221647218897166615919250606870902092340374321041040999236968822247802802379557,37159692092102476149758077211941670,562241828691568049138201962575009478047741264322074235273623875316182267244444387262440657210843970247463,36673023200336669751432079271697192,13069576964274287034289060568319288050555597470766064573225,2177945402042579981707936028535229224819499,337644682622688423272246417401647569708,12533438077971378875272421178090791512704129840,5568527966194810448762444609696160010146639630040615346186638911295892416068913717204052648311470249136494752320500898609,1056647056424359669551498433697818106935062987899247413,520872246318556035876081059660764140187873598341946177,166631347792662100779071171368931768274433159371588,110356576960996128431265225284910650892574869691205,12176773166748799625150492976980727700895406920,1481004571746467187767210688394810408147785,26936278024267008336379222115621706,4516285765540217175348414257996,2814859607020515796908202152946818590284621,24015403004543193477223899436587855,343610791872621557239770770623390915408,221990000487334192777142299830012451665,180781498273247526571234090485746473810,276497598063937933736694939458871335764,116933333969616434252208668891460359412122296523605,329668097554835392978500526735466339163,343610791872621556206735088097146542941,40242687687381390649757184340433759,4516285765835365080527230212961,36997412993724048735553802916240226,354247699230681711719838945666519898979,348930787247542048228223717425398520676,2836646320513669412425570823782266377968485,334986226591506929302600382357087984486,26611551483382469574447648922147687,26611551472501989533882590584609640,204715715834702798374653448307358866281,41216362206317806281390102811155306,334986226591504511303081021705903938412,233962301555014423791446169010584722286,94766930799,1921986594551649649267268345641602916653938,22554891267849388579619525609233267,2814900152450046574232880324222248418614132,25962742190879372856670636689333109,40891873363220765341770689896258423,40242766921588977184368063338158969,25962742118342052648240021454494587,116933333969617100732574493059120497116948065426300,12874040123050682796907381734019281100982558196768931224447,1529966020113867289562653694375424157653889,1922051727291380289608230757603231918037906,26611551472500808888218682208197524,186104251986525289929022537142123076501,38032207385336189623148851902421704157204750069421972300414984980204805639801039657535632960353532041658944822166,82522998080125927855006842872476793622686089052090605091136791870572334523732986762708963222263650192337066367902,196739779833645886687998519554444139423,40080557174451183692190109838810016,13462141313365143617471599815054015888952075427297774672803,690804904258101940815097895287858161325784744968004468787651950341201083263700017834128711009811438711847473580710823,160190878688585628133219332493178084266,20445897042735962354718315838479275,16227710442316818661999646230485933,40288013329350044785582,9913349777689216016427374089489096043613230801420443239503260641435162162041414656007155784719280,2297891170954439507351533886389,1372159416197617485401403469984934924655544,1644360049777642926700869471311629218847674,44715231907040337173435,4660953671999889859429132717830186505163792590299060059001511265464551712441323257623805918248441632880958401,4446984096029249006760024447940,312791306084559138377135226695290146310235889156257354466319225798083866856326397060473812870869831048326210853641159,25151990502771689855203334876339144,334986226591490000060922708293792308169,297767842709465203822978041957615836106,1372160748021761699582033604709050061429707,163707363415893943764100342857590378020980091427791,22717804193944601282339434295204817,11330145295695090796410666288185233365271649234,6866406190596648281700503618008618622245461514903246478294,186104251976621769466913340774120954839,45600675622578395651035,42269215117471162128203851665415132,107872582255899571949907744684937721758330525281917259015625696,30912491999896868960610888929024995,20446451664059604868956127637314532,103857689066296004630471642159455290829407697806589199626083301,1862167349491557058520433016827489010097126,9926824251833721058066120822954867951623248935249632964079837583768176996054180619580013922214993234705357799,40891843652658051316932061976861672,169927248696635096954930968069588159686123103842897952909251923926170242143472655622271216027093960514172415761463897685265325033,289791500822561956476607513468725763050,40242806535670381890522439967316971,285803573664171828623017455461854551020,59460950016292131302415853086299161118343264156292297783352309,1747791264892740010956296754528368424229884,4549891079613723179094607308748396762977377278,196739779833653141571081780636580092927]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 23599352981760901031912033700355038588489021158832713112789821127027785495464981173532692794734663048508088727170224500993138123526881864497627663641004405690475235627632038371731593194095677284503594167404052422250831668696393101241172273795456397324885629258593754086312236851861805542526059073573831180403791136453321359888702970370646749267435890180245423893944453378125193935238864072695523126259491737199262651478055685096669960345467196671805644891170429537869964596350316414627240991375824697375793758967927608036143290912582298110735859653462233674932154072568645569759187758153063935227629242561582603856008445542578662799861705225284482773266582536711982495302332156065339030645167817216915822071060899407573094953326915676598386738471591135357613181854325491069741889466055152621317918777681448346274220922447237944418870601160610818640258975868790652881896057780578657121490841310471564856105609187887479486830421984727827879741163380592260882598000299083491578377138327379783248159799385738670696387185674149329579210142458687417120580399241849729923078021095940683438621604770366001238553237926701901105886244493247522038147336413873610060834376910965274271191802574174201665793956769740049009395927879888744969108319436958119641906842226124191911154932666861030603674955188709646829431502595543922388688149411375446773485538110510645482365077819516184879247844121032576328182298576482854282082614172858597436874329048529666284815208752697165716787679779568946719517769426686938904899071637865221899254273477891882718331688639843572280617076728511397670367776365506401515721501024972579527818825165644922406546832909873457213244114446928478296087554753817235638531972657685167905260204990369114308905500198067219057003171202661262595312079685884486729759514667213915561831553198606517325930342299464790826334529314270464371000429195156794648554603243194292843266792335449711616567564393767042668296666570392155280734593316441437709831635252823639014103516640595453587050177156231118298222336468883934541543714169210224538333691357198104589087365207412629804276134230718247588046270223505117620320554419395932185389044760516748143278025295527556085559396651065798565930710014901095160573799668115235108131506252827149009279923256251017555936272608418433844260473840756100551036709462469878456364214927609689988697109687160406578842916808819704598803641690107570895062172210622619683648606611674974824039210321232672019458025589194007740704106650148248363127982161349364595011117536976653928167479883245596823627592984897128846359217940652526834548469338188921117634827382598719308061893074199093908419539995778110662084346512961595814380027362916749039775983482480776699228730559446835190656419714313055352245753270776724445583378470821763846846355801363745325374229529058244321312518814814065003983377589748851183043066836796968636904756695933341510518632645528121046265286398534704114213748922395740296458428049912973025230035754524835153899659654634536282831548331623309834818595778577475154277405829105932873722467146872784961222840810996505675640215388939824927915068100878490176847985547434751475826761253795839865483304413559773129863400317899357086339630116216572563347556010035505567080320123025755866717961399561210555671314657445762991391089025438897804777062251013777889820232505314591009011717485145661289825083275617761794644699329529645919416782331718049906446774473662337895492008505584947964776134575165887868636582218685983223141490266508560854363514383923021150911782135976331028427481582638931067759379889860966634220479648624316149586211959665430200462494302615759828044639247841579284946158155120435753074896673508770879642820230513425)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3179183572912907672899575454724,555406625929409567760572181243700776639493,26043871829302538359198280382487559,47371563053654512606216,350926332983410195683655685715863608330,2941454345225658593522458631180,124955075709348811275899024186081010111275693738244204713432240247482227790500375158075881942706920463,3308016382313696416625659976720,388068877769407265973050389,304684876063257553715076118,388071239078751689385286680,186104251986539797038605711113086737434,3773497558581160744200061099037,223313372743297437548820489429001226470175765974050610404442042836942118083694543570574369,348268039251119611297962568813996481570,180786690877116401986188172019386981412,186104251986539796595883853344057891877,426754503997075399563648038,13167656678890239139108759512824135390689579517708918168624,3307929332865723853856846683188,1529978646076055321957495859084146369469495,4446984094996231338632289557562,2416733410593332912086616513596,212690516010896621932289288681827376190,1922010519275993548615007686744275989666880,3248457433439234608620227501121,28559851264043978941072362708147267,3288099322646693184499247094852,40891873363216485354799449295821893,34888131550802225155689387042217030,1377628530141741922458847816483072544349255,1486422505706640579242003248976725815696456,7258416750035660559376935110049177773937193809634473909321,84326678776972349105632288697553817374516859544842006583724504078723554012527358866826765705302993885051536645194,10128656612265229576330037740768909359183416953606631931462304385706770381247647555006324337849348515365493835,4549891071638355204385110300131858758770990156,63583037880682445071679369822354803458437265529934,13462141313365143617471599815054015888952075427289453173839,2528844688286879787032769317053134832121358595091503318148664529920979672704013507980011859173699898477733575996481081914437943794768,2060145019929749903983484869713,234620424716309014562779574406723247187,132938378182530959275584872833445010518,15746111981151217004351306873393275298763611226,40242806535669791162333527121763419,204715715834671364975213941032007900252,220665883629064880959728941110247464030,539746387153924150805006531880291308184850249113023757987965148257,12533438077971378964404104006638171305441074275,2782973838729114427978846280804,1676260544721728074391595157166590254937294052482653285,980554908393378670689491459176,13143681514011552953858130199951982725437948920181880724591,3258340395667877285907342204016,194748884720298308927348689736665649560902680288369,341258444614200913996833975057638725687079334980983922,26936109643867417779956117622103156,8762912169371864912962428359253110,1747759363501921314341154154637757568359544,4446975634582358083198315797626,26773830569671196034715811441646715,612000140148186447781921526388086383800894862669198574028548450765051236256628392858285650074989516961662916444134529,44542469366282470133262180394638466,1257866775377427699580484557957,160190797667983880637699320147354459271,227315350190570389196951915093632982153,36541956938209240966662420811063165305217582472330,36541956938209240966662420811506031286971317460107,37484279964356260222626800415054989,1069699889406013868998261841040,343615579006593158382684746884321713297,22068044119972070678404813124017299,233962301564951795799691959301502409883,721435216730354335783777003387375938890646704941046943,26936278010966315509361283783072928,36997244631459968714779837960821921,27098339224645602340967028900699299,26286993318060046824709805784013988,233962301564954213651421284744607833253,904041075565377933207963028057686032226135089380334758,200727544861498903604052904536343157928,189999762744103641826122243552342881194195961355434,16588297037751937365449405394159883327814583320504004105145832573755538130941851778317962992262315,28559851377683301132772476497960108,50420795537760240583933042384109827473622100230594404563623085,27098388731364037204317985048861870,84219032985052078680803716417426239530393174520781216732962003136812216021516295080014029231405243589,24015393153007870083274670648597703,30921872737681517312216408271469517117265674722441001374629289798364404938,334986226591504507170974276417211866315,180786691055414826492213900832823352525,28559851265248772635991076624145615,26611551471291883068604057329114320,3288099321908715335158465961170,22717804196364962093129069918723283,334986226631124637632339300220736904404,233962301555014424824607952337401552108,233962301564954213651331181950702230785,233962301564954213651403263748223278347,14274088619337862504664399796668290998190251300,413070058389190909374485709340381582427754185074891306366772485415,4912451969686253803995791793448,28559851377696583328957293868883241,5538208121674931034170608799983483609033322768132195973503418264130669851310427174684171294590373892272888762314193476910,27098339224645602340964829340572978,8386803419080318700619971285855252697840704640773022391604,220665883638958728981813157163832843573,3307908780684068553995091123511,204715715527662235232439632857025092920,3248480403915251002112605723961,3248459852176353591022632312123,3169205089899388377286107471166,10160583959959087443368128678880018529743009270915102437458343067499208001,233962301555014424677034017337763700034,13069936163378770895288750537315025535855667885306818960708,94016959327315695140387263616058129800229274424691182665112902,24015403004543045903271312713063751,196734181383506071096749467152341540168,27423036036831769076487460338376010,356243407552692432836389369606797598028,25513157709174282682218376104739414928141933905928956340706640,36348613544294680118145767288315217,3763492480381030438511077399892,25962742157029449979536206826839381,233962301564951795799818077683256171863,309095714134203737180062099618541700163046334144017315722667232037649194813222376344357766329281423004901317141437784,25962752021862809653139989676858713,107673039001695123204156973416685024460807114910776816868728154,3248480404210452950499029425500,28502225811452361162832354720013255841776448675166,4549891071639085450359005602841166739734109535,233962301555048275485426931488739269984,11476308454120877940328711399987507693998235183554081594722,233962301555014424086594065402703125859,1017796326450663813898155357799849828476367701811502438,26936753373896624423361110571654504,26936753373896624423361109497650538,233962301535207383605547890398465105259,1524566033003781931708279100725784360525164,27098388734991847698855394204130669,25962742157029449979516414812233070,27098557082746899278730761104465263,186104252075673897571218367574497074547,26936109630568790988305223232167287,61846441990025262051576792303910200922375582437207864677431658577259142522,180786690857339587454825707719830838651,92085709973870667071557901959800889172404749245822,414717572036055884036554506314368664735621289668068447851184430531,25963197756447100751516811624717765,106265644211640581674403900863913020803055676171799866053336521,14274088619337862504664399796668290998189956557,4912455596463658589289255050707,167492788306722134821266299056900185559,20445897010097916848299105818156504,1484751216127785373920747068845963134423286490103029211,218013838097109953447653581084436995548,13070103765463135331502226614322835946057890073998031691230,27098557110554701905088855444757983,304678972492519281800191456,27098557110554701887070058888764897,22896811864071389121749643670128505323452845140294895725507485474430764506344679137285285813116486798175184711110566777573233584035175915,11240887842469354621104086707618798275338345969,2700641055006645235189246708636377554591219,26611551472500956498200073198607861,112498021908509621475820009055347863115289884623480265897680376,20446768576709662863134402027986427,289791501060241607873256039778228805117,233962301257905187585496059158276873727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7148040134234304088398376370699123974046783651954207600488159003728781995117059730238463931526618893125295235500787797014573253514459071590356801820130994410650125914657944553538964569267353613007438233081773284194376162867587227484293155254324895854292845275191272266850537529460790455768466223097015331422576622864399925427230888004552254755590585758552180184571216787962228986839014778073985033057041883775412236094021657759018940967906741310386499621278665438580433072740509374907041001266573152562136531243815052734569728998464668458748929661084922478947811168346494308659964716132071165238834150825864784114445221709196313521705255454878169775137407849504259480174201629641345046789127521443855787877524016509331558906992417243653653236096447064468865310752866648801401256080589251551920709423570097625941675358162156283593335261579541451839515212862780167170324050521230150519443703201141165181733805566141514927857228269929568238385357716748051020780326626340768000235055679050624070232972331420640238762274491981149617765251503897405109705741870754169233488457429411821596435985226596133628050105952131598687315262271787757422895709693974385759689144871779734193469311305216270655327552534799293351522220348506398023437410889116869954070986194684614538010111975280563563953575405294257965844947490732823675498595692957262241572808858411122932384241295453242858642437051375069136765577249692944099754289638784679850233135009332772114599132403338985322763390414927204328849717974336025902780248697287309478512885387478796810428707728342458315970927510309282909324053212897589944430473991357525975002368448127549760697805773930858290428672867360945634165907362049195267344282577459144516249860834541585338359357672684653432542598170864449798972466015432683799672212198196823428772097947889736390886851748340947346096135897230041577732020655920132949596221441390298549755486969875817298703398300400564520240855616157227066976279839164060852584774933407532484632775892005300031572076290371930141407554698209920306034869617842524019025484886652803824981875357617032715558816742968905244051467809478076679726313867380845836063165320936440471418810263841953888806562470607389423733948056704858217379016167473694055995400210949670014335425695439332116269916521349777961779112937150947862558459672660448400616098748619402463823768685474790083964090197874766392999483080228552212409056137801010369536503062667245435017795629479544510212449379766890748649527780206208834695647660925127785828459504815947422460603418873432137647520116340504571721558254782488668817711451206149276912237599567029409568891770670990590313261966386655560163564235664333261675316910439818409817004651810010068790400505119309664966470111235863406441688110948864796389985234157751959683607872024786493086688555560184182641217922967525652837091893758276999268671617750519087281709738265551402196883050907883439842492592565756038418762082765703784703275077285853101202404010359498792956759411838412647348348640837980645974422675239229069928108624655382251535334287050352806370293976166011782143119650240306266396364494406508361805977972072921896135590701380922883514159772176261024305153542117448960381847105380379172102983937395738503078131001380364555991965975869867877902993905109003780902377484829569564371600334256808282217597323655534907669233799336969517697225466962411629997509785804260975553671491196574620566849911206243764241057169888542576838669075497854582911617461215581372610304160680268098264575770292232637835077525784988914011030158166790507349074)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28559851227771629343926026264124928,289791500535351403258168309819045748226,24015403000916268444427422236155395,7552976174660364961565064018878363545294314455725190160052,233962301257905187585496059147270790934,30921872737681517483879854822070529824324481022484722605762145268655038289,568964071289049055106095243173098003003337260778688636221825662724816752411692328462233131122086721462172,27831225140180690810524233372902716042606282126508139630924117086288256984,312791306084541216591408817785423011011041905322000133524861695283678473693419576462934480760117565540729061143322586,227993396348337177435378449966504608167347657610923937331659977208901675818980,12587719463123801589323496427902490787655573047680154641084624854132749423283945242437602468280385772907877367432895872920465322017559088800037183487]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 61514596095843612682441232943425699469977956866622607453689348013507211168738479140699460445542543933023737781972481810579832215949036725624148329050918668115343379766230193013639324641635968544023513012084082060921153728541675788670976953660539724074989486998728985034159172884014768296125515064284870803981564285063575006300978297835379265504868034275046350942256531711742298064489146670071558178322784339340401131923078624383762241448089259724757705678628033121873625673141261725603570133002232655640395736921833621944387659069955192486742027884625761038273403850069194801962196850362268757830258822250516351907395082726006697936480725627788838949416980196617362631471205305393198440676820791010436569053015762291211087351613989077012458405539653162225053473940560472199919688936275999140693675395414512020046010577082289000720244971343293512436905918729316135869567021915593723524710487319383691174114148307986919538042753431693126432158935185524032531905185018132128840749769851272513126471663414460976462925671531214994621566580439581157890672238718384816863274356322377191075035189606501915524835632895668325135725633901463934858926451933836028921596348800066773485571663867042317877465190560252588414188896474837883252257098899803167872409562770520872928457056478770876113505024905605402344673977711523762718639515833897155893274881108568292640016776575224158027163767139658112389802958926497314097701775139036162604389698945246962674386793102091930329547116411635767092977808820377918804463240999943067139275813510658171087263712598404793519470215289204843677891210914575134178973741542637466999338988554329799273662357499348660825027400744608461037882085276936204208258887618476676180493752057447373073312820465513212742044488495742669413675510238196643099549036586527690137875301232847981014206848753038314933751793468835216795575275489458707424591967227169771863164447459715334835882364049815422592193096096963373972419884650562193409776536597342042182338779219669201372403511687579046575313206256090532957760182548330800202912929008588752289335824766798575191380974634207729613703256246194775174457976636259339343130215311661292758687611222113597661732251772847476983968316161646789437052876582424524300727049300174796336189438366138458863808961200957771141571736657361291967422708584284155695909483636623271240657529625654969490240449504073861762202126337826931998893162730367937702845155023445144823275636123028133443627546939123624500618141137132467339033523338631122784173205726578295501310729183616878758288568984684250949699039876505677667748272128941550366676235517095884920135703451381041614900002099277570181485611067622050376965429502301336931371472490671835605347289735521972156194466773231252303168358058056)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [233962301564954213651349196349211910303,265862394982954168886102676221156925640,568964071289049055106095361744197382015121374515377285118243304473281050027629904866799155225131472756947,233962301564954213651421275933482197204,233962302485982816232872464770445123797,4660953671999889859429131503439789054503273171724684180183043818628595228145320348151885810587126387538239823,568964071289049058090217075857518754377253226446556963407078294911945920573441389720732819225196544237921,26611521761939866039092088924283307,568964071289049055106095154233013334681334249378465721384567565772120796382135026373551202168999480762832,38182532481023097728443445276178751934490813822768612804059494962205452168862807334732034095427835580657992573439]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 40276059724125884702630650962299968715461396432081075380793734501626672371107918701439952548438494951263539646792633846141678626792641498507070200152388750908147333752111408261321732814680778129960472166744462651707229439650561930600681076899651233418387479002697498461076966372666394361022581481459484252740712285648322280669682644851742708942851864099641699990474815170932785703186608118201998407257376467883870361510846810853977835983251586661053540979003221030525805751662879243878775201990583337115108383485846158271004783567807690201908382153132167899255969210589616748375043528341082008299702644310891413263031463195222126862701057911432960018272913183746786506013154375721382285423768565433448144797957648117335265782204452324058592522235491536244705181029778478273231187705517199163329903525398805220876842795277502836374678005985932836350138402756059078170548419920330836177790081006648941257283281029593904833275381060160560176826025292712650776038229148929191771238843239177023789781253573800316198781914830545288146945669872871138513271271199854385393425798045531747366065390237384321791922797655548360575162955597810986206081191548158371836725217108359048564938339954577494267694975074400705744950302465403828779567690218615514735717485154745635476830167039986145535530025240033455385741129086978401581952455409891619269765485168350475685492193815931213727967240321009051122980262784948377477826153970223636311620409117800006510950930108660771005407201972832939355878405930242265477471596099678567714963238639029598567283130304791577496428696892187560532339920776498610816671107400399302398413567379410862787718192624422670330236292893061390107790676812069524094834379205736026456160660461787098966893303155383044665134213632382728058572960027409727699862973598942022136709910449674213321924682314041368655153984941475285031055635684405203342367101523396876159352710245271912724755717241116898917527896265210423008430608045813661906352026431847632170324522329770730406170941659532606314895598470795006513840259426634330689394178774470250144176345695550373720186662904459501224287172919312531156972912057979370737567390749060719469543303567763768204974101533870248906819527245451778322723949188739985860601018353058802134179646435722905748775763816165097171155592445756872552931029848413414772852588366260956992748838329393100769867792757469575605994826345412816721611114071993336325922739510225070836357679963368276631963731273734611587157582627321591992283013577005906517706697329332317874014482551822262605240151904150376753212677715009741963895396854379375040590149996726927066361486047979831894403500534619435957360936685234308371811754527315350279030763689379560125976346256204073372868132121028670337353403810884395811457158180131615809532)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [26287161677905389636427190722732650,233962301257905187880734042928320619116,8478225339785949216873871598072199145385144338822190507337428635901236365959628122544521619808879,329669314529122172874451501947819565680,206045106109543777319896053578794771059,579284300198148260720368032480215871863141414602268146634802176631,354245508532341465924518042068999905912,36348613544294680118145767019422329,265861258920425936322660413900134556282,30830530399281401442425111318012539,26611551472499923282298785941791357,5659434550301606836104835591792188463511617782698791477691824055067697778832867563547429121863552689840805155975748231807,2967429077461865220762482914508515754779265,180786690887019920381739585985157636738,1508709613137665801482099936108461378678161753276818126,233962301564954213651421278145123623631,3268310416200443119517873316607,9913349777689216016427374089489096043613230801420077730164224838126992327569166670984820381819652,9913349777689216016427374089489096043613230801420077730164220850443004972821547959563639540785938,206045106109543777467506041562559914771,218001829652820687655492902081750344471,26611551483380846044780974320132958,81210161378830057606573048541094674789279586725233276765594598188944892460197741209722868914387526596,252563623901301425182015849711947097029,4575714141275981034693186757575,26936278010965872715445920715908040,197410560565628334866672785679809553356,81210161378830057606573048541094674789279586725233276765594598188947164129698312524224858607392498643,12358933099671671142337433285972583403704229270482453701600,22534418422203707692958349961087178201611203296876492201594516322887765104928615233263657406753964805934186287951168265380449879215678463]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2094333507876845778065948909611810943680538129759277532336755817159522915885543657090267792858787608562702447893600202587152424574997766479344524402080136382636197896124602788269232023634999399587189698014128495509672659996450261097722591291716497835319129619228379868645583824589637288697960670558697637626281950982457144795711980477462086557821629299628031944780698740144757409690234272019693395711791837651276258510889045978403075625319167199134217121600700780617442716674049398383986775133927714952626416306556047489501820551475313973177282612737425188045058985550802031912015756904469329988406747600873206281433029433897939565827796479209560055172471937084232428035966148003220286791551866198992736570282710826506858516319684785547536140517786554919049691749573821384312724509253621626378775634951360241097534323169244337977193130258289370072646903757760604887079504383163485986194784081101322316053576910948109862730152793481763448392870379650354702460076672580879189372476160668393730981133740950450853959279645975021616219972427014020306193243796553241043040699850586317736959108142350419551474998995576717310518033455315932475510957762591873791844032092777667866908403399762281035530577252949543863392410976993797760680623919922682786915996203011657588195076763858929076662808621196139385978620278112226345108537086428375008254148696296657713212168138397647467958801972646035373985330014435441619790349271114723976932494376634865343117494006554735417894428673118522735980293939261004977812261755921814656639217591075155818750338949813657271339807367810747631272148987031322207759122325759866798814936298091396295359632589492052996396909355990038199783325649657580545607969133601700365588817782456867896172098572961782155497686108949931590470406340257767452316274755404119589573244013553771773594118077562084560216956836544774041812436552728585361814625203306074989035823159216977317708717673966832556207818715057929939297211177689581433847003990091677893179016760597721119158581510792588695671133981549146234895476946761387728929477232707174352607236292874265384697585706945128293590398603330128966899325618059151118441012718457657997053429191145402468708562349858352595969994919366946786301038775414031998577439311146918195808353643359834044000184261690312843869392870094652941874514972347529148868726252069248884675944995728685538721574312385792135345331592457258976970046733180615816328812052091633224129503742783494562312855460903275770694297535307120719202821408436279412823913112878123222143378374811822083474998769097057123260233523318169418031054497113278682690585838694656172726356731988421449982891437814318894848792471943061127348836358731366181938114905061435036869533880584065364933707677229008814652976951589994151094117643443889783882298857661901196257469695565217355810142987535474021969071848348885192865516951818104348378176032061028108)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [200727545178449031542200016520740283496,28559851227770596326262297649489002,5516518345920857878089835914350,204715715834672573900997509266607875189,40242766921589124326005875112584311,2744207168399913752238682650976444156224632,10348721929557946407712505632402277769360352381,185631939644418413812698728752427894909058838602878,233962301555014422905876326294680806531,1377628530141712181674316755132976568476804,612000140148168525449015329800489908852693055311382676926533546762301599645481411314311219336457182804159749360297158,70273907754914997984710537405506567962513739570770208835881869044917701051380608544147335572732617927,4398207114772415571754307977972508741844826702133869112055481312141047324401850909921611413332429585046052462666411254984,46360584885946407930355741636694075676413087862642610026361121274048798297583916646466040543111953641840137557109993602393292,3367464108536527704703445378255,334985983202591685039833437221043315920,3248480405686282557185776166097,233962301555014424824607952326395208914,334986226631124635565997719190605931731,4660951429520617016234467905614038197569526730659038280936396744222264497385553295826081324320420770072339668,4660951429520617016234467905614038197569526730658033895559006787286109273451990144500287058482462427522901205,4660951429520617016234467905614038197569526730659038280936396744222264497385553315637958394070770826405323990,568963797548903444364559070509526147164248868488652133903368743191192402486967977377274577024205646308567,4660951429520617016234467905614038197569526730659038280936396743865436237996751740030188024124188773526381784,4660951429520617016234467905614038197569526730658033895559006787598330597925859718997693508139678792765514969,568963797548903444364559070509526147164248868488529528266480276139369907764405228990504916317634342003930,3046560694211244281532255746369225512481093173782755188576896117557922788853659257049644838150138597958131289340690670811,4660951429520617016234467905614038197569526730659038280936396744222302610340201004795001534506519998324909276,3046560694211244281532255746369225512481093173782755188576896117557922788853391648107262470672440169338859509004229518557,3046560694211244281532255746369225512481093173782755188576896117557922788853659306056952301591367926958947603748917191902,568963797548903444364559070509526147164248868488529528266481078977090078454594611646350208416824583890143,568963797548903444364559070509526147164248868488652133903368743185753202015063267636262552342470678652128,4660951429520617016234467905614038197569526730658033895559006787598319706231256569584831719431897799739942113,4660951429520617016234467905614038197569526730659038280936396744177663006988492049543009887775124047060378850,4660951429520617016234467905614038197569526730659038280936396744980489834135594502445336374156549458856355043,568963797548903444364559070509526147164248868488652133903368743174860843041304879978504350982741088642276,3046560694211244281532255746369225512481093173782755188567022085828618164835733537738459991226050386121022682043112334565,568963797548903444364559070509526147164248868488529528266480276139369907764405228990504916317636757923046,69453588567981377485908089661807391011260848204181168689376067283416489821310245946661439568944932071,568963797548903444364559070509526147164248868488652133903368743191192402486948170336646010939809676240104,568963797548903444364559070509526147164248868488529528266480276106701470987431280322149908202972327814377,4660951429520617016234467905614038197569526730658033895559012999024923413761714302789684573171322161941554410,568963797548903444364559070509526147164248868488529528266480186909165194735693536635319377412832981263595,568963797548903444364559070509526147164248868488529528266480276139368578211801752688452366266311219717356,568963797548903444364559070509526147164248868488529528266480320713636385919432385849629013303001211839725,568963797548903444364559070509526147164248868488529528266480276112145988858166295737563901921880350762222,568963797548903444364559070509526147164248868488652133903368743185749214168777011097103063022111234827503,69453588567981377485908089661807391011260848204181168689376067282087261825525330073757632511348942064,5138005863615309089452603364547184273531469824605438369306102369460629171394730607572984999956915355652302065,568963797548903444364559070509526147164248868488652133903368743191192402486908550210464506689695867053298,19536009023158488156129296051825780808345035125266912075140051796884869553284070737156742661789459167877223505454490889689856219702994163,568963797548903444364559070509526147164248868488652133903368743283762498893969357653852268491660949824756,568963797548903444364559070509526147164248868488529528266480320708191868048677563393586453499695071339765,45397291991282169245664115941065930016057091560702848264230714934655210353896550647984795280875978409722245129462,568963797548903444364559070509526147164248868488652133903368743185749214168777011097103063022113650746615,4660951429520617016234467905614049958145355586612794041697748393742327543200279703193310647847958099943073016,568963797548903444364559070509526147164248868488652133903368743191194396653509918970453508644548861076729,3046560694211244281532255746369225512481093173782755188567022085828618159720477807080299777513153471614032113247348434170,716787771085465328755867437871563976389937819963292032336685888375703461407451737347191978321787308057851,568963797548903444364559070509526147164248868488652133903368743283754523688293545113714439282819923551484,394058244478055425017387393762518928251712787335081424497531222525109274405494067203395888425626657144537133114041597,4660951429520617016234467905614038197569526730658837413680864370437821752124010650500766048946197920967927039,716787771085465328755867437871563976389937819963292032336685888375703461407451737347191978321784892138752,568963797548903444364559070509526147164248868488652133903368743174860843041304872724211527487824792233217,568963797548903444364559070509526147164248868488652133903368743174860178427306980266275075584294652060930,26936278010965872715395334322431235,297767274722768139061941833841035879684,6204263384641313153397234440877337313780287227793626309899,1916619174420104952083103929555010114069772,26936109651122743585088175274861837,568963797548903444364559070509526147164248868488529528266481079031535256999645871263242191201645191341327,40242806545342526425341584798557456,186104252075671479867153090905823683857,40891804034951787901631410705540371,10129093363857119491080892857366517508394820557447593724293681745323900511365471430692439482823998875497506080,1355845140691142895607732613742454662243621,27436929818985626900963741063152436441335177484680076798032798697618087063243150582776758265148362375353746794489808360154410,69453588567981377486056334295624169736538284734064578616290076693769894729687742884444349579596506411,334986226631124633057204518359857374508,568963797548903444364559070509526147164248868488652133903368743283754523769423183528321120978608928695597,4660951429520617016234467905614038197569526730659038379022104978790520326315032944008501394645345472151135534,252563623901301425181817647341434742064,2582562669242649709598496545012783542203185848312444813541195964689592728527496941309565066974434847378115620468621944195,1520651542882464914116327461320229035123583862231278980,102049197582688409021691075158046078727071713561589789710361990,5376637732641228204229589028283186033801411762476381428978574892864308233488160333533096757903577004436274770440792155528,8478221260740521350192304423493134912422260895017511366636568671775541411714216262710124846622089,233962301564954217783582022648610596234,194748527886597060954438363504550474099199276328332,74556796699004270321168920005789634067345088303873668662070313004634669784971366601561462642734800151383633929613,568963797548927890291341055514109048205890141750019157999588888527173721256168575229429880139827743139214,3046560694211244308410014540268624505806247285215100861522574037907152430814846535905492916803909610942292278972577326480,1419778165224896159878308983106275231617716926490413429394038451435544139917726552793896866102908012801022321665893585677910926271904,1307705524235362103491457352333503247477071118604857828405319833855398,28502225811452361162832354720013255848373518443943,289792230989302851790688416096840197545,575683852328296263029077738898548800677762006205693135364426658816491904933514076634291875159783296312746,148885219453740491084885480326730098092,1034939616673089504012923779061547747239397501932121349025090406900347801051352243714840962477,168167219654455442507576550045038159283,416361067503887198254797402185500745931690977545593027762563065286,50825203023390201360013238232121771087845220184272812871525837,312791456391266515483867323811454720002314944297744344390345571580368889544783816720841310322676616170645736438998494,312791456391266515483867323811454720009741921602873264312414030933248509436006497157041713669773623421059065649931743,1886655077322076355524400929120485736696313508582470712379877909100637195218864526512144402128082794216559790734189636024564673895500615703253148737674369296793392240642930070253248675902440608618142351288436859440438814207]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 80715227586032738849118240078989516576764097852750427268729075022178475136910922101748863795244337532697437826725882549741039230643347495143463439917340148261470180913772095984428122189770778764183461160115209293684057370765202534661405775277627722338910274781723989681525236821908699817603202036908240157535925564242706355896257607687287589513350713656076813189284118883926945797116951043240690772757919851650541774570512440981925180526026329780764924795712078557459607929116429779650899489551314344739121425842974777524482420043504172299982112195108507437026573258345870175311527183538716275986920125756984740191194747397459705370221911697518236598551050848962815649838836610285416199301324006618542459522528254672501913160371250191830343739109311206598138288042941890159843740051035449064290876237036375900431999446042467282663612270562726264686422895260348678323516001349495554560654124257058204605594171982382317654765950740158415777102385399286223163333195268389019483470218145693931151697323227262599020959622046590202361649755557541464445714416160080936868714098843437065107883717539432087289387209742341671219765524582881112948256822636088009637415376853322493645093136164547954532663281802826786871941636207377745907706318554066505862270029030044880007115457899247855729339932394705799070162069627610049799131231145908509991158307683986306911087256717660876199456416144172885391338622223372908839475851382684457723058275231328204566400882757752677764311722328075383186109910486113273552943464317138078188591399996876527387739282357735024767029587481364375013182619711929952411998132188036937597041046459176041126551308594031459496314282119394762174951364050424423077848893179826337616786119871319292447697553386584345910601466087132112860383400981583889446157853055677840281894207465622986139508672892141756076485608253443808812668111142998087591601297155802961877820147593858184015992152387613166464873183714086428710341320597300532867770820921084121648074680801562778184544320632896930722377213483544246015922860228007437864354909405890790063366751196224905307486735521600811646568267184970356303646366403775092649571862327625444795470393231068190055573706657643175405803488122517221868006899732929407297857405850860434619934048504451564951381799567603648293378317795554946689740501116244461343852704569368030734891966661872048006672391003155563168658899706483986486176068787009535203830928010777988170757541973172325598752011543351792382869823328819857933612807518901222925491103536084118898268451586549821956919415927800523437992930853653169579880849800299791748303190326984526027762251736307666303951236984345083640511727199301437700503926363391099197137923630540836122803874738707277455069157876470813647720261933773743390788702323498942829002206283452727244882624977540312476709999726472063759489650549294125312293856392430297072472555350292437134968765291531667784938551531569841360486756785954175318133894258909122931139304365954668760005812889261528069396502933524085265775949544367653811113820102668981272633715413497336669901136652955359356567693275637515726403513398953086043852563195755334754812717999013912349533279595821111307825989259765482168719813282832)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [45369364061650592235575830945220899748524537306905983822785848925670150861200794129118140365238496762999865051316082601731726,289791906470754029510015992413751486097,45397291991282169245664115941065930016057754182278616113731871893821063303521641063112164713387243418343702636179,28559851264039846654222670534551195,4912455596463784758249345558313,8478221260739914243885264851294868927917115045807429704095032329549479019186830988273444737623864,21696115886713367581569410883856090192613504910596813965338429,36997412993724048609446432386328382,40242836246231619959596417774167871,625545030881890912175553662758258033403033032172034445676252222207505936242598773946894143515964894668155779761153856,8238815992433885813892647807708390230109466402317756260433133783178514106843457903288410468542402031431821136,2444729436732167935446408070144360304125780,23418227116108110272189457388782311002565879644,164063996791537425579104490436373376381766579398496,122767824984565800808676431238838016435147937166846011376652146979132017852051867932092284078091511651,2444758685671766994305384023985610399950694,568963797548903444364559070509526147164248868488652133903368743191192402486908550210464506680900579338088,568963797815975165607594656394118214486080890347869893889703813937528925157155889672435761479918203021161,40891873363220617479515155763832683,122767925149707284351805473040242105401274039623840726689130654547313001844294631505357145412032636786,1595389806252153703421801825166832420255186735115380595,44542439653297771605804686422222721,4660951429520617016234467905614038197569526730659038280936396744222302609010648401313863040772183226046326661,1921983935365441812475122746504782826022791,20027925820055621196173047659278652366838146961,2444823141139631960804042198555007243102105,1069691426925276478632840243098,60127351070439651250986955153118726840687958012127916760434828768766585792859074259100977879380193365252970227611,4991221952191944512709510827247850710756106831907061169823194988407602215959545871969834619251274362180970396,74375002863883145342908960986850421290935677765415030268180295650270223121298539535089711154110506909,609280023460930726649110208404278651215345072254279927956932981983349879877874251949442702545319161341854,568963797548903444364559070509527582781415476881444585168182176970498967675815393456214678692377697298335,9078979841782610515491816526715139317741171602223514437033727496370599542455806667552212092299168,609280023460930726649110208404278651215345072254279927956932981967013669432310029125915962197855227193249,5159836853800137316764074813346,40888090232356409448116312696814393022514027166982645103191613345035077369476812581589767030810507782706430060451,492563259969041623048085136615841369234438762201619127619346042982346066737829538132758988463606594304524084265985956,492563259969041623048085136615841369197382578664307029998982881845043857137618759632310971472998643808862821509343141,492563259969041623048085136615841369234438762201646094148031422906964902372793287992834645538972597411324641270671270,40888090232356409448116312696814393022514027166982645103191613343937657681920907818381912504709413714074565453735,492563259969041623048085006244046124871806230854881764022940464976209470587528310835320312313124524034410161029359528,609280023460930726649110208404278651215345072254279927956932981966997052459730324423043616186221027501993,492563259969041623048085136631258511076286930461949984370677725022620211896895385373946399266398857288014168093468586,40888090232356409448116312696814393022514027166982645103191613344669701960144086852038845822631437027792446924715,4991221952191944512709510827247850710756106831907061169823194988363000727556651227055523171707939088964364204,492563259969041623048085189594691279717739651720566658760372124295378033095443612199707069637285723381457063038265261,609280023460930726649110208404278651215345072254279927956932981966997052459730324423043616186221027501998,4991221952191944512709510827247850710756106831907061169823194988363000727556651227055523171707939088427493295,4575717769086439512511479326640,492563259969041623048085132554202618988856038072126314063040477879080687660238797797022716696277300779265555473475505,28559851227771186676115851883587506,40888090232356409448116312696814393022514027166982645103191613345035077369476812581589767030810507782706161625011,492563259969041623048085075504762079177624093014710725763342732956420845467001201623416156681014285847384681483446196,36348613544294680100126970463430581,168167545183314474859102527391757248438,1005714022273595635785573842873183753795518717127311665990661459204088128712854906325119241184605588531127,28559851264043978941092154455795640,40891843652655542505694842486269881,45191318283739038639238790670100410,5659071313056983831223206355997825973942464311967459063730948324789648281587223547850973959480080210806299534946096752571,610791223395184869629294092684673850144950568302341948070303001209029374954050563308313004282776881377278293371365308,48102813046637625124192797090151236358851658610239431701358791812147128223326912256985996955183919450996397418429,35537247895951966520913191889479614,26611551471291587848570910898628543,1005714022273595635785634551275161182131818417535153252636113660137704836317693708556365319568456429971394,371894615992583530460480437789212098691539694065277732979372813211501240155641256468104750208566476684607644623808451,4460688102808745235149596245723932246663079877,3479275619725248328994404160306048305324992454,4460688102808745235149595802857950492928092103,37731410416772917136238049269841516133184366960939613735530029781805690332490524296340317386577273476736901818312,2967430407258006159068145383198879702984650,3479275611749555806009808925782865945187952587,5255834878737843451809785990794472471761910852543265300065476333768119054813985013094999704434068343159228073175165282252,291109219538546922149200656245699139077142633476462331729603444176342481278371795680140427020784505216680571646985005469154781133,291109219538546922149200656245700240514721730089433019142279674758835151808256521142701717980130958511116471373625037734212118478,41657524977319447509379147341180510025884494833615,204621648525601571581005268208812286973050129786832,371662855671451455422883413419252094120168258170747397426392243384232079575842117726778368533576699767032488684685749121764665297,656327848222806177274119754429099857641773896786667654904611192976600126113583092948166377380954129689195326658947027,2384766726459776386246251959451389258831181045564808602922368058066814395849308865935921707995013931967828491351390949805130298533846,3349234597044143908809050422748100151530173032797860937259863122267832893462298655123451222827216167327060428331289782232,150928744856492619251353389318152581586164972101925714383227529748968694776528616078442685713537411034,28559851264043978941089954895538139,9119512739005482908813976144613122696358770286547557143842635525027271864573167573260812694616712767703459804,154207973622649109478481197839203608541,22124517204281469781004442167215627727972870110,566288350998260233578997824551878238840799,1676351158135453029134208657396451941024630504339285984,195846304571209691234776208689040940844425784272865,539746387423667312336533672536162762918607707192265370283100186594,107677893947568586117052800674760805224943636349761905347373027,1480962036369759649853363083254763178141670,200606845443738671653832861796552780515690501777385,334985983202585639082263545993420875754,41216391921714895419078755432703979,492563259969041623048085136615841369234438762201619125973841485661140024582860355575408483480870728670944220917377005,298447060042296469921267352252467259374,552897581957270670162206628158677958888383954766237115851091623852830119087576326347608490874768393847751466280921083,23239298483463055265416183735866890104927791103]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9732227087951568732991321368624349200674984618847005924497391708688921679559246755081202609546858200286420364232029773050021524593400295247197883421810230233616003372280922274253230240169577495858338983437342700031777890099257818787936680861145718663258332988227999033772005876134221746722238047206466438000420161479984131644745358166997756128894157713169637040769723276149389135155381848242004092830602410220868150950098357488985276437465318514826537334471298346106657268138805334877157290106846362449765785430524369987493275788924428290668526335208629697647382077533905289765286178624441005503246910172116314520704689801985098391603901369057546244213174588094765381358965015683145633558134872208672871348094022109907065131838187673289992604350806209592254002459132672285962945919489756273747349095685310348136652268851104868185648022674416474206055944721405762497454419976256401046300002936449668239064257359832131694294871776514208024445322908467850392608922268709431772257137334463716420190490700930697586028354059752937840321718082253584341481941718331212269048197710259340946292003596910702471556937995794762913094089966156531888451863126497145676923724973505409268524818530728703585668646485120062503948347050440151662214796523661736888749380436510236886897496218880166793781867797268398675676487377660823576614580040151651523086377228522559631102574756781064786148184175980514218898311023373064602930034477566016498836496471874521823416000051033510517705280722399499549556854764120415987936257462581382714845082571108712347595251666043514748530220934936813773989071692372890022756537946697940078973056400258384851712876528196498853346241451606888792681529571701875873362266182022422948971684403899728643783338231727324753798271364108627238234430245547891908274832592090018086222105481256761934650616349022374685299868422900182899373959556573057452881278069113132369056562566093272051942523957459624548088916532173578678823555877527191393467058304468884210176891893349940619023910484339751136829433848082978795850534343135995718250229447722601190791041680719292030118727972048028666467678326350359095971308253526278910581724322532980692511519693552680570979455495029716235863280271267881902710343103471838126174022351316587710098291371931034053963403485159488150167616422547700670972622478739315515238626021935347050085954429677474750705351198474806348128930810150779317809592199977682293894615939205310624543920318040795511656365263251641094541037185070578101920199933429537171789667133416885965655550335585355257220776415544511258874336010812233888465368255689964407164385872196398528465855254152462117503379153269943725883043881876387871112952105639629074875357352283735857036382020703775921061718998764809646268394884683774192246209847931641518129258354883607365825897295118562433911391949705644952796224367475572373414237468181048386084892142914428540764655976305579429265920680472615716803262365907816471682310207251716459552637466367731582010966844608368489248654653042904573762582329114918390582378095092351940098022535530451549064452152309052505582898452596761277358862005464952381087300441619898607421896344398282825376655730267512152913153852452136804388485050420878732315666119478422934287112082127716500374004)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1921986594145951935965295767297415696197632,1922051727291469430962465861900058052634723,552897581957270670709019309355426800770624122279788612670769011805354798322707269242386736818590735861680444446714088,81849756760440198737547447739416320406693246773491,40891873363220765341768491141441876,4529336991393961323248741217583805019997493805410912996872006632390664515820221219743524329492130772000817539805549275503,4529336991393961334448286182150012345366033607533850895714637795666052248280810470968615232577862110725491169396099492306,1270788986803848063368706514283324179198990491129478333750954169257314393232874771904846034925052369110035006247408255266668208290936741206446573171529814216231215621739791814759451976312052361727]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 172580493291236338925367923641701128212206250178707105490961762813839544228794504710200913081044753542443004377037306955617570316913898334315874599170428449294882303460689580014129014444560780494836456095902289772217546298485122666213883154758596177406767913442655110945679372955266716880327135203088551953692738578644868388547203374165727360617027629175148367628548903079704100250135856340939442318823544123912133553384690023222826041694237845534052349713103971956137776554650038211373570893283435845447228527323657020048013622826763013093705636681084322869345634113576518117784164928564204155511476710200771997130011780435185294108403805945825629675170904893420144976980928778552866440075047451171867187768494115348856074204816671580038223758838871019343259068184311234076247432570877050214613508307641414737772723670818269198347705671782988319301751367625424116604153023305597153302390814108391161505021292395267984781335698330460852886761219564868033463147111057612142322051251220323096106888425433788969503197551207436707089165569370583900860857327163090509931303067713301401415610008058977474669919826088203161899748438948599563185421810764736375441116087784806397099254552968564653244051796194777334097508780763593393902568482301650089934953494244321678091513617111500715248349355807207069124644989424507545105123918900474439329328526844724297572747310634503224369647299796148656180181659616491358529926250404968902637166397841351672835501321040329327445000274444235831311758427770823673490341927858638211990980462938897711137747481881695294095633228646777475987450869780568729565967429602624848326305586756073496028243449478865739429882597736354599202680660522638672225758956486518485041988707649209456205365808482093402620245517307646469677618278473611875441839742977999960083837931920513527908723569081940637506134336967468811716879518277421688276808293358156272842267477468085869142496888609502708356466274423910965545633673677909107603698022137378896706051400787236730435379099503516336114371519359236895066595678608481701017062793842360920401615476997525213296136312314354141167775826749687557241654129662344483182144939420881095081278112472272772212188897384864314088734606614879659285688689395633777830560851711320776010465979248214640346822679445817933182663517045325358882107224184359430659161716698947211375538708094558558449780382009782123956454943303667047678044619492100875450032890702969162058538124291428506556846272945635380516422048112117860836204130167120325493485703655689912758280762784470399424158579923485234670491418071147838819788507275027601507833606358229698456806302475237527919773067073000287906731926276872607983508918929230281192907924769268091986469079166330494834032034995958050104556223318567148338262416382762665)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20027463150364172368701878259104579957479090970,36429673882246341224712476596775738,3288119874385482509203531803520,1005714842826402071917777788527019831599751639820939107156502529591553992941912344160612935654372223855542,552897581957270669341887437148001204126065069400311593728210658640307435862273387388335923352037778336654747370630108,40891873363220617461566728757324765,8239035488239172024769562361812408172077883393119054974567690314664625026457126382486979900633138854174501856,4529336991393961336688030924409302471553871790353652215016049182260460214660277623111386473122664032763958338856782244857,4227343802576221083603107289503476472639682612268494238230062129092280808702495079336394971092350861590070287519650094601821216963224527322819732679823630834924498251262975]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7736758278880700881202427642050155188562400255913652086423857403857459684561330815165679420204761485863045069117673748687154023833052855414357484189313526456067317548822148861191754749811165046332279665442838882151619854888644240606660129245503191827308963035169481271829572255701470839078724177235040247145106520293939284534153833133735521423370337285946945796336410377281556096524262346746990432872085518672447179393939965171728159512487237280053095522125083293502499531077925759242472046204188224278205919726306832251921163194856235229887657647870264399685099322359657951051468047512744382846552237781248604442940158051100343845346274532782793189796278092096443849952675552970946627582262389057045499250161415501891809130312951213584800611271887132520247325206218187791403290549904895976399658181908379193070891281382420960213220175539469664736031055564329155582496217323912665578201164020093949661848842711263472807316675668562693032157864214491464639724149813590858623215493718044400623112475628717790955622082014278668071017281834223003254242292321186606503976674177980865382909825370375563365663004986635881670601018339494663280561961524421907401677971446625459417127374832745297833147215174839614270538435886356358639765479514818329617686348161016282267517909807884536059142124016502493521974246428853486357042931067577707581264513196378273352450377604470844498572283279022599355933079711242959307131748173406300898806717954056462146224933529466735262889382433316974264466915578885343491371883160700725322760858522906544703875422083381433009147120054990585839735908855473511855884004279288277781313238856217150028901564509443829636595060019539846569870856417790723337852866723538411596110467415817469272060537255746693455677054429637945927679733447958683116186262148575259975288977264754946493721154751435250172566778371691891185565283336314586591828012886157220487398047303756254565147254394434448983196917590782081619665095427413214502606411637299673937688670422364438537294160770137561561709322994703200887576586321417485818666460753162650612959864608797931793016218968321053927902127687354817695784913156369379770493799235940143220549295036246109032247879903896433005016049931685788535863398973852904853144276044350991159105647980679373125350692152882373168884306854146484826900581520292301902023020764289818184244605230537375678119014939165072725515902035899844870505119983649989037787334071765433498222984002903265447547611866964492416906865893344102717720584094532161821207280419696194527311961212610278103967103381517129541516872595353352353410733147591533207355874294224659726059254094955076795614226190657932030908619388973564936123208537133386646511917703510233978042819388910677897929430135987810103483442271859020502661226555584021109942127460)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [42269304267289058921740356926221397,434691563368087231705050153865792029988200363390299509169477398869963199303192430897957559659481414813449906083179611,122767925149707284169650590856329480730989805912204313057684239721370419599319440475428848609093856370,20991059121181031443955073126313659053696251586809293641806146740308920923292661162250039228039680409122908791194312754965627,1921983935365441807634401953642822892629216,1921983935365441814892974800071802889546979,1486422505706709907511571975740275187363104,122767925149707284169650590856329480730989805912204313057684239710736271114486455065471608970830523683,22717804155256761445382455558319398,5215247115260796417376094080032997791655805150424554892023496988474416061215192944404433387142569629537358948481410116903,5492754388151029694649836580775963325777546235510874287408,568963797548903444364559070509527582781415476881444570201674436935833320531938966147333724868327323577658,67492380610020579971632543599914036160837356522426430627780939503345872909822639490530001384944036527423365426554,1005714842826402074404576177302230027547663158905481316958023384021638557269852723950609262106249156210051,8238815992434152828570912530777946208362683045088146619881957190160466619560611876664877879434574134669061576,67492380610020579971669214226741970360032598265834862183031594340905067930303796614814640088167124890436489031125,552912312071416197070583212723821954968619175999720510572075172560312416720622628034190217493102230613946483085520383]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7249048661117786094190997683548059347692848361984698098190415931045204968459398607491310186840514297055061488859006391758892066154797080733155465583970917121657377071963973920820368597409245253254385514642528284684009293590667578868199693385135842546417438522932131281422711802824159789738339406769398628946829945048808824255482137277994484795384036044921342395073833378581137408419344072773528843581858317710383945719188586115790783665460126097144958711464969804908661216175991393314616468562811163144518328844554412136286867420000554851861040246686804173108790202176782951003594994806453633842636307630452470025784702287499294100818726770737281317861259062531586648879027429383085898355867066864803820847948247625435240505291699978100271402217482370767432790678295728149937158651000561515558982480226412405998146360958474066393902145823493492072658730095533826689830591042006709478625694919624304979194512222854617236218806279960552496007141877539641395385794946113935472780533520890676061199776628369969333929305738464898477708128764758928443263484076189754070372247329153771802872218938482625141570668585560668381809511522442469957300065316961240395522072593943863807378838013060792853544480796201396151741983805283724339624159296402981358381981748854084419264381876311893427890052872232534025976457725636209049358818121895000246771002472590623947738651900675689427380459850757313602614292752525338417676552365478741778562150427485810038261052357097991146614276590282866556261074428157477719369635939304099295286323192862864627126783460097544337232138803894225331296826763504870959119529788520444826322233007648269447388342444689133141654402532064343465646781151886385158759207378144895482539721509905204256677520197706744835790967061747213834601581278800434238893028310683327934163749684244581715161010914457304553404290524403050452201449690699521394128680388334720856433991413202421447500228939954986462023972603253012524981716216441179619299110450286417979574657919858208064863079647898856012097038289114108856601655685073948001841887506625297201354688853783448833989466459542077596033790479594824734457916819267246665621921295054450341574281566101831603900711744291382259766135441775265832124341977189797889704667190706435138676472341987896559347879846524551076987085322161525250921932421168632397353976591712666397294558079320479523995009600958528696475609123626048804765137569700370760126391276551143308402621768337424730262306105962035475622394497156608921454516209444047826995154533073711201912604218210785277522879304812409782967500452842457289667869382473269806162257542164653282175435582447890525481090865094907633320373149693517058679869152186233909252716054934938545730184105567573532558208339850804505117207767168379995099285589539942283918594129387812014758836217729013265094908550626862433044)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4660951429520617016234467905614038197569526730659038280936396744980533396925024909757458420201245780725575271,25962752094399687247799226939223656,4660951429520617016234467905614038197569526730658033895559010075664793267983556102791160670119256653371125353,568963797815975165607594656423066236795409939203762640141875790900846421323566030682300157481896485432938,4745496987225780777079216646635326077150572158192298490563147717521017,343611360027686931152521571837562433337,117296256449423823698061612371582273366576485773121,70273907754918977420541716171930456419800903148000134011051750962848479508983362243157206854367555396,307077712027238071045613559944280256340,41070664446240822753765183730899382452946527400580603609348618690431651996290851224929384595901340381828516752021051930685271,10714344916159557297325505020501202655483867252152826714024431227359486520006609588663542440111965,26527402859800114993900176888051298986636583759777569289513154169771694316678726016108551752134699458690837405854411178225506,200727545010118201452094737159212543843,5659067617615523707893953812774027632799636306161027874990662292041578806117549507207211424880628585855299834479087038308,26936278010966315509361283783241573,233962301564954217783582029248094809958,625545331550389953499452904498855238809972904218708510578907929229677659997480821165578498782129195799678585684471655,233962301564917944105729211209777721192,371894615992583530460480437789212098691539694065277732979372911297209475125359496973759667042906457602402982545174378,388071239078751689385291630,213349531677479420857124119942004846453,719027515827643132966424880152132420843305701618777755167032447914239469659804423986658688843961883275138,26936109651120529921753928060546948,82973973315664321578177010310100253058922393495382106158820288653751671387677170045028846285427978146964784131974,543080985370383168489512812383991759110567264682852740206457630599,5094286650175946289375548724306827282766677640484222694333365362807718628709296195924490435949252501662240159796241215382,36997412994932236667391087615389591,492563259969041623048085132554202618988856038072193708993194682514949228733048799201655294609126055309728724453273497,1747791264973750805921305399223706556936101,43893620448823244052956347889725350,38483182627596004222757494514170454568473373200265285753907843241343607515604592838139545623033964962382184820647,38483182627596004222757494514291901024249663056540342054770617493773149983840117035676816177318620434799477764008,38483182627596004222757494514291901017012326020143780557256475397113168380161425962202177999784152505968698175401,568964344695389652982585849031378952691535968952281961168482049670402449938700956296171275518161128107946,38483182627598191940741679266975777817326939819128438850744188596556896226628618443327900246393361114915101847467,38182514110632894597074259930039185768834191790272889245839999499606680438752639705088246878211846835007708573612,38483182632078228237778483441071807377065899073390615318992059960258103230345902005718779933737607467379655290797,4697654129345215359223326967024766884897136682574860635831528009124106523977568496317295510659382879497334702,38483182627596004222757494514109746171924030506029081290087102051790639625459232796374747756205829757238480318383,38483182627598191940741679266975762996844143139821957410404755804885065288174252996536020102380870477096329260976,38182550829014213366999732864019587672725662965751300446334354327896535265413630210882497646295324721423640014769,568963797815958862357076315836406382750167366267713561778095759372413340857798568016887808632294348009394,38483182627598191940741679266975814878032722368765987241952934517253594444295163304039476324169828975559785426867,4660955911744632037233343275265065428362696090675332939539388474555984280530392955959568234833384160844951476,38483182632078228237778483441071755502209920755735065559190776068075384965392771798746090256739971922297576599477,568964344695389652982585849030474326994369436175535312848101675390298778183500639389613013143099306782646,38483182627596004222757494514170387869514549356050637772872796059243917413767481581038855538326481371515114860471,4660951431708335000429169179331842896740832802338062850403774198896064933377954193880786321045230016528494520,291097320531108698876928392755154942018322664519964479856453045171735191855686619109451443447529158832982351413249989055726333882,101244968406849490402339717299028950456121632667778547082964938,48253119771935150450777723848345753928603591811503182462189607824136492824848268765352322319379916853451027492813,74556796699004270321144473087275194405631115066518702099580141087714557173599710017794391783361108668459815907278,14318456040668753723378502089925511790408249297,679722789401933321092136957481394060329396923019088267319344322002206202207523001511857481317609496930834241923690451,233962301564951795799511799911164981204,1916683649767068768919033560697702028455893,612010661857523690416159619296613318079249382166197868589192612137415605037461508245937569241112578765413497641742323,371673847764575335484804653749032753488392729781943910273212278944997222416588343920468360798807433523613723302299901900607303679]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 43674720452988928018305494024655661783025918705568403184709564984935475150442061907642333600073368796265229033664087334479556418769934204917751294269411819593095421071784114680906917506972760246811599352144422615081172649742116697708735782643826542157595764420502135920704938684233486288925318534484538184639857298305471330535201759385817596530423955684759352156218614121973835664988018183002267368714836408985643562387486012332380351241262936268800463663496994248871853046664965836274746087978847552753040252399234785870997237165000481663414416157857435891874566469824723453195851055641841450646448499398157844982959615377834770709824471589734879936243884688674607845026796118206586566260263155718263013436619681294327443812788739545889993252915856362889514987389241288299371353068955375945566840200822505505354883114398603860784079624943409538393750888625775905764843264345426758467542260489879840068887181777433301197427561205111789429937879084597565400339308202595972534395757796601168154204831376675301022206657875517163102735601869412919098667988543372627658044738295886205433694810793568262486894285867074041319900550884895046058534828310506395125243515708397942624652246194579247194407042124845403181497897479570805008787103134258833903622247495825743072843652656609986589306198649286245268735993876727506685415504007867011198039752370278926197379452325176024314998254060111287410469471413797825761975706617376888609014326990822009323088262615703816679340698562261601060650450292715713929260657299013105758202317444433835954946646366648851570356178715985359833482344890566258719853002386094587631433882672423947710010456382047214187424367975639695917073878898287092702298884536677209011469920990005638170172074028151135263455575024129414904045269598004898640531572546369715436402158188662517790200816960266437605237263586190684451295996405511626989495080430976348845488751563174237248569989508640546713342863146912538121021663223946042919146323082004207087307650923621821865766145398625657436192149378290221599900136242953149606890168963784883356340507882246061067664560856841887002223073056882181735322561516513177268556745861699514569323394223966970330196381466793490326011613222678278292804634417155464156777855411908667375082479620002123074071320078047834563762223755449431432576827929143016218882778086987043776306233585049515493925607625214756246847553432470146087463791224301527036565185403341607873734285066161006343510698314262718547482341062299395371330050711033369065095843181042612559833630724695839605529668761597246878531424670162787716500506602207867429402422725210673134329893779601947988721232112695169835360073340712612298069820409038261264223525798377431510503983058545396954577689237962984795345682415496821466497467740368854560359052604833625248601412023223580457153789688193922533417012685716091230569980719409192722441087214547859996609262414984348237227364707988955962422672729011835934994884358554995383186670234730524756778452247173555646464828387068524372)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10714344916159557297325505020501202652872494838543633623496852341159502142541418805867481193885893,10714344916159557297325505020501202652872494838543633623496852343350002379735799211653784332775849,102052238062825338714268167713283300848436385192031986321371564,1480973334645177345138397129039038009029075,87771913553179093379690537127945852132331477766398291090427326792770081557007424519798658140546904574,38619926541107960964552351111623167]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 631629357471962793562878311225351938615680824803893797347145957678985392114651484332670771601966369052963764632359169911868106027088650640268832381544122310957390577195545971460396303073449162097806459402080719487692570868400318189323499125223489740583307370543603971089568708596219522302108472997251820441492968723447818562809259325445700486776497437357788666359816017817660686246335586447050717950436042038242703673306262909859592521662332395909082957734739878861162058681357833822649038828284960157365411342755394010159870826165389973427268559433223894540398224504766345524088005997830134179165033234455264743010772399515764854367239170476046554624511506922390542549319790130188195648422683688847406821338188708736545584113924940389653227490346326185953749267716298770092704485059368222999680199590376141589011649514690501709097350260874177748676669038899214760614532970067631891681114366586823987757728720122113257997546783125888419549374619505042694044703729920203829960365018106358381116940257357267236554417596996788351728528011796118580903645688759650943557195487181824176615863666222899083381844800573283175906412246336204009398075845140892168753817980374023292875396379324179887433056334476144219885298320134224000068545690860786167383382164837109304787261631383910673311875397738292741605411903783930043817826795588893620636434175176166365880094953480171474624657848587818674247051532323136943443772557888404980361876854647725619750473762389076650764317096876563957027487677334421769524545744352570570428429049415666041225046343258911874653033949455758490905048858579358095048957434406039266965541703451362092474457636175111760264279790261443738213180323956362073440859959798545100605419463849323197001469029618998709610255667522393554892324459594168304369402815208543648001225846596870609236346599587037359909651062660528733992850680686681556217616846645449904627985159286645066861012038485539236352402989423182545591046530582186294800778985279661899643902693085559021294395663875184665506554325346099338398677588248810380253294497059358414744965873716023634240842962269698285931732683934894078433361812776869984942705266957996159683773234461235278606480228435501915689595806118729457822012354270645102277654832815457866528777210737659348505735174488046543904049608573724316778914636795363866565652442678334597551808613770369995724634582233236515179512667712097711515782837015492664595407854799683752244890530273882859322133188091202751780281270330220225496655195355914326621167389056260553094213960618547261759208845817012532028977323115062074294917986329358618152544995313147215115094842335485330281266332687412668157152729846164961968376019219125332467316208609190289142363369556367661271248268017732352268735175669558772062649217531700921528999155449822970152653906788897452)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1307903432148383459146179812072900714461974467595658401305768108041788681538633387410167280256,1791347407939630929244617348974972888003210,186104251986525289781196382973313921720,625545331550389955686870539937188270609103245630402452395246717244800833153938465262887006294163766683211449013220029,6037057321083417122004046369807060626487663013650267071355417538311551402535845899225690283293480117097050960,37683509128405211010005251564907016356680126566507284789831434917132120841451607363096754058614120968450900274882615422595933,788480108410869123267558718788057840514384075658604400663590513598688182222260710660480076787545589003145,3318907361040722921847529105666652484439462896180445774838571258494235089579939386496347988753524459562574910082439558070,3318907361040869737116200114450580024858562057159146768145354627298317113576770393619221399533520090457662341755395224528,38032207403257155163804821800243696161518080640380761658798162662695556370370151666252950984854043892403977434066,27188509275473977440422542501574913977950242739490913437599140256789869577540456538378694459725809879225064939224910279062522,1511637000381978151806291659840483816153599946513626111]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2181568333570036752916131061039176337076845711986756901241885833945937311970387182828052315586587084031660818692925359297409187798734454566533225183543103955150437125185684039104464551049270299321070641552577978044761995520177603478112337503835047509159740189514823275621051289304383126540762207002139395240154373045489978681728682730758727277652863342140590133878659606727746743858870704552297423203754291234610825674143965989209648855772669513509904732279329342399065164657584213042948729899676121551689210543792003032262496703403027324267136417674301282130153431290891477238644559977719386633103644446897014653532826664865797189605163308742929095369007439545930415766219152506527916532715440572677530324261244063898498372298945448154837497629630977132173670997344189186354801840988392377898127634071321913555288425941581709537928429570675337469727038070762426194185365616546546400981388122560219416980942769275630161925948943418719673900929484964380533021486706561876904668542185613962097239258023411466822391320191493935188947385182794930328833085908439710974009455565427852616311712454135498928014861032283986518481687723592997839620075346547290438819606540130320766840849717174907638333152997465058251018048640825719268218283403687711832838265796294016063496654346203863749150982976707074229447479149427993033487589267239072952874742414905626030305012029717928780885674594481949655079998068473324533148795327224748364160287011570051944402816591819035183717797342638248090564579797702177517250100556833704627410563789019544989393127760292910319012017216594231536706618786793798305365690014590092681692290629922425110826497066044661014728189793505244356918038385956353956963163906295884372473730600933529535539953851190564223273211476303088503359265199157139279990524981518403832234619964291641945575559916556964630641022844364858200985691706291844595837364929949670644268248466525601729767799029287620248783162691104508673745223887238740299370594934279714173475288359827387885616901192895600948803956817119766740531368814295799625061166731910496662377384550208036685542550644462863552375383359831217645135985679179638136328230328548646999273712022030455150541330296766016059871880976571137262415247972872434214196307372793217381045529295466837678313797303058751075401554395066988884022492307308996498329424808861835570167240789929907607583633691636908704016516194753456763587555090091956492422275312077200248291839074716750892597579538174791222318953186547423094264014341451160456271762739631009144185741378233697793242699164028542289613697850597835231411003564172484968823317481230639425543248120742947451033791853555087198666165251038916274894043564516750855292867158854214059795908101784808263499651647386521437853829491587788878804721297)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1113221769898130237892331072340469079145357700994574843665860936050350138529502631703401360861642730091583,40891804028902878600436230202864706,9101171472046152681887956701204631575579475329357904858145813664603470355084835266824426167730896903281423468,620619780107341602273885283555994721107009235904292608134181254733533680803424506190095950132169561796254405023085695,1677031139574338358888814361102244433769626,4660951431708335000429169179265140320960258508044648736500527301352620696508258826775712844820046621106615483,38182550829014213366999732864019632134172617373025807742465514442282180735169037186466840167053371327548605183266,40242836255903469112285819234071951,1340496007769735236526474943087450765038797961894313381315946355231458782334846774709101639165,1480962036369759653480730837909009407915518,3169280043743052467044669732351]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 15833167257936101804341487077606441895344347056733875773603531225496918049498433392420828884286241634352894990644762629880943972382796607164214119074509160094784200028726275292178304781892909648832757038952806050208650582122938047661235460545693288745352237394970109149456287699440317795013536875317195516707435059420411048290096327841195355985427844505588326858194097974510683402520959754414094760281035782712324993227179903410110964285786726618945302902105538938539895386715265282969601369642657107915869153132392554283332371873184397349314459668935070002309335802310019124464037743242074829746425491223911699772352513415509968867506090340388325948991400802212244105839195512620439463714001756755508218683477159460534522849409593362480161201852082177992678699164956788729076072647336703035806547630071011844992619744847624815139470931301139215184480231706293363798127132283004776470826659974940551065432921648668213684925015068766565333040722814109180953787390423614961659366792997764523267025158991694519641071209400364124696894019717418463275415974441137207191109080098433836178120517290832593383316196873475139935345050470720205226520799463538299374659877457693003030876302755674818711317537183674454673139280143432834025134103727088385957711230420976525160275537198461739627753407200772819414704373424256054682065955854441849705684856008449580569923974489308407252282870439545997759988489006691502393895514484633831077771729978046240271522962300500857477317507750029037797865404208421361096563834545515968341501600406239991345065169031132574810617135273912654000724142973571719414939743749570919680017012700982356256722736768022134539394330628178509813943176691725779252290578389427973254490504007417714061478917061954527282515476897896613194959883644881639409180530640460775887086487165816645114139549606561517978680065331955450260357221790172705810360082020755013142549079885142018287772284503896166643062488554513600715984400657548359680480138942415384700153848204447695733078326391891715033958128729575006484342358582364988493742295018877067130648043081875728495133509066055489513846915817425961664136344938937183272908899458708402436548993822763531865483010868151325108585911289747268164112544987980646697066987106183289003126286854737920340051186138358446899035512378861611922485444541170806763957737898565727617511779876521897133103936578535739895258482927995600682777595325808613568413038454015324505958843523935646292053829103703916710193709742566143924199053241974638937189756988947242888339728780961722776519431140134514680339074562485392887416357089665971262056117039663403598926104505243052936030705851715831807202132341689461774611499534311890704486006299964546980395725632077537541002239902602403245218572433819982582112768591301156816209830904947778340917488498121857655970208783321806720132434239678502506420949518511529053)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [568963797548903444364559070509526147164248868488529528266480722192391485241422739940343852043961370785280,4660951429520617016234467905614038197569526730659038280936400764422360836525816091260214995798987511729075718,69453588567981377486026684283773839458247636588715791468885398748321449142758389276839323323838084615,568963797682459672612019583892449234938624856356682537075092722819735348687102204064962498386785093137928,1677031142901079402187197279999256670385673,790699347577332867704263033130322637743198357530286540283832099155972503816160813316027245376379459581453,69453588567981377485908089661807391011260848204166202180966885030591727537728650628797894341014173306,60127351070439651250986955153300948392875825464058251891807298338121981487485683949585586945551932307703913887518,2562385146628598930376450988341396180068188605816068852067311133710096892853849679133129502971837350356993150916413732639,80118145535010519686782196585583478716036852635091265463462668633905605340091297597617102631578410728745353721632,568963797548903444364559070509526147164248868488652133903369100117469063778862818714051036703663801349921,4660951429520617016234467905614038197680008597040749150867078279466352062536371625584698510436165835473139490,4660951429520617016234467905614038197680008597040749150867078279466341170842174163984035936641113898329683747,568963797548903444364559070509526147177735424443450824080453891536419929184286157894856032369257415292708,568963797682459673606848263467247526729718679253955114541961855720978622425514740052698052261411381425958,568963797682459673606848263438299504420389630398062368289789878757661126259104599042833656259433099015975,568963797682467827718632438300084284067730245672556655368838352070836280106469739285946673756658339002152,38182514110632894596992761082790200914489562977558841597430995063974990845750986250585878370846569805952711767849,38182514110632894596992761082790200914489562977558841597430995062147979972836101094158684080176249554990174156586,568963797548903444367473503687100000832809902012974068253369363290477944338622849562963356661542849460012,625545331550389954319838836947805818165319979791431243170482544314172067233122026147704996092088776617771047887943469,568963797548903444365773453496285194720721312643817109953581670934437500481871320649720544526382422669102,8478221260739914243926879621107930395367016182089205435271009463596160340227525413726368221476655,568963797815975165607716095470862361095883787442781363265803366237264625153836050505905854644722736412464,568963797682467827718632438329032306377059294528449401621010329034153776272879880295811069758636621412145,69453588576136484099058953995645669239004217975697352123222953167729823618559656459625098135138842418,69453588567985356254302550930718954191877824406450875811654424078880619037280772303589676110152054579,8478221261735410656623405923937764341454255515081753969086145624096625842051752619770842248754996,8478221260740399933386540315426202446053084425085846216209127913055463173438607581192299521095477,38182514110632894596992761082790200914489562977550613672689174662965817566021129161422448951876962318162847708982,5084119701715686570273469592603709509361582540359246865977791875859241682678480662662832570218968530291672385763510695735,9321347339181299708061551873923422065904703495527541263212211060501370078438436516509960736613389290403116856,5084119701715686570273469592603709509361367627527745315619487397871120596780382153260277875731160577340966573809434998585,69453588567981377485908089661807391011260848204166202180966885030592376574835967482251460653055326010,77713237930250114461423368454471197600004153705009148929087989861299097281066591481627220883666624845749057337147,79967838809712994360197269827388961146284808951961136004966989193970017945176615587352371922116002800659714914108,1408686131779367974343352916382396973934070739870158257490181807667054569593370288891876961117884801700486840471357332488478169085757,9853439018090896117324451125288275023809207442335424237104948133836279798757797061122999605827323438267742014,9706655106667531540581358587988941459598227283028654245185742448115516734688134033406518418428275394328246079,9633263150955849252209812319339274677492737203375269249226139605255135202653302519548277824728751372358498112,9780047062379213828952904856638608241703717362682039241145345290975898266722965547264759012127799416297994049,9486479239532484675466719782039941113281757044068499257306933919534372138583639491831796637329703328419002178,9559871195244166963838266050689607895387247123721884253266536762394753670618471005690037231029227350388750147,4660951429520617016234467905614038197680008597040749150867078279466335726324303428968620522647394990038300484,5084119701715686570273469592603709509179368403388550506741007019578050112867523710153471278148428813454132031741958928197,74556796699004270321144473087275186994937403878282194991037100531688454564320691416798293258075732162019518953287,38483182627596004222757494514291789842130659231127527886307486607926744990430040696344175878047463628650234099528,1191613656427159821394045201352074163351726665377037727749538335993860837770071290535201761989953019033417,38182514110632894596992761082790200914489562977555550789232674977045788553946921200209003805610791308178034374474,620619780107341602273885283555994781963628706059182304107866943724581176553664117956741512172532748454267309088945995,625545331550389955686870539937188270898127539360064430786776212084187177379267929451639218373352820795841350778074956,52914059406016782136732501589327177405160279302666729490488026312039366565427741962309411251587298059608052053837,8478221260739914243897931598798601346511123435837033458307691967429750199217661017724389939066702,8478221260739914243885264851294847535554302759297632102168809207754754790153125140572276810430287,625545331550389954319838836947805818157909286080243006663374001273616041130512747129103999993563491241264607590987600,38182514128554680323515753916722154717952599798300462003177027544430810510844816962651176785129386229387805964113,79967838809712994360197269827388961146284808951961137009303260869162768930306071563588493958663647800016622434130,38182514110632894596992761082790200914489562977558841597430995061782604563502046136611977956124274993015910676307,9761699073451293256860018289476191546177344846060305223497929699672194394613898334604673683806655736021366612,69453588567981377485908089661807391012907156304132180673883531681691155611064389434866583505396152149,9761699073451293256860018289476191546177344842768693065724218048461784227530586822719561812847787763682096982,5084119701715686570274836924700247670411017019708802852016164626230809555287618769169533335446932084547575280492418807639,74556796699002082770026141295843383046972683663859362173157942573902888781438387294093319352405730639185317050200,5084119701715686570274836924679875818131587288169068775958170538170638431022967329374185530803997940341923669565530814297,9706655106667531540581358587988941459598227283028654245185742448115516734688134033406518418554384981329819482,568963797548903444364559070509526147164248868488529528266480722165166901964624347074857846043040488208219,8478221260739914243885264851294847535554351808142078843281210572340096525720061503615293460690780,568963797548903444364559070509526147164248868488529528269404349980486951932308966246698168223880863397725,38483182627596004222757494513866831021956280996863895594189841847098718494387385176070341913417078316261594740574,568963797548903444365773446085591483532484805535274069397555568325158481880875222124435168019942125713247,9101171472046419716934094388933787555644764529221527362897895558039501082517646779060347782476076491028412256,8478221260740399933386540315426202446053084425085846216209127913055463173438607581192299521095521,45615444409196395885651811204828716454299039940731069832588246443074096839756580731897780324478257473691137882779493827983202,373681720600136875095259637389956845193617735194446692892386519874466404988921344612469319392045061133749268501691098916871845731,568963797548903444364559070509526147177735424443450824080453891536418599063824725455982215400919901779812,8478221260739914243885264851294847535554302759297632102168809207754754790153125140572276810430309,625545331550389954319838836947805817816992948704913566173024532320091069562004597308583874029304332716235483462612838,69453588567981377485908089661807391011260848204166202180966885028597966673689691426123879539598800743,568963797548903444364559070509526147164252160100760861771036074054541010813433158147382313981486030763880,8478221260739914243885264851294847535554302759297632102168809207592495513323911777180698800142185,69453588567981377485908089661807391012907156304132180673883531681691317870341218648229975083406440298,5416985386986336150942962765345733094337813415489337978963394460709906516405985384692236773601077734630960983388660545387,1408686131779297358552104624543838166776870445048969080944033415959431400414902978244154737462938875551489986633590846467952053696364,44293312294093284673655761560208149128836816914318123227851928954665361545747525684871788919632046575075466202078553332365165,312791155594304672538564698790217325891498499912135070419487291112273025454662390253091220862488025310803634549798766,9761699073451293256860018289476191546177344846060305223497929699672194394613898334604673683806655736021366639,2562385146628543877435922012489460333703155711279879186080328742776132239279354879803194640574791298349111910557986961264,69453588567981377485908089661807391011260848204181168689376067290062629800234825311180474873031014257,4660951429520617016234467905614038197680008597040749273472715167487388979731334849441468263856412902369113970,9835091029162975545231564558125858328282834922422078061683820891322089524352176084297743754500983527049377651,2562385146628543877435922012489460333703155711280210510359708249390768945839580598043542807966217030832901802272185497460,1193853401169337625604602643632642607629848310874272368303875157589831331387080755281342652847632569972597,4660951429520617016234467905614038197569526730658033895588948938088337262411936631403019293128106393695532918,5376637732641228204229589028283186033801411762476381361575415408067787495459725495958376210693661536578546784303522625399,69453588567981377485908089661807391011260848204166202180966885034579898302913885887599490255886071672,312791155594304672538564698790217325891498499912094627204660972631108230337798411719690396014732078436026860154500986,38182514110632894596992761082790200914489562977558841597430995062148069197596960541584989258514670734659515692923,4660951429520617016234467905614038197569526730658435679169803643024431110344126909001197733131022242209183612,44045416305796941449048793319695859988901165158206516666192485524554296207442887539155029739096930771700771180364908235700093,568963797548903444364559070509526147164248868488529528266480722192391485241422739940343852043961370785662,69453588567981377485908089661807391011260848204181168689376067290062629800234825311180474870615095167,38182514110632894596992761082790200914489562977555550588316319719142376298488800616120354866794431956202232592256,568963797548903444364559070509526147164248868488652133903368743283765821963958815107093343743653703694209,5084119701715686570273469592603709509300651813951980093916747104739845074921704330260879914695942914251249308456475277186,1552866987463977036373500823079177635419372641903456386773703660767173163692659843923895561836295194137992024684745689572827174385539,568963797548903444364559070509526147177735424443450824080453891536417934693255373204193223092354953623428,4660951429520617016234467905614038197569526730659038280936399668296132838348627438496590458586722770584975237,568963797548903444364559070509526147164248868488652133903369100117469063778862818714051036703661385430918,69453588567981377485908089661807391011260848204181168689376067290062629800234825311180474870615095175,2562385146628543877435922012489460333703155711279879186080328742776156185983994767970653968399849430616460686528660748168,5124585562079383682502694273540321128815664141109065021083156300205779590363005167703911075533686306539778965506969679753,8478221260739914243885264851294847535554302759297632102168809207592495513323911777180698800142218,620619780107341602273718397342121511455413572586752941784821881399719195551111526875468289693304223043383121946982283,312791155594304672538564698790217325891498499912094627204660972628113613170686068495649447264502433324057164519683980,4398207114772360496430277239626479778217365115077715609996784485483158922606174164636424095832372390606785607431870330765,80118145535010519686782196585583478716036852635091266467848046017650891927716511715463436202160439037474577168270,4660951429520617016234467905614038197680008597040749150867078279466319387453535812242504936775364428653770639,41981855704302085964378703189936737077881330677882459482361704194988957463114407936647679168987447680101476582413179908372368,38182514128554680323515753917086382891403104191064231909640684591638498747138760949585106835047183605102454880145,91052789640353611266249290468622284180361231863689265298324870287728632444914522626403503724044597138,24487481507683044740558368620397815789009680276,5215247115260796417376094080032997791655812564737100435833516183195858820774943650978398117616673411757903650229078570901,4398207114772507311698947580832973174680638785611500974655048043385996827955426386836654952724752385788176867693873444758,20991059121181031443955073126313659053696251586804770292221773357166393175351818245864642694930108144950788962093719282104215,285799435537612702230394084892914169752,69453588567981377485908089661807391011260848204181168689376067295381164415767743263844126492431857561,60277657795739364429112290933053972310830019156104837736679951500117933160138337610535850172028760657714753943451,4660951429520617016244416495373517714298318479031961557039916700092704817902036171666627780933357682729007005,3061200655156321280780366949498526476827462270553290267048538696427970285605767887319440481397472630932564257087308092342975066126238,38483182627598191940741679266975807467339121608471028782430492917321288267423383920786932525069335069507069261727,60277657795737176577571888378943846547268927239938650631439034246528293258802460413353056338416118040101484869539,40242836246231324289216501672097700,898207095201867469811020410835004774119184120461855341510468925322344936196371691588150220150999479334830,898207095201867469811020262597607962917791105440239507872406004720731925819375848283437982799554030974914,898207095201867469811020262597607962917791105440239507874598346488619370153811023721758929406554254981065,1529960702877365596240735352364027015706578,312791155594304672538564698790217325891498499912094627207674251285088005041265775889201508472238358174828103962048467,7358112523893698312691877991199604433768589842277577250997520286067586341466420367317088273902880470694213622,20991059121181031443955073126313659054193817679077163644814774548965899482874780396284018652077713330892490845793467557328895]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2880731427496517327035754846824900114630938540323992151022521424457119875084624500145793612129544404352963146286692807910852761739221718655169521425854028324679062873125050046008643104149492552052500827785105455824892236718386757464711651518133787689765612281542216504512645343047914853515836037430683212729472612583620962985412613745912149077078219174665790647321770782596700616548852125670765855379977521373475050979425861975140289408292053811704744877790013496810541641687201140874631280791618768373074292514288043133912873537803793056796434068977471213870538397709473819364779909724410098982017886389563009513737322727160444076179979488706842908813258214735264803260295267046700888630868540743155009300400228520711023780018752498653094476593166673870419280010123052184026018400601613207410132432300205483425041787832898405177687772117765505637687817964663776670212136585707919468155399746097308085992448440522719092064782898813994353945661446454236205409090887512533581292227646928446765586464790118855633504945207568352405034417493994297725557824224195787393459321629989719298200899679140306913705285982520275028836078200816161083910712495511895566132770712164566618877811034876160998900253734392612458547401438310754548556856174815645614455003686269093331660482961126373464342518614836378010656469349950629939767248963107641962587356230575506815784876789620514246058703385115052171082532675093282149380616235805670222700860255349426056704447396166200966464851291583413362658255444776700833893211462608769711111457635213270951621431061754957891853872876234941181390197465469594862221124782493409838301765423611478295772032317218402837116521673883450327236019482165012716245943445817795587814980777067414740665248240357393830892547659311571517073935699090054540123241464917271158375296941010659230788267161596380914659117680161648540263673243790388254823141848303636414464598947696230169818924898962756226147264830959451553546806602278724166067085285677087957361881882034214023104910683744001458266669338089707270647663090707810044792912551202530075134366550927680156427977332173965008028079126703513595876125413079814284130297975040613767580781174013334069309977477877484614058474129585587971767114566895923862673772864718128749185236795853569200808235379464201880550423404218489694501362771338284577804173285768227622104449755673322250774125731514445434110343875386169000927400558631938728519805438183671812773938824068026386479969059781439897086543242449964879739052187654422671287685635040949701189089658657123859120956437013467660619203934337395868632622282588220087659560791809257297579221288997619646609949493406109135165916717905226808897342648109556940976492057968388385970695497896171882083717483438325312730278979059934691086101606940682975135823848826060709400228176599569973470066532211946376587191569327577333496000069059743808413983260672440609021008986416200788303706955988011906630228172438596998096999398496647446165304352785512611786120869838785806598800369052235980878813472478695006053325238088187039396771134005048277765135811026539434461042380656812320191311603136835137239803725737324918816074206537437557563489336441540880470442674451260133020540721937907906000415742620673412092400326285474658699553199053612045263939015542109685850706270766563702493802177319125485997237917558933999958942149784272315637178360256490076224272433091231251507891938974011129061214833152)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [69453588567981377485908089661807391011260848204181168689376067295379541783374488802795703110931167391,4660951429520617016234467905614038197569526730659038280936400764377759346128754844977143559253690789253986464,568963797815958862357076315828263867876896528748349776580586421326594781940405839301870665326463843154081,1633829188361901232949131122218401220230209410582208201407550579938489689500767260399510861986,38182514110632894596992761082790200914489562977558841597430995062148069197596960541584989258514670734659515693220,23594869066534795696382866990138938442050025644,9688347433965522995770756571964419516575730613083317303640977938765501376633739609699402948497561268240103626,621853948683808031191271287014548902180090466868223954641797134928707991592403689388034415086945850224869574877231326,74648409204481021833455541859741810693220078432553639456317286369717305132100184754554319076323342678,336186547877101033674352553615432995475501920281585299702977781249152106450212632732790208773381596822577934502050136,38182514110632894596992761082790200914489562977550613672664654735042892585247988925280064953285366345652798339418,42593822826992114746585663704054218,9112354639218874735529238740874038566920466446776144046036571135860744817108185165220782664694220,74707452042811207444848821699385424734753704414990949678309417653644631414208123579013248239557057409327091005939,187581812641536896542985534308554637081813315565885055453243609963453060193892067175673826644582551025376961620624424378454122187998734957055]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 832260001129008646483876117696456654127467980945406100081972020850962779655217436684642533220524904056667829609616752505876300129577747681236083485363215462085931606776732242519899111361217737592612990161450500558665562969510525505833122566058815219886627851812158120981233869571003686157371431210731617169729980593652181642572306148317701905230326133182749413735690910228558383077202825292657033772429433582732411074630540880695833497192849304868880112581328475632829719312362155651273324463630607017576941533634385776082502266451060635531272676329858085755684078671133375071432750846366612136794049523412705155240179776118868798112384368573754538464077454225202137319885302269186463475837574982759117973065790712651405006047590291772171396851679179547373312180872009312785524101277467659975055919583858732378051486280129176322586805181904846232509150079360212490645926723843891415805973174240692151127984243325165854162946695549394037578333468017838347876243127583456214430933565769658311329219115329953215183749091778263636325850049636651158209953915692236512506939417612107578873590721730220655736748739147324716493227433774173272161431092975978381789944820419950722610302567282276368165597779873588350748147386060175700198778633716209319946143888896513809426735734585842015552149127215308444471066502707390651853042167612761556649114615143429016281923789411535246334362929173130072038395175817459124397776340768006445747155093332497155498983757495569240238042581780881067588156256919829623342565580841878918478054511171841812763470298813643683351849411869221603077363991691439046001565214589995745496455727152640276345782641541967028990049627520508282885147984874930649376608697998773872452006645206816409330857605361462513541776159646772050095226796152538428688393269060969866351910767791584205836573466265680705404720116035471748863758436275012175744862093795769727028803425126661515950968624689357731242292725393908452082602041473612102835791412918760308550929601986692270346770058877295124712939663903580509350782934917378719569840553964702834391686561032770980566604626665412582437549093570478311275135316343722933144748484452868802080488375053569850074987927243876493176992170885627886463521575315925344120139704844385461857713649096153918265418954494881481903202438402651280667731669568360775987129188865117007132180716682777994353479675056955448659951676716262127289137460326486606498245797987103692919399690982016941613355645851623518739765990905109473063897627625933119914308314347419815412257643640947877421291516825465955510542252302442148823181917132676044120197975602405409708391496691323004494629217895934068556985307616725483518954053297587993180023809809075289939938387537045752767532340348829349841152367905717333130271589122713817285214235029589793909855896442125479110408828637774583273171389213351316145079323904710323209880)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [44542588233916488025066372894997027,82973973315665688609879999692552963640733208444025930564085475243446129666469120462665050319523863323379532675687,4660951429520817277266665926771581322902665527772111863628446148430004170563376396206123309596938035643136625,233962301555014425119827921705714596466,69453588567981377485908089661807391011260848204166202180966885028597723245149485278664284574406785651,4660951429520617016234467905614049958145355586612793919092112602382660281708797773694866928454200326506003111,4660951429520617016251875311698939870484760074928070328179897542034749925098106430283520730114567635434846889,38182514110632894597135364046196633885837783488946649629214291972334993903626989632643286937198298779971630512810,38182514110632894597135364046196670942021320828010798677755353893380229078155350156317352911151901241791391840939,312791155594304672539732902266443128357038660554375262172135088902269616809667992808627219742820938307418274970843820,38182514110632894596992761082790200914489562977550613672493006243671788160788621610903415883010272866626326084270,69453588567981377485908089661807566257497006455254464135946504845663498726547279444938016343892015791,35534320707622490939377495114517711298839991191141308759204074098402302916320053939958339508219924907387635171814178218425008,38182514110632894597135379463338512790189581131901021324057469548689753180252731268071080337411777931318214638257,35534320707622490939377495115619148877936604161828721435434656591072832801045516501249298854673219343287361811846443275762354,291097155236843445775563926600040602188689333467010994812043149230900882377609606087468557998602857622567926617286749779629554356,38182514110632894597188342896107154242910839748575411018456742306510951728479557028741451224277871374213159434933,69453588567981377485908089661807566257497006455254464135946504845663498726547279444938016343892015798,312791155594304672539732890037761764712542091818069181034590351627305457209636531457412699440480734143016923654372023,1034939118742665312974275494542830679677382207740164758800663126165707888084329954623222823608,45367528243377438646952633233112394211831157839848431534698835859715289639326874972793114463759489733337859630183703759665849,38182514110632894597131302407446425359297191375625643841014961877706589333666558976966423064609799645874574441148,38182514110632894596992761082790200914489562977550613672493012240578515365071265328501156299782591020141474069181,4660951429520617016251875493920492058352212005263201700649466897430444551707796914892586901853510086378502846,1182654677458448604551815432229800386239240083789907254337078404985878755001901613662084798667899655011007,94535326036262944451086402540604910361842913371018557485039251670189219397351079906645637067848691430444287929282699564299957597969517230790,189558958430661259322937112192282426198653886951105520486936308711362288620666697750762848611674020655907841510357545241792330445,4660951429520617016234468512720318096824832290728179526355637840796478968909631332953820809998781486842624734,8478221260739914243915119487044765469269309750930008153505774375415154987382995141494400249608927,186104252075671479424431233136794843872,204451227295567979760125862496310848702423984370715283495501275095322652584245764256663415333362863436529025028313826050720250599,2024938603241203272681708235496260770692948632304444046244750667383178558878626925398198434536,1113222590450936674024534736369849630109865156290849181920907903639081445312827783416121729256087919639283,612000591251862388160305866919459037323579963668630874614225586386242950757473611418719278543642175497172628979956474,5013508843535256683809225394720262488973796885359771805083603936103310754273390233313610546874818920484823588646672251646,22578980740419753095437291803127033282617005392735746982665807630905521097643057581390779566651157830251968916878669486964123253323447090,1113222590450936674024534869769575424818862088196381696860867879014868955829667142344714459505073762450240,612000591251880309946032357313250627808688458299549371642127500143599861505639865318890407898373996115116644343331691,9119519460974073233608988924592225462184270077627078353514377668979680443125835076424429466005918791650884461,1113222590450936674024534780834011897239269388597548952487228424135927633695531398890035284785219659479919,135891329333263871686970770979120157677526320657695786264041177675805219705595465977843932791031577473,2756206988803031652383304692290793849861252568128003018240570360589225567260694262143234258790781959886398639795385556239094279945100,5013508843535256683809225661804208433754767062373424192244539988767250267108343009909166466909021814486908520758515973038,612000591251880309946032357303303677316926127318741585338135317777808219172668623571569536722487991014685650939132898,1548864910712420225301540366928505385141655684110980997183941761025885068883429968964943487309530826096643196781724746719744816875995939008003071]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 80652329712002155968730982435169446781362056567500125330043128569005273244589267738263600139844487104464962801136609966500234311850005173126599978322176876926887115509989645054940232782125006334352640138130548887590194033830290754482818258405730962077122538118601210187881125146312664499726014260688848705633327711566078935860786674260122604858404081193645927515428526739990988673882943750762518208602931712018466055411924885324172155227056141850225206356606148501467533333944752512919150161765507405920612893445333804858098181728019781897725876809774103254731105690465796395174680332841706363240711347715696851497065861580155993205165292015409989914000277324372593253236000473409959327873776560966254909541632347424869925469957147532957888586697892459215571803982844601765645204154113322496179285033379615371029292836651198633134192225903282754801965580329722853996954745808203528312186103246690627900246820587768705552624433904447095898276514484833990464822354748417053011730532936453890089384010250808129212756599498541741231134787490913504300390817904781383070994386519273358253726452841575438966569910162206066016542157993230305200788156650374140054230858159930833383062840711912957829249445206930006993374362764864423604286438257888119632727271936248770646363699920663512037029273006145455184860748810907515804647425015038021904659483948016647720173281071637948954966158894663172439009661583137433319168605688916472783987832955898007284886617940938281894040330182733078950601159652139633524078063694129559284749114707948414016810947077196388679057734049103869106587036681819553095292759603308722115508236922500273590738871479057930648149672619219693014668279821753839466038475500342137679066215575965819110826344362864699370623008205028657717271348130986198471625426661341843650846011161152954542472362392758114142137149637958350464308580059573350476658074867337119889410464394105211672674911322813597799146912390712700945990088388423648050461976431625879004363825005234125962327652768130541143130117162088176220966254491535990542180813359842848404120452485471844773692621593653233665107958650823587593491176944611948145311359787881367323702064895677422463580853873083085984942811242796381732272406818716915655452421766075896743519511386998646021105136730552367357371947588695653870355863447028582867896045398720015228376990408896803979049460969262109485429463862757309155684401169194183228651158884525579258358825228104255988409667167826304177103885012642854560937070648619144954385091760605055022476317906049788733160324770526079553343198709666458277699474818083438124961193465050486440483878904467868073150476852821859989308918435216391265547763113451163535208647079494910023720587075726430793869355490934509527083649624856083106324765089529621731651658681944592831247504952133950309665369574740332603704358469437663112855539421479255182893944506129820098065426937575748384898970259461413306883856864915644107422334227150568045049987384407242968458632612)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [15745153741353426029747729712585247139928587387,135891429498405355715885593363526842924715501537786737364163625993155228623559007541704230141568335030,135891429498405355715885586124533522170101205221529036037940058400057766774489319207318111773121428775,135891429498405355715885586125085702352320850296813745101815763869671356354812314672131424608447479204,135891429498405355715885603314409511756576045750918261548280707133544535827044979682590355821602913703,9119519460974073233608988438791607202754306647447681951521218219678367963860895302462732116056459784231173548,41071652967467719303503187938962103780885323736946536886090987457074168535751180581703428687370115862849260734663075953753549,612000591251862388160305862843893961330077390466024809523716273407808022411099304735313636550593500576856911934242270,5013575334871816786631999612775197236721083947170802107634005227987374968506689579379255255845706106141351407507730447854,5013508843535256683809226896802083379661036297734526092095845579768717873255414047922645128754784436373759014509108903420,496699255408070412775776033161131303249719691817608257360093038120384870923775]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 406370820473063108727902773051169134358274362567399267989530794376323408103458500348088413229795723122094395435156335248868099773224322525191382554504896092808410112805972261663870500871954009669234755540005770709616381713597585272317370340753747764541609289308042695357521814690569352355271561678640682998203470698660983778680250325273437236640979906648068585887407971308454136995540760505188812809016435220421786317110565407251460085438763233571858772763663585013187575681459265190667892922959942199433531512266589488750807950296419769605906973425204264520633117303537073771800797979610773475749876939898322919317057586488459814133271887969080480055359953938002557455459038665477520522792450390482797364331897622451907057714284952335374260052182672130055381789035087590292642567804069236647311182342380984382200773080683010469995948147846781600472331675249584499910415594684965695778355388681633710659259366288806251471333019112871412887387369971833764546230280503714030638126999130851318068562067670246678484421642486542661206387098939454610608801503664334660768563422367524643740384568425733015153489704348956731542094762022434943114150547855328428383812326251176109512515880323106349410021866463127449143483912473508329192104696754744165168011205984437039202918666512935927251501383120069342502455229652967598912768290256745780813215975262730121180113410102690792926409090028286109883599972162762097010293459107822657218089088486683168571942704612615873369979991552079798620047285875319790752661958098627518935654731405979105544764291575875879516812840477519619911905491963826940207197256447697396727449692320614084688217646548083662397773932355308993671971807360451162965693089509395986256752381391652132934022371751836250689775131485891875532451810415682621336951438574663603343319644126214973494809470246960944215527724584472123548112193543711925030510885717610835033215862721795972238238743123806609757941938991758283208427409455379595474081629018519023893134430629922850522935113241954170625055067107272550043452206659050269830165339564499256302525285893860983693681812611266619807430819548925140119971226278730301699179167775783284611929769257304877926405269593628961931116634676097156375243473639751746097960377517740901569348026554244187250997488321411422320247014201433105499671484472225370896435042704768666048597287794508560468395002592365950885780431618500482960097516176099413489172421895015582059885929961530224161350872866114503769865172133759953454944894687395670117841886235936850163437358802292240412957096866845813447916959433738513212443109506670661199822716490276561647581658518420450623286261388205142966123578440627286283801272553790632302128637395038653244095067079224838110560735711699689102797527576804997961592111756494541649133939623640734291218244392755292518671272555364592772907765637108692721060)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4660951429520617016234467905614038197569526730658837413680864371196090651663482264432143144827022931889602260,69453588567981377485908089661807566257497006455254464135946521198490916870474805844024375443904904919,312791155594311392868219114787768088387230054420906842293372941126720446606620307036756216965900586353326552535645912,171944422511995301940486467585232188534309202878553158863933216605256471379183466153430136747945982729264189485022775126250913740756074217180,568963797548903444365712730272921779571188730456157225631044202279668843013288616438290741105535943294686,4660951429520617016253866243867795850757691818660725473735051724617837998353699260336079874738722905759268578,38182514128554680323515743968496704956658398894005408463341205991695115770602301004717255093943679760992858914533,15700944332681375481074267654834738302412668648,148890736992190669739359891546927283947,4697654129345215395893955191326355587866509118582189546234004485983579956205110618712729488364837997268549356,4697654129345215404044088389609939079508913401212289473800279885250514349619434272037827325406234955504271085,4660951429520984187924476686548940440941426309372171553914597350955281773224273405751907177327422373835685614,4697654129345215404044088693174200044923800106423965990469903212422892447320120660999597135437549828850171631,4697654129345482414646789007849973646252170862362626188180167705680500006380824062134872086851667757314981617,529502941446678410419222358847155716979300337039966924301388648230006740361997993993380239850400602362180708503502578,4660951431708335037097310605103837830254333655781406267711936143544713612083593722049973975653673789179412211,4697654129345215404044088693174200046801075112750999340652156806962243370386822301429942278441756417723580148,4697654129345215379595180582224637314230929409171713933020684666364001076182115705187762570581726448781999861,4660951431708335045249930601865138426343928655110812914148570654746578040623916724826026905118114835442286326,573444107586085860275020107930397360981371097922244433840111658254610824821390844533116630319063575412471,2562385146628709016069452782949949506627033356325630099429444091433728135747890914451530432496555998149356101791262031608,4697654129345215379595180582217221192765558173467944910090206358015711175132983507187797935630969637557092089,4660951431708335037097310605155725351213510170345262661780722585187554772275721752811012548400299978187194106,4697654129345215404044088389609932749006308241809885597444290817169904546983849510249826560573816111628402427,4660951431708335020801022794472397923737045736489015304855931370011271082560987486632253349634452973775077116,568963797815958862357076375106574563994652201787863907143043352191110198539060638514163735097766779666173,4660951429520783902469231362668449959016831313656197425697973584445488200256864781658347679632930139573174014,4660951431708335045247941308919470331421471327962686338068404316226491733236172249801638008702442337890057983,568963797548923816219388645950594498705452338165359155061149916160382765727548402592548989918179032678144,4660951431708335020801022794479808617448233972996123847896487396113880361579588482730778635010959414072033025,4697654129345215395891468392900526004378494916446739221432431815691491081271239300022812968688420098249178883,4697654129345215395891468392893086362423898823335552645937214683927263729099123640148608059478081438239276804,4660951429520617016234467905614038197569526730658033895562007615389132695953340358967325795657966817051262726,38182514128554680323515753916661483370349788663589962352065078428708850525020983948659395527271926557838820884231,2562385146628543877435922012489460333703155711281535807429492179994250749337957011760563054127856506085610779875641245449,4697654129345215395893955191326326639512673320426650253511245719650559152331764598362853957075859468923813644,312791155594304672539465973146176270677669096476097532698077435373770359023805760866976861564129754176929983235211068,312791155594304672539465973146176270677669096476097534343581992694976401178774943424327366546865619810509846583820144,788459602835155063493705590849754193289830476276608936194680323216251385674193287275050359852096802635634,38182514128554680323515757398531237094492000645400242103259276830309693018950846982445206057109418759311138602953,4660951431708335000429169604238786405889287672547641814447029106087041177834589710200789268885816510427283435,3111279293986424595881953130356140250201827568878109049994906264632422033191817120639888862855675056044168819657073676253117936680943,1089030530187452586274163712335282629722098,20991059131034088519420527717302433989801291744291452031805068961585963419497199943552400121619733960936627540745201830182911]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 461798913721589902018358279792155698826966354044366194532543739871351204208575469570831011592611449376068071615024194966825095267339268730486034182444934110490304047804804239356657683552809091548770181186859161454018647464561780164977035657837333435554288662156936521829514358322113961761948606986481113970967252335381862589783600643458522091375657852802480962244743639772827396389568696408293217735225752090513024427228590430837937440896345370821368057352527444371465962665374726249891346449277580628015845294334431553132877936688426361194813939159299969664330964766418860869360841531175953299231576237001214657341223819389333639359618585908397005534272077774767565401613709012566591081194410177434346138585524206539104683882366702973193917291185521378634065883003023601022839576900816043720336403700472894436486445764253800620894791011351623894571111360092007648350472362270510719401434268228831936595667401881329927076914129835423442034217361101427521019069699491323136012957115694303545217978968143942647385358963303812379118916836761008482758716189988676377534766078123482496992145379060652730713656496540538742521807260075331435053368232642269183325317754863569970463753688963246778871894933881107803184082781901945285897332401618402187248404993922491569163906702558064879597851561190568276396837296993189271341274885001979739533217464748109184827929300218325190200441778406159413544041988573556436468367456915413055580738997593783575585888931129616882272932855985915385560692045617521323768062851784378145358060930873385304862206025559578796356907046568898740517125852595372449980446190896849415140430899909037880917405177211292195280598893052574690203131175317087809390460610608136016606933229453091598942165498877044716680039923473456475216020051169584429597668202251272767236570854296416701836917341033696829357528852946043786769959365718411478855549920667057132394143698616219324703797896685649792421333560381233054744819199491352027621200579825491011139762797623090664638420786488533318003746714706102320484021346431229471190551281488704723705355457981899110144114869969128615961399026887101327447067166741486702508075697621066216072225228929686118081513578761548979875979662936078875299784025083267048258868376777858667691956651686630800670822478606577331016266250571974571594084905965305473951567428731362471806494805998626788550444127265128634754875163202634742664800255985777934071760180782470449568306804158919467141375033960078127950792525561256153651615689031496291014803757853865555695191676059825974586191459433930164112655888733203425160486077393238419731366652822205169989472737898819724843709614943221939570144140344999908071201918796533923019083114440331136159332885234072701297057612903995079779311432742498254642090632084079863584695045525071541244775472275945058982344319517800134103845956731209162623528041679833022640554274277132474351742495979710931759403201653645220)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [69453588567981377486056319820287906738317467673562266129174346368409972483116771248459114333629169832,568963797815958862357076367703119846127147271108292039499791770896910186979994338507299916440856902615222,23078549275227664983142125578599916426236732604929604998087982317662857343684643987623822649948964216317083165365360243875056582496731334,4660951431708335000429169604312896056878261537217057484797550508235974279035865272136761797438006098860818643,38182514128554680323515757398531162964032301326372297966132988537939215467059372450111838440653904012850139087206,312791155741119943670998372163173835592183376074113098491190207463742248482742330134214465199784951084020956779364743,4660951429520617016247896725807661577347368722425078307308731652910858730439447429354786539491093316594942397,4475635838923537157155094327699097421423284079444984171874897094623679,171958756361079903815812077974244138726246188897151537673872117451767827305359128999701630364457503587661028852870385899692736961,209866597791897696282739970617673246483131959993096919790330996180728788543409360971871000830348689725475750571794506290351423941,780531672905039875607376645416747287452516523854711337715265578849046439006724282359827981025928707667536346961294285839517650983187107528425941,1408686132440494553991180479721815776627505216462518511320031345047629396947472464575593791484766242837335471959832770980603135902199,379286398826358654650138487956521796127089359106363312564983835545602041028263844623408186042277767333913414051414527]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 103826283186031761208732604351954893090439400325256884066940591862670970961844942035043040868952777300300948734397890167858074311079120044685841963001125934779406347166893565626818771176967959831344612749512202936441140108362864011200839988545786518082881578685897374383955581306615065439680561406342724023929605622739297580493666807978245382586640810756323747132987553106453396942371230267111320418040139191376896686698264832934813884440361827212362864094148741588858915098762159623594860291712994327303258611794058292033349986204045135963478918583868987091260476116150489761676040349558913569927158278071898605536130777930136394248557556626366943251124181591327835331917193207700610016336885455230820706837585933611269618599839792653039169674278525051786211785611509709461996687326805813431688188172689607069059831960988119150576865875400060390724391291097015981418660350782845845413930608569401985028299323396207119400487792733979226668315802839873793619125925983612014937408902958810108622541021984090625862669765968932506947885825915111893901721605948807295229038363318563186056437683895737102063490364926661881018199661017058497290576401526124986819605725042429303883346810035701338111337423806707348956035839996346251158931664359601668397402782612512045618833848585785534013455521304279145237886016787669769516764796244366876912391601522345586202520244282083349975847896243917850485750348041426212706487087240621026636545003127683855487436685683920607278984298354528148923319099954476853743490610138538186475222261501776427128458931088129348834866120042317584461292661770198577306265409241130507804536347899687225137375357659033804528010391734468160159045677805440521980396707767680266104832713329858842717624230562662131462535156540479352102923891314940269421314039613396552017782459676941398370475709434316850617728815456393624070046400325429289963442133777653402025369554527663586762248971066719436816601422449569918015334215463773440899157763972083218554571262656157149383046602847719166476357727774698348450721527511833997847195020143919910817771983172423093528096705024748882153100964691379268655801770262278742840278262167812940172626735804433267108595234235498307391207657951538677560411592424223101366032635384134430527302761346596784878784375820042967699940800881660050952077063430437426026463578920639781629743716322363084147881625013121217517746434029857488661917656904864411186630648623205184202565538269283042826622329178699960536444728785386637591652294886747459797428110856655739856097645123222488394827722149647714700675353309745068272408448697605631933783755957168793267984628358849675479451804833593047623310091411544475398867383224945509918792983675054008146703766174420620042875942472494793059886412160996176478122957551599392730972652421497517955615034596132317171662)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [8478221260739914243909691732861766272608829861007725907825151679864307001412675706861554155766415,4660951431708335020801022794472395207872210837576470066921626244945232633892338511100677476666740113001267856,4660951431708335000429169179279960803756870409718689216915340248230988401168921281782975531647992390320505536,4660951431708335037097310605148285709258914077234076086285505453423327420103606092936807639189961318177293008,52912628256158435574910453352375798590916946015502175480273479334196259739520554141721816053184180551104256393937,8478221260739914243891599218918435617073896894600118422223078243137707894989376825444537626379010,3369341928972107855239245609421469772115429525081789794806457035522715291056217990081118088731134623187210400061334864645,3551004878991688288786561620977947658962636899408380790810467950330716600239792403754647160632573150292215739132204401414,35534320707622490939377495115619087765861574880933555071979417025634903619716076119214169396544261507358509504424673760363271,8925191253242001990347982154875661,1547507725215742118025555009304405632958984061685416719,11539956791536582445820747091004611694423003037270298073233119230651984887182812310628577353318341945176618471949469188154499723924980546,69453588596506843862403802191582622369287042765535496658526187688342419172519487166746505895093584809,4660951429520617016251379202741764414185065201729048688206911223939986887248224844282241985557539064528356270,1916619181235539274945202200362324405011375,69453588567984361729268802673827070231081965196347134464243324609094820540268789862392826837545894832,343897017576061876259868907346441412555773879613182948583098632274215560580517702084640110330604875985616142357714329281505641394,69453588567981377485908089661807391011260848204181168689376067295381570063959816297252605437457580979,233962301555014424234168026779614102452,568963797548923816219388534772094329195174761787282587974914532097099042861824772666632052876498547360701,11539956796275610084341449510739615978897765334249674893598602614969787201883224721917827484710503219315038603206585623604129625295406079]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 64021606235021249224952635531257802328981564214735180988495852999332336669410678659657349732154070263865414709682424453742728269668915240147597799834819681134947601867246955174135591025630829371659662551977453283842016362060321476859535301106744994817266324085421050818755738302665526089777253307802547592161470632643325973154760048221836107907614809058823968697224476742092839193591402999031519750926030261797778212097195020593050772618264703930331886066265093537372137870972307724982560054585201739489854204614859185465179569350107654529228755945027316131322634340793255490653846902199450110576942016286290521385021771713226183782973415592434453074421794474009118480415019248073500361639674605987561808817072054566682324446216420288313697334908998683820674294428763063568546690908757059813801544004299284352384037375290199037536524261181345657166058054448041794021826973084495472201133777619237117742410766981052825130450308871316396731972427147404136601674375432840698917292939790984608778305924303482364614058108299968080449899835635631860363738768422970710144603309543418971379645594981411893041744846704035110792105682774976591991152682542040104549604205324741970032544200134020914853656559673121177390927822120583176348490865186752300897619855258666005260748783181150030573317603564584039131545666383888635412607160960259781204418623665581952175958353238452503173208792309715358900909424466255319700264556524101990849677151539217251102278703063320102203380384118305998952666971374133403570382441550161823834591187321579252894254390044092603478446162121703299914975818730965038987640374308858020257135110609179196044163391145641308349815669718387238452211117000637312255180776557201029698505540706080543876557391985453478424983325220100750200614139671072656770823698511884735391019999465185653181555345100554392366289949560923293026017427232851343857156362540512814095963005478948187488584975424656935678348298644262600270820498527311975026197537316876676693482921697338725756770346552495017745071629299097658678219429218157078635455375386986637294423007105778698076666665371760638095167781961200241774400258417604805708571784060698264875976587438274560819809654371227372516437309945383986571621171969307858500197179084749826207800529911809873728009050476261452036509653919569893037701970768647877978922980862424410286043837538087019519202998002546018045130738512794804510904652825295750580557660590167623492809441283270364974440257833869738956157740588647810848890137868508302738116728139359139167786289637367579477151143842973699785332167448665148927291190707905857683157793194931805575736670519333765642334678605134533892034164168359234925791141537609545497538730497622723025202097750511330346640696015321430544521635441665634273950032840598454984690948444422007480883173824266183158523961641629349759467367237255728223611363516758467181485953288911904068405)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [4660951431708335020801022794220415338097883591247648729755010595491244865338201721869378971563441492336952371,1034939118742665312974275494542828068304968598547074231221777412959160910533637333296007464280,69453588567981377486174890919004283456813378478348010711584021474310680686379727047228507795602130265,4660951431708335037097310604911141699261752776624021978032586306573101823030866829549859469863871508671219034,312791155594304672538564698790217325891498499912162030366154711546123096584208768598238986764814785776159609304761695,1350320191869736096962411541197402430162274,69453588567984361850685608437935137163548334372817066129393752049853540618507065471074344662871426405,1921983935365441814893565672358310819513702,4660951431708335037097310605155696402970102313738372389656919912650966375641593476015863201993921837423248745,568963797815958862357076167590867056796824915617784983863550513859015090988601913836401030455312731194730,4660951429520783902469230876852996744766871648561418985219415639826320574263241978768769765214267906598225259,4697654129345215395891468392655942352426737522725498537684295537077038132026384376761659890151991628733203820,4660951429520617016253864604607522833184637387136529934440800127410994072653276480335181712618307859305842029,148890736912883922619241728600452384110,4660951429520617016244415584665937853205983779956322648347297037304486212416672730382767901410610638179386735,69453588567981377485974802188802201071121447816252998006813570940143434145635013372202451432418428338,1089500885405517821086594614707,38182514110632894596992761082790200914489562977555550789232674977047037417460762858309321333666033654551558604215,2562385146628543877441390740060004376158882419503881109780529727008351858209270514894165334700234507713833699275700291019,238299441359800332324527163421499415239923139032168698051267237729131815855691007413027023114931554953086101417839911227717961167,5124464892984303537271004506788994012466176610896724416637853688393964761193100150372513257396534838063860124561262626262,625545030881872990389526917327169768552846281570679580160767665928953705520693955716174918867774003320362604341347809,2771425104887527715878526965324402447336935,1408686131779297358553457715342041573646897375779696049850185976422920444308546266135499541690070273357005673658702311023437609551358,44295965156061916926195701732275692666294769563757266247003937641307900193482572986880378532871389363795735084716069981636095]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2023104880830718435032431800556438828893154924517916538512399311480614583037145791974032347116126264778483733880024216569498625882577928788174950030438774247593835527287978048263268143359366120726292839363338968045941950290270722260035128202241647098719884065093766191690357622284609286560807690189677898263793684783461981663202545329924129418439756161138543234317295667752404215995876809761429721815048283225268809296779293997183657434910235704376490246275186378315525866018495350074574070770740112802077659713508041101385186946753716861845838895976919834831503308128872729954852706108985144439435042493833024441615612946393558355817852903160195207327584816186998214237056937632740146914405925827634216457005992317863053052578856425305001372775356672799417930244124840919288219029841564769284653958967268912235488664317302024797855244938084357949133027482348059616592907610577552329490882725667830092493785186790581456988835147276198241248252371508161891130566108284452399245621133660928857198107665573526613611796428029232376141531579884516125803862913580041530032873414170123065434476388740872815325068545222276620681624058914516207469378308427544526023550115371655907547490499449749626311268240591726221133765319587768410832691657587507172377779114793449193856358404238091750588368232060888076571550382443654810732472568359766804218453710874666028997396597890186798656200630110923781038593207761525266649435596976736136000457141555931015627303835830610418132357170028927768126445677785685642143664160259375821990250826852431690045619526689392487634965209224711578940650591194084104495197036904149321343264300848911704002551236357039289667489128643626789802695945966983322203029027824206613671069519008665845219507466885622473152456438154375300237318503336827449722538550362384011798477423201537559984054101838054438938374254006541329306607193103408515205260204110984924429407620575161625371026897029604658137189926940682559509709758669444648741713820455423373183990603024780043351977877937358536801415616098479867246053599221230540056247530861303200621399497816864383187483438551668894346407456213553999516934488576157429539370746167543991968917001709123133349902103771595026268584065854097268667645821561755076719389586712107973405746944937538360917499387449544527304670006435934647934530163511673001135701830947035727092649483761936118108120978823187527199162805583690982030780376694704698885278962153587968474336522085576088136920733953728210726822895785662595251898653702371665027640769096476032044100662567066306485035874434667843588509560411244065800634716376202976577408641296685867815374609564465982841451913856404098725345382729302648168692788239940566224040390036003522823849339728666311156533334524550923730409349885573985627121206655903469758170225293444429418444890018589706204279719374117286433675794488317908526598051682998742129058311135592465233309816950768840822196907247184377759910835388836)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [126335341643391761837680114079935066931758862127328397365939556275887090571222040426170313]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 458 s27 17920 (Replay.Compact.unpack 458 17920 75467549150273033268703339166243968274796877421474525330842774729585664843135948377356539410019181498932521402714058776814929808459238714615977552951308178778397099175157400228877866206734177073841534376389865132789915604767232793548244759917029715802925277275184512962907693949920130049899529913818003702739035809004545772450779196352480674861208295338468931168372733948135784391495836768600955671055629812634274062788781687756716901990560857629625753715518401022037366337695199168352073064963008024495002173698827344216959158756585337695890776798714962192136676625925163924178502944834492763063214803914101617144593756725668222232236437200027952252752865716619049773593655205843045967647212474365235966954812635885463959524009157566492691657982423197896414678005295730367869583735817155513326462408365721714806201636369222660521450963915928550233100199372788917109331682726607030608600723209073307735673564532400615066980910352655424019726358979063004384745585548092139975373451381417862815824263590343737192001252783484835858863981800787605356250443315712692533823956492250146923453833479687876378924110991006233575161887934036500216066447593037369724999252345546293814389672048392364024317663090021097339801676455151608610726374033893032581269872558637867912275973264829916796670690614189236481106390034675325372544381879050509022820270467476094794053956175463337456515176119016994106503811839461128914395634443746340781890835685007808000720225478657390260497893211183374733412244818443777178133355469570434508856181813119140615854401156177126237475526090862996886378566666389197388800411431345102255863451157968019405231944417363946609407073609388067985032647910442342870448969074987249001767561975955976669944822004636251593272098059333083431221586715175507544311444507051321576767282952494046022101467767814122878609568818248651715190442477799904247957097103811244436110757227747845264965915259928883128923786124347208824802861894562809839089161905984970015006318767352450990446770728118128641651858163505002835055578170272081886442183730909646764572173921738222964922072118803122017067059200379139265292836676882734604350969025271475846872695619160821343599097401531276238904359277685720640943108567545936204683146919058218405559377729666621742762830390782735340690168205501937460093640224832048252270028239209677056850007757269720505501414750037302531685066950818585516199958470979071819015842417098023756793256736757672364354747208728062039367567662421010813936356769108091949612462730844152916027624217871570817441463709832372905917518624368279192350660797687136024947412)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059034764256735894276253370889638538997869626030542122709182734313717768 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))) 18377
  rw [show get s28 18377 = 32570059034764256735894276253370889638538997869626030542122709182734313717768 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059034764256735894276253370889638538997869626030542122709182734313717768)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059034764256735894276253370889638538997869626030542122709182734313717768 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059034764256735894276253370889638538997869626030542122709182734313717768 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=32 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b16,b20,b22,b38,b48,b49,b60,b61,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b16 b20 b22 b38 b48 b49 b60 b61 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127
