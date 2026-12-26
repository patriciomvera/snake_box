import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 8246941245443))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (leaf 13745036271621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 48933166587913))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 24740152582149))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4325653) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 48934106112023) (leaf 4210967))) (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85214097530891))) (.fork (.fork (leaf 85218258296859) (leaf 85214231748619)) (.fork (leaf 85218258280459) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 18143888236565) (leaf 703197093815532109814848192524)) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 18144022437905)) (.fork (leaf 18143888220177) (leaf 53328528744465))) (.fork (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)) (.fork (leaf 713101823203226734181224775704) (leaf 4227361))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342049) (.fork (leaf 4374817) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776053797) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 25841409253391) (leaf 96210421866511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 26941055115281) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 4210995) (leaf 99513654485029)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 4243765))) (.fork (.fork (leaf 100609005346839) (leaf 31339772813353)) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 66524279021593) (leaf 67623924949019)) (.fork (leaf 33539064504365) (leaf 33538661785629))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216672815) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (leaf 51132995575877))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 4260167)))) (.fork (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4391245))) (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (leaf 44535523156041))) (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 44535523123217) (leaf 53331750395977))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535388905489) (.fork (leaf 53331750395921) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4391251) (leaf 48933972254741)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709)) (.fork (leaf 4342101) (leaf 47834326425623))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 66526426882133) (leaf 66526426882121))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 52232909905947)) (.fork (leaf 50033349713947) (leaf 67626072694811))) (.fork (.fork (leaf 51133398294605) (leaf 51132995575837)) (.fork (leaf 861672762837928402911926845468) (leaf 4342109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 124801348558915) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738601) (leaf 66527500509225)) (.fork (leaf 59930564993069) (leaf 59930162339885))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 67627683438675) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 66528306045013)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004)) (.fork (leaf 4358517) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 4227449)) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551))) (.fork (.fork (leaf 4235779) (leaf 70927023808609)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 81922811273347))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 110510650499207))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)) (.fork (leaf 970605443289509502063450570760) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 114912455172233) (leaf 4456841)) (.fork (leaf 4473225) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (leaf 95118293082253))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (leaf 4489615)))) (.fork (.fork (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 123709085196433)) (.fork (leaf 4489617) (leaf 4506001))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (leaf 4473237))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 105014032031887)))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))) (.fork (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 103915460059181) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (.fork (leaf 4440493) (leaf 131404458745999)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 133602945163315) (leaf 101717107974323))) (.fork (.fork (leaf 134702591025205) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4473269) (leaf 1084509830362486425114991837238)))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 106115691389111)) (.fork (leaf 106115288719541) (leaf 136902151184567))) (.fork (.fork (leaf 136902151184565) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 106115557187757))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 141300197744829)) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 106115288670369) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 125908377215173) (leaf 117111478853765))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311307448517) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 128107668906121)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 123709622460617)) (.fork (leaf 132506789224649) (leaf 4424137))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4587977) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621))) (.fork (.fork (leaf 4473301) (leaf 122609976631495)) (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351)))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 141303956119769))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 138003542139035))) (.fork (.fork (leaf 138003676356763) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (leaf 123710025179297))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 129207986053219)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 132506789404873)) (.fork (leaf 132506789388489) (leaf 132506789159081))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4506089))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4588015) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 138005152948451) (leaf 138005018599635)) (.fork (leaf 138005018599603) (leaf 139104664576213))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 139104664461525)) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 4424181) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 136904835801273))) (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224686305) (leaf 141304224686273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (.fork (leaf 138000454344751) (leaf 100617461096501)) (.fork (leaf 138000991215671) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11677319179))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 548875)))) (.fork (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 10939924496))))) :=
  ⟨⟨⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 116557896908816)) (.fork (leaf 131951059927056) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12886106176))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 16912638076) (leaf 10200834072))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 105563317338136)))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 138548666662936))))) :=
  ⟨⟨⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 548899)) (.fork (leaf 13423108168) (leaf 13825761358)))) (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (.fork (leaf 138550143057966) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 131953475846196)) (.fork (leaf 138550545711156) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (leaf 116561118134336))))) :=
  ⟨⟨⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 138551351017536))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263120072776))))) :=
  ⟨⟨⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 138551887888456))) (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 131955623329876) (leaf 138552693194836)))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 138554572243056) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2433035) (leaf 2433163))))) :=
  ⟨⟨⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 3088395) (leaf 3285131)) (.fork (leaf 3514507) (leaf 3678347)))) (.fork (.fork (.fork (leaf 4071563) (leaf 4169867)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20737818640) (leaf 25301221392)) (.fork (leaf 29327753232) (leaf 30133059600))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34159591440))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (.fork (leaf 2695315) (leaf 2728083)) (.fork (leaf 3088531) (leaf 3285139))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3842195))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4169875) (leaf 18321965080))) (.fork (.fork (leaf 19127271448) (leaf 19932577816)) (.fork (leaf 20737884184) (leaf 22348496920)))) (.fork (.fork (.fork (leaf 22482714648) (leaf 24093327384)) (.fork (leaf 25301286936) (leaf 28925165592))) (.fork (.fork (leaf 30133125144) (leaf 31609520152)) (.fork (leaf 32280608792) (leaf 33354350616))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 13 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 50 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 42 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2695203)))) (.fork (.fork (.fork (leaf 2695331) (leaf 3088419)) (.fork (leaf 3285027) (leaf 3580067))) (.fork (.fork (leaf 3678371) (leaf 3940515)) (.fork (leaf 4071587) (leaf 4169891))))) :=
  ⟨⟨⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 22080241710) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 22080290868)) (.fork (leaf 26912129076) (leaf 30133354548))))) :=
  ⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 22080389184) (leaf 22885695552)))) (.fork (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (leaf 2236483))))) :=
  ⟨⟨⟨(endpointC h 31 0 1 0 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003)))) (.fork (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (leaf 3088451))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940419))))) :=
  ⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169795))) (.fork (.fork (leaf 4169923) (leaf 18322358344)) (.fork (leaf 18859229256) (leaf 19932971080)))) (.fork (.fork (.fork (leaf 22080454728) (leaf 25301680200)) (.fork (leaf 26912292936) (leaf 29328212040))) (.fork (.fork (leaf 30133518408) (leaf 34160050248)) (.fork (leaf 19933020238) (leaf 22080503886))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 33354793038))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 22080553044) (leaf 25301778516)))) (.fork (.fork (.fork (leaf 30133616724) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 22080569430))) (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 19933298800))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335951984) (.fork (leaf 22080782448) (leaf 23020306544))) (.fork (.fork (leaf 23959830640) (leaf 25302007920)) (.fork (leaf 26912620656) (leaf 28925886576)))) (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 32281329776))) (.fork (.fork (leaf 33355071600) (leaf 34160377968)) (.fork (leaf 17517478012) (leaf 18322784380))))) :=
  ⟨⟨⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 49 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20201832572) (leaf 20336050300))) (.fork (.fork (leaf 20738703484) (leaf 22080880764)) (.fork (leaf 22483533948) (leaf 25302106236)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (.fork (leaf 30670815356) (leaf 31073468540)) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 8246941245443))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 48933166587913))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4325653) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 48934106112023) (leaf 4210967))) (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85214097530891))) (.fork (.fork (leaf 85218258296859) (leaf 85214231748619)) (.fork (leaf 85218258280459) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 18143888236565) (leaf 703197093815532109814848192524)) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 18144022437905)) (.fork (leaf 18143888220177) (leaf 53328528744465))) (.fork (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)) (.fork (leaf 713101823203226734181224775704) (leaf 4227361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342049) (.fork (leaf 4374817) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825)))))) (.fork (.fork (.fork (.fork (leaf 95110776053797) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 25841409253391) (leaf 96210421866511))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 26941055115281) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 4210995) (leaf 99513654485029)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 4243765))) (.fork (.fork (leaf 100609005346839) (leaf 31339772813353)) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 66524279021593) (leaf 67623924949019)) (.fork (leaf 33539064504365) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 69823216672815) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (leaf 51132995575877)))))) (.fork (.fork (.fork (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 4260167)))) (.fork (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4391245))) (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (leaf 44535523156041))) (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 44535523123217) (leaf 53331750395977))))) (.fork (.fork (.fork (leaf 44535388905489) (.fork (leaf 53331750395921) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4391251) (leaf 48933972254741)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709)) (.fork (leaf 4342101) (leaf 47834326425623))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 66526426882133) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 52232909905947)) (.fork (leaf 50033349713947) (leaf 67626072694811))) (.fork (.fork (leaf 51133398294605) (leaf 51132995575837)) (.fork (leaf 861672762837928402911926845468) (leaf 4342109))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 124801348558915) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738601) (leaf 66527500509225)) (.fork (leaf 59930564993069) (leaf 59930162339885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 67627683438675) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 66528306045013)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004)) (.fork (leaf 4358517) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888))))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 4227449)) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))))) (.fork (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551))) (.fork (.fork (leaf 4235779) (leaf 70927023808609)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 81922811273347))))) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 110510650499207))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)) (.fork (leaf 970605443289509502063450570760) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 114912455172233) (leaf 4456841)) (.fork (leaf 4473225) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (leaf 4489615)))) (.fork (.fork (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 123709085196433)) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (leaf 4473237))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 105014032031887)))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))) (.fork (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 103915460059181) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (.fork (leaf 4440493) (leaf 131404458745999)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 133602945163315) (leaf 101717107974323))) (.fork (.fork (leaf 134702591025205) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4473269) (leaf 1084509830362486425114991837238)))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 106115691389111)) (.fork (leaf 106115288719541) (leaf 136902151184567))) (.fork (.fork (leaf 136902151184565) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 106115557187757))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 141300197744829)) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 106115288670369) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 119311307448517) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 128107668906121)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 123709622460617)) (.fork (leaf 132506789224649) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4587977) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621))) (.fork (.fork (leaf 4473301) (leaf 122609976631495)) (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351)))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 141303956119769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 138003542139035))) (.fork (.fork (leaf 138003676356763) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 129207986053219)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 132506789404873)) (.fork (leaf 132506789388489) (leaf 132506789159081))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4588015) (leaf 1228113899115946189564484649072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 138005152948451) (leaf 138005018599635)) (.fork (leaf 138005018599603) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 139104664461525)) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 4424181) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 136904835801273))) (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307)))))) (.fork (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224686305) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (.fork (leaf 138000454344751) (leaf 100617461096501)) (.fork (leaf 138000991215671) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11677319179))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 548875)))) (.fork (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 10939924496))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 116557896908816)) (.fork (leaf 131951059927056) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12886106176))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 16912638076) (leaf 10200834072))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 105563317338136)))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 548899)) (.fork (leaf 13423108168) (leaf 13825761358)))) (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (.fork (leaf 138550143057966) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 131953475846196)) (.fork (leaf 138550545711156) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 138551351017536))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263120072776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 138551887888456))) (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 131955623329876) (leaf 138552693194836)))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 138554572243056) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 3088395) (leaf 3285131)) (.fork (leaf 3514507) (leaf 3678347)))) (.fork (.fork (.fork (leaf 4071563) (leaf 4169867)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20737818640) (leaf 25301221392)) (.fork (leaf 29327753232) (leaf 30133059600)))))) (.fork (.fork (.fork (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34159591440))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (.fork (leaf 2695315) (leaf 2728083)) (.fork (leaf 3088531) (leaf 3285139))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3842195))))) (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4169875) (leaf 18321965080))) (.fork (.fork (leaf 19127271448) (leaf 19932577816)) (.fork (leaf 20737884184) (leaf 22348496920)))) (.fork (.fork (.fork (leaf 22482714648) (leaf 24093327384)) (.fork (leaf 25301286936) (leaf 28925165592))) (.fork (.fork (leaf 30133125144) (leaf 31609520152)) (.fork (leaf 32280608792) (leaf 33354350616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2695203)))) (.fork (.fork (.fork (leaf 2695331) (leaf 3088419)) (.fork (leaf 3285027) (leaf 3580067))) (.fork (.fork (leaf 3678371) (leaf 3940515)) (.fork (leaf 4071587) (leaf 4169891))))) (.fork (.fork (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 22080241710) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 22080290868)) (.fork (leaf 26912129076) (leaf 30133354548)))))) (.fork (.fork (.fork (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 22080389184) (leaf 22885695552)))) (.fork (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (leaf 2236483))))) (.fork (.fork (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003)))) (.fork (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (leaf 3088451))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169795))) (.fork (.fork (leaf 4169923) (leaf 18322358344)) (.fork (leaf 18859229256) (leaf 19932971080)))) (.fork (.fork (.fork (leaf 22080454728) (leaf 25301680200)) (.fork (leaf 26912292936) (leaf 29328212040))) (.fork (.fork (leaf 30133518408) (leaf 34160050248)) (.fork (leaf 19933020238) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 33354793038))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 22080553044) (leaf 25301778516)))) (.fork (.fork (.fork (leaf 30133616724) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 22080569430))) (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 19933298800)))))) (.fork (.fork (.fork (.fork (leaf 20335951984) (.fork (leaf 22080782448) (leaf 23020306544))) (.fork (.fork (leaf 23959830640) (leaf 25302007920)) (.fork (leaf 26912620656) (leaf 28925886576)))) (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 32281329776))) (.fork (.fork (leaf 33355071600) (leaf 34160377968)) (.fork (leaf 17517478012) (leaf 18322784380))))) (.fork (.fork (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20201832572) (leaf 20336050300))) (.fork (.fork (leaf 20738703484) (leaf 22080880764)) (.fork (leaf 22483533948) (leaf 25302106236)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (.fork (leaf 30670815356) (leaf 31073468540)) (.fork (leaf 32281428092) (leaf 33355169916)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,2416720113589386319141960028172,297767599082865471574570125482344321042,15659842670925289361162544214577172,337644682622688423273183280481670402069,337644439144631823594504201035474407447,26611551472501694385986224773140507,2535586541190792238241093783582,186104251986542214890497141950568992799,186104251986539797038821883895200616480,26611551468874179003327384360587297,180786690887054981592196098807461842978,22717804197570936019325552790081572,180786690887057399296261342489443831850,32886730854116157514563312765433374896712696565808,297767599241321796603098800669432221746,329669314529127012267222960764056244275,40161567950068951842328705229721654,2177945403340812686520137377560824216293431,22068687851214777970012097658523716,204715716399240931661029344854877540422,43567269502090665129625028923592776,1481004571746774251303190768474697601945674,196739373710084838569004015051107209293,4753999269073820604872522731598,180786691055414826934773596026428461135,145237708880,143085244497,110339657811,297766625527204496884829708158133866580,41216362200273177183272971102195799,337644682622678749505226878858565652569,149531234397,146314006622,139865002079,310727143239329597863497825,133428187235,129667797093,3288099320137791868688260272230,3288099321908733349556975439975,3268289863133344097525284802664,1393956765137815488747451103605635253276779,6154882267793533346930356730734165266135311712500276596867,162180745131974368052331511499049046152,39674790119581311752153971198857372,20528096407647412101169656234512611,3343403665430015377189123031544606730383830416671664696084243965841638,170160738040838446568459869802175402247,160191122384636960750403366699757211917,2416750340277336151345822830918,19229546761166655046053559698624866,370282118079386700767496280841973077795038636315070215831069954504,1644360053834124851057981014944967000494537,180786690887016294932716542378822078922,92450327201428104341735479749694762736957851996630,35537218124944732637011940046737880,297767842154864438560189097180766671321,24016036828635119678110564402598363,20528264717921630841987060077302241,26123706422601350910435,2177964678688214697677821434983189379027428,15057351486400026357849356552853123154182881547445307739023232708780196517969581085161,149555675062923970888701316846254199274,26936109646286007343011323707789803,220668399459944399538034935507264639470,43162096766047774152942870219264495,757353080077178199953385045393289121456151375527547383,18824304655741567259948039819760121,34014407932995750400428547783126306457465687612186421190401010199502819839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15561304645361498098419733589303332710439824209127334154108179030216630719426996823040868604623496037290081477658478854010089884753304895472854302444176731429243246196765626309304679750902902174485213204893136787584390557423485121879136678347087009815000919144914847950512866345626300747378280043894927166481197532230242912822612756412285913885822002738393648948786921011675485273061389071381768972845388992167140199481449102423662622565880647103171453007853755529162884932879696652184045430520592101589275384070860361396274691449014436197777321742756082223785953839111842605505808795328542965073437061858425634571621882143828998204360133810377495522624901392427160536889039119906761141149998617763565384821082440058781366200931183177684579888358142665237221912614476731223408767490832112561836097167185105803435711408509211017451480364049300744225342153309927347919923820501542062747785695510859484336101568419222033067596801954472751900498672112300829630858971717969539320625006192697435001112817029403594998553714583546588186934612458830931663472515217466552008584837682913769146705402022405162568089082200479777144599168574020339071188282856302698599961706741348055833159483422864449857783265355770922900051401785904205146930212369677760039935905545743276504035043189985894597356955871437571275064981772219150821034149324716671712824921049469676653509653662263352234976729341066382078193232271312720928179914749661837861213885494806012274907138242642058325212259529185417537174002035674297722824635798675128483475593642320430692021399041815465854792214723166403509715648905161049758396704991401575285066939968392115477709750592778931640854573757700780143513645609966616580934009353440132524107530347770603936113884613881401358912152412424888794127954470337548805696802921424640663335921951869397824933030528871958233968240961235567306770064169268334663721729291099521356303567096080828755838717158637653462706678124428382827888819819928484221976125650032615371949052625992510538662199012331550756073140988225764255815232896422814982552363798078474911738607851246337332258138457629909874475479857513432309364347851927635003734114011447493383440623890392717819617109787889674454051770410274885026142374001111583587320123513502030786615489859450175331829092666951383837313827438278486579762645913137355376958243137561278946685406145106553494806862829088022448300875396127329060085152722651505841807896709081978369178428762568247823921019440437672245425463484593753134847982534381096494210382388146060240305543417834005961299242667283971305784715864746291180302306187633825752476288126231638950083065621338991329680858057184634487778078716299136965143543464937198671828614682052197128656963987851157988107491575565151042110304577515692529684894756407099155986627290522195570899586600300334724908869218312124469380501906881220235661508496689597193795941144376322808102557209249997477554608353451055443144291930278749377530707958235171157628974187652482130455743540803211823966828920863661992736208052304291720493819800785339132556087907815719222155239348358062840968872635754485411574111444456415616612389642031717235931656911567679082800605593196261876253722534)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290194,2177966007916359039027399922791764577489555,43242750948432238402841872903017111,180786690857339584946068513693184037528,33207904783999414309664,337644439144637868223602263186231661346,3723878398533908730527130325800,297767842154862020708585894520412967723,542082212367860933705703733226931266662903956638365373851161957916243879944145326564217207120911001752365,2911758290802637286683556647726,225985959678009861941595997354538439472,40242836246231324739646833957540657,36348583891762914624395108503524146,297766625527204496884829701561064100659,916774617594864786023162736932991702091172427188460971235299646653272555965627473697397052213,2341300881777161219535163002771723456516918,34887794776707811614253449079100216,1481023850744702943302068360190755915174713,22068687848796335998934887491474235,41657524977320113908159717963498964063937754141503,827662427258572401453511522205702636180289,35374632025900666463176820036080451,365493630800183196641099065460482795104623001969173151397841975829758077080388,329669314529129430118844100839923422022,4127959959339197984597013462209327586526870231228422924947100776668331301051601735,329669314529127012267078770800868201288,44542568424457712653901311507501898,38944613459447729001544549563110221,372204367044940739490769006057225261907,1393922865848293367113637381204419860501338,38032207387575934365326656611759540163010845918788680929753149515405127070677655695446714779716018403304468157279,914780033428878521755695561808149865861989,218009618434841479800169116966624727911,4068674409649692092540145117884879377705995999079614956158898493656279778675954537,38944613459448024221507322953864044,2373977959347879584934389398718513078211439,26611551472501694331934218119287664,2674044785497858175912212894578,148460835699,41216362196644038415060470910030708,24015571422417713554258430401975160,26936099741556029352577140663915394,233349987663821713584165763,1377623211525432182762919926520318977119120,82217630114608574383048845170630704753783853552529,180786690887057403723516010550748517266,289791419692923541869961864077247124372,42837340469862738669863241236419481,43486615319706200879726026239841179,4061263718588814909577868981773642931579455155197035507709032131950141535249798048,4090906493433567855606303153935867035989892271271439492103133273456167296437621665,45110475893359959425771834543510438,45434994447018386152554990564086695,138791064488,138791195561,138790278058,138791981995,138792113068,41944676733798531495709248820712365,139865789359,42269195287456958222492404841288624,145238758321,145239806898,4009388859960186200483276773560431168885121766930806987370696210644228256300307379,4009388862610497254028109180489750748861190202066828535019355134314596453171106740,4039031634804939146511710945722655273295558883005210971764797352150254017488130998,140937827255,140938351544,140939400121,42593713841115384949275560861864890,142012093372,142013141949,42918232394773811676058716882441150,143085310911,143086883776,143085048769,143085573059,143087014852,143087276997,143087539142,43242988661935772078342186262139847,144159052744,144158790601,144159314890,144159577035,147385390028,147386438605,147386045390,147383948239,147384341456,147387093969,148457952210,148461097939,4098317184494445038568579290047103482116433115154018940552999635162305539863778260,44867086978116139380684467528078293,44867007691916920606535985130705878,149531694039,149534315480,4127959961989509038141845869138647166502938666364444472595759700338699497922401241,150607008730,150605435867,4157602734183950930625447634371551690937307347302826909341201918174357062239425500,4157602736834261984170280041300871270913375782438848456989860841844725259110224861,42269848960903835281478738002482142,42918886068220688735045050043634655,43243404621879115461828206064210912,159518069715737120298897820064782914529,127616597381139409817474135336864093154,167493437809288859307717168816780907491,103692116287458867488220423915234005988,167492788613715547790515867301322298341,159525858200692207160373819950410896358,152873552389052739874658866889665287143,19148456740462739700920826275927016,44217990394058842542234905365320681,23366871025121762210432779341534186,26936753373896771997326899487871979,2931508511770125558515583161324,26936753365434291260024493385880557,26936753373896771997313700248065006,26936753373896771997326893313594351,32291636424574613711617968346076144,2852329916837526664636671988721,3723878398533908730527935632370,3723878398533872701730916668403,3723878398533908756916214698996,4952064843050818288247934424053,3723869935610413541557664486390,2674044787859293618926168249335,216680227991626147812073671582868935672,4753999269073784576075503768569,4516285764802221305012859180026,4516285765982939033117443494907,4516285765982939033116906623996,3307908780684068547398021354493,3307908780684086572792720856062,2753282622960706511864854680575]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8513995319510296837380910518301947976578162645617583589040663283734211612578964226494863685473417080025176339405088106805571372483486063042194157667035869034716941648361944788838201025942132716008792464840330452236172899870144014441529231141445892290210325288857158464338737217834891981644633720140625160472034275361077295121341234550938152261079848522894020324650495300858052234681710856442735836084687941659563113701324380891009541044007170069279087622608220630694172775032844792947404164043590858931661859351474033699398068316725296610250628979020111986824309926609511983999567346640643085456977965983978087263652341586219606820200622787092760765234593008837641547080151363703646500930727119684553937644555263246608733018897970510655028946392820970818101224170467470885457211572296644611857171481046295571630687762891067846320599618327631591334948823310685440178475725412195781309638936021797921681797602687959267678862014995799073286412282480951599242841219918241547732408353052583246086967454441012371081745512964690473036342541144365507270505880258022162673005590049983255839005137520508169973324581348943019586328117893228313906462493351200697838157995331967755133802018075215302758953429435767377960552234706864766173609838344947868617729640057664295707386265745563453259351482015012710640438256700499000036230299763438487325322092455774883404098374129492623825857942172525650641474565379192380267398149722383121400318426319619832505605435088715582848144662937001198878116671525506714461160705344896863544646572024125976529933968056857714379147940776315759980427710433441380940305564439767876548830970240664903776154044382296619095283960593390501929231335775731339974536319543481165751849888337504986608204925914955530908689089958358185171639212307878566686961777500967359839616325839739733001984362073630946549112460804191243565721202928986166991067669646473538840310161761565472100611927421625648992791975842898862398375498733179835852425754339478238519246998938940947664581988004887005933403654417887361001563611754341585023637364124355952042264249990859151505789649829624321586989381798207962319684585899668833364343562106274036774768150575387909757435582767095929204143511482731935418599448246873266068024526675223888592652950130442024372787702879108152742538871386842029009987549933445142144474988486899777944067280383323517690224280140797430787225611059413540101739868721919757061737534939047696055148710659813908194262902297339023123690132599665641925457212257534703615639019544532352349494238816842324176102549842717190090218034543061606262888338199122886596231328966605772952697516565444857133895330388008148250203890230286635481185314483682535130134088687823483825932373332688096143799184932271411439451822697480606711635918765481980240362519220580532111673766852236274550092395231405028930762667595903601324168415358206448954478603283467890978190042342784348401101440117107195923154269239868248059237612554141103659982528469765776302027857072229799299156822222289860263904195425418311342391130806334363691042768502244200264463256259621632818725628487872040115937986759604999314727025650123839247243744182110039649357187662885552846529050786399509806829231740340127254822967038645442454644776490410293093922724495489874745094107629586599305900971156595757443876486744676000988905470594025214958565895534447188056103412797561938266648889509890144421849354587622553840790307789516833218540215912311085959392380170154778468419932276956897836199264138486195153544664995481509)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2733473164185317259833700914176,2931567749578026538715247285250,2931509719957967308410813944835,3248480404358026903089242706948,3248480404358026903088705836037,216680227991626146631373964474400740358,3347527697054273456135469601799,3882421773158038008253802222600,3882421773158038008253802288137,3882383085170482968103345067018,4516285765982939033117445461004,3288099321908733349558586053646,3288099321908679299764377228303,4753999269073820613670764811280,4753999269073820613670763238417,4575714142308998702819847902226,4753999269073820613668615754771,4892646137688395506226247963668,3446574990340905884941785371669,4833217761362263787724288037910,3684259480983130226464554357783,3307908780684086572791647114264,3307908780684086572792722691097,2931567749577900431328611144730,2931567749578026538715785073691,2931567749578026538715784156188,2931567748397308810611199841309,3248480404358026903089244673054,3248461060364195340917863093279,3248480403177309174984658392096,3248480404357900795702069695521,24014927634359034497631122274653218,4753981135186490356633856152611,4753981135186526394226968138788,4549711394572603867728902718383357571207631910,35374939035030261663501614721930280,354244615838900883189965544579389297706,1225160758461483943025321675605075791975475,310716369115785051675300923,297762730888598233683335595109912679484,26936753373896771997313699174061118,7239232804119049745371730425634590856876680098575943128531986326590536,33269872382680344842708988371169832658967042934938998541113672272174849848117558547530,4516285767311230720409044390988,37484250257423127868046414793086029,372203474579307724337596985681841820751,3479275619725248328983523385117586881175983185,12163171762660447947238513916862617852124649401321390511187,38944762012251852933385782236812372,329669314529127008725412001644814013525,297767842749079285079984109939051238492,337644439134734347909319220987038667871,82218388394404462297290313321609868272153194665056,153396978021252448748297273883170338802883963814930317764221573676176067598327515077033164763645121635,10986125392613375762481839445478491177377764888587490825316,26611719851689850257485671195481193,33330580770183872344429468674194181282433076498110457134405695423286092900521995441264,33270079911962427975223294433502877119723963126371843257817355554402666768604117374066,297767842154855975636639858414407652468,13470597561009150779875443102776468853170017397,160190229473279033302733510700234970233,34059081604768520746024266889253000872423979062755009454875125076938182007473948628093,170156843342766329307354295394412270720,38944762046103104012139907586724994,5124463661671664975269473906194678572927309114614625056172772773976632539788342170122567322179788153442969542882799948940,101033011130056508903720690379796518030,757354543006172131200290971269092243347152435311023258,8378056120748947863671864822082156278380007958004006125731689501273264244861151189530853819651490,1393964737909463509236985516254157368726947,1377584659938103073662283823287272504825254,26936109645077081523396694264649127,26286993318060046824709804441834920,265862475865002155865607695309296113065,5796875657426907450951078237463331395958005075094115221797456727774636,4516285765982921018718397142446,3288099320875715681430851163567,24014927625896553688260121381279152,180786690887019922300633359198328100274,24014927634359181999515117696554420,353595011675925481313622101479824364981,24015403004543931401038843735184822,365493630800183196641221665103752066213291669731345176132531474959532765255095,297767842749079284194486322639906280889,297767842749079285079930038177964758459,297767842154862020560975913133717591484,2901980534962489597410538748409165874566589,337644682622678750243096641806947718590,297767842154860811782766282090261517760,286540952280926410815313346,2765985240045063563448456260643141984327107,180786690857339584945564070951157765572,22068687851214777970012093631698373,200727545178486508242608070025156171208,329669314529127008725411999445253887433,329669314647975300667699457731209991626,5517561689317103795630236044590183233885500987256903308752,41979606316413828428786755642308272065347501068083447762935489792868955075364234239765730621985451164781802689432609044600276,41981573264563152441189032611990071241512025927922761331504830137635708933481462494613930326418449381011962382052884271076863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 195370840282107773454545944465348311190204774056825084493174151498226163516194795141043241233741593567285927328582759969908911462054060241938209903102653473519838264958971032729476015590536406430557102085624921772545171751940650402014917661470660684314316538557190503107413075773806740949349119091230860119765455522874200966722863017809136559723645683564507860850599697198768364155701264977768963824145692297095156038305467467667677386008154450970704303182942908042859459318138721079120570681013853943965565886547415816058884726773593449900153219266874814921527344119351900026225446581174345940052088343360929505393920807785598340408660901783013478327588188830676273351728554715034988184721178295487586529865611031677616405320551416101218700456844442588532819932051345558423033035921156543908132717596582348518870231093738623357755456770923379576442929901176276048528160944496202640085016158534975788620040835167193099632827464894967626937795258073052050101367314578744303568722538621517680553426409540216194231707061695921431842811643688958700850183663343073333425697561163578793080241109696717670648125491861204681355941372320344014412624534324570982865107206168978557966829640478166232353315307749317924413554119065654990244461968362700142774059642967605687517691603830427050706301638550794839799661313848846107536429604050680323695769543420464189855892506104863812383650833826969012511440025113205567876122941725933356583117168593180702001275385185418427302594423470808736460135365061225906607310610374262013135243032831376003614987198303083146197593476281024022330043281514972540024921984001317494562317908441148177261793854656017109658459718153643593178463620763290268178358522624258867654980157601731845723698668265179574779298759254320289319668041678580018535146618314373178087753254973711532733000788622678097721155079562241815669326352541540534959658465045296468766767528877981490024694682789638713618511788000301495647898742223431065028937215331666499884782038063903494392031163616460251621567805034284369526751024861169324511877398532692073353954008298083964578370277289482495441086073526553971740920128472315825259907555473902855785562536144072626023910622651944343525425153082557954125675099104902522628580732172162622850408401646564118048536169694280334604427443795790999073174255031988072287694393424997031733482561846631775053301796379092652043481036571665204281903870840107822334054740081935625237442374004834035119962323889646217707971882586503542746093903197205889576888869561323370158300612436075308101314979490669581488412945578328412970707814170212475493269763652876925654391368069431126574511325275915341767206246156634183954949744826386488670017558385866701694572580144867428512837131530135267317331217918186745115016461835240031325850122617943566713605793320965219716179350555413355585514851952872081859323479938325781208117379973727410976635222807922833503000908244722845169045264626247395411483340075444695660834149511866985126841032457707956435717140338271261731417028996896740648189842317132015002119245094352652426098943472937445638157300593442751084941089487607683474899604299633776669603337265420836047728334166309054545836878255521300689282652242022228294715089796839710002338)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11330096293040006539402480719477573655202960957,38944762012252443247225932884711059,3248480404358008888690196354774,124841914813882324072656002741314556873879513635717163208473559803054604126206782368487129,5476929649892202222477537253082,156864157617870762744337563727712851675,397739251164516792961963742,26611551472501694385977413647636192,61523703130825788023632360301450674319834363570015231466990788347396800244229542592977114904929801953,354245183993966258135752028319805183715,196739779833637423912077283177338771172,26449272401930184010181749831210725,289791500535351403996074101564446775015,2765985240045132897769147393483157471631082,3836087548218650282393803440915119821295818476,285803329829580036330057194135986018030,186104251986539796595883853344057595634,181245383063859461870383145730450198027520330602230,993845963730354090201080174089524756296421469681981175,5137999137818796205647425196317059465358524095878666019266589812873991886196128326561460609691541265717499642,24015403000916416018380011912566523,31804799165710647363615147497199359,180786690857339584946068513695331817216,35374384433056663080426609337603844,904032306555553959085484315401121974477038676600952582,627197160378271021197195458534797298017397960922688723055003550063863918304544339726766411396273200535304,5137999137818796205647425196317059465358524095878666019266590178249401218921857877482668788798324976719599369,3723877189608053087101741963019,24016086405474498940258565040117517,124841914813882324072656002741314556873879513635717163208473559817562304509600867373127438,2700651024622568841397317967286723029669649,5137999137818796205647425196317059465358524095878666019266589812873991886196939662570569004013063353061709587,26936109645077081469344695127152405,24015571422416532836517127920326424,11240925983341441521007394059237973753093756698,180786690570086717552731123186665789211,353584951561122601090581810463697344285,289786957275600183955413381805773592352,350936555684355638941192705867319154466,329669314647975301553575556216891381539,24015403004542750683297541253535525,24014927634359919941346655232825127,180789044280397931634582743388680099625,24502874167286566609022247913330475,24014897915335315691232747059418925,297767599241321796603224905860534769458,4061263718588909282557249507936826149029766642981910246903754771262082119783192372,3307908780684068547398826661686,566724052840112661798695573364234819478515875232973470462105200840754952599024848519947341485228063758135,180786690570106061398862620982075692856,359053624936848659371366204,41468604950067456087873,455767690506018993347860292,2703702151933648721566110947141,24015403004542750683273349849847622,26611551472500956462171267321206599,2693930422095688636439908980554,2931567749135250637747737106253,204715715834672573900997489475398571854,38944762046103104012124512275961679,38944762012252738467188707616102224,22068687851210498055109441380161362,30506001937269170889537466087020371,36997412994932974555168432090945364,38944762012252443247195142530570070,111909506978674580914588736978901754545833526492370392105319505252216364332725468856096600,364510647805585944292097784633536657048127805281198819710551668528585143347399454223234811261536299077582593565235035,26449272401929003310474641363015516,2931588303825807262225699215197,40242836246231619959596413208762207,297767842154864438560044946779058640737,2901971893439053865579837921443282954590051,35374939035030261663255294319957861,112497825749077833014131803464053098886557636612058702289573735,24014927624687332720740317417150314,24015571418791378817263514471896939,110356576607101798486824804139141376371162039457646,38944762012252295673268945161787247,904041075565377933208449875214025093337189220350170993,36997413005813749779671864846849907,329669314529127012267511116365095769973,329669071140206931710737561194981758841,24015571384941455868053897580418939,265862475835275876673440246468148991869,26611551471292030678585444024489854,354244615838900884223001227105633671039,153394307911152861247115136400888799018124775698920584351399514004276925747822862129434950351999997828,328339924254255808404971902993546057605,4753999269073820598275452966791,42269383506330724808859309045880717,180786691055414826935007816193742739342,150928844989036553394220480355855795115647489749549112483700757005811838486382764880988597760239638420,297767842749137313962173570723803568024,180786690887054981149402183444394678215,42269383506330724898931301593290726,10128755161580764773469417763648075530156092241613746582284903664164423611431105447934373427616188436077189104,136649414641,44218158821613624406017164292528114,23366286704125035495188702297233396,297767842749079284046912370050229868534,23774211472568248549828706060667237416030017535]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9334284173488985598186467591726405014282983429655796710783646508395595056987176790893834824968333866481856366551421300287763706994548017668314161798474113321792725950044963385425434252558748638442157261879311747699321484507536187675167900295202039033818310549836859868263734117751813184140341360080978622516902235241802158837976737968983524472510810160319001656816019680464507088073007273263205247779997014362356526743131889190944327692415301857934977711600452661672334468413344835012162875479719695138096190669778664198675740984632432306737389856617990351838343308501597639778933177091264866562270385222569635589918218027285698127789383639507220080749505622150080938253576521833305882330168339976635052357490008137277651272602058952403899223191376501380264965356663415809088984043690594574412154549006822471131348682974432067797598592273014073756786436748553703807323639683643113527487274262773019044133785721031570201652130115992881828479226294650672986037553709038422546478110781221716597298383129993428584077837619748498610961350967930683647244019211310915873298980150050147483760278565115480383620748598271860326515151937735773345401955968927414741861369151183347888255282072346979200915443392043673764998343764997302391692311164085787209456941534766185675120035339246975912819015194525863011386215594916472433391431962737134151011418317003042570108672682971541863833126158359718924138415649716528138940296350998907688695152442986087098281301049006861434488989571753741158427079248732554230721585855197616801666268447560638461429799188174676013692539528253915248790400085475236370120672294812766586020196869417284035880284246199889506032880486700177737665593971316140553258866283947400308702783354551744262427961232169517693786683193216057638630007333012201806425982923451617676570495523511969788609368867395538004452814426800065730760062429333636711497542681427520154251330197909227137686481106885486479728266692075296850469767972940214963291550772688203417410395879223513236780817549378895868427839082861546039752027192714231720088052294368172247727775307910247527104093773526446668488692340173401243425214432427945730820426319869343377887083190024969661180644434128705694035009784170807484390988781064427211576013612087063257268387157141422597661943727993333084758893690292541963113984381687174009140424438669603258252281596803564992324037284314483408849143337178808397907603597878027269344703043660375596970454338416557770194854109387849016308923446202641361842408363534930926021215523957376872038675919038596299372316107628808842541557245939538203636175277017113747961110088591318831336429237199869426977402427620211061998171813305141767786003481201527563835103048538872466979566031217266778310277037326177307939953638769481017487586923570347217334536918502515653004780428012417295009435264671240757707963224335464338538760904630300751261217250148288344576546443979389597483874655075353854484666011470067703038706370584103810125461042019024697475630607699194603151778758984489040764148066890408974916832818952980207579733061461028224574522573192027881558026270179406923599660824514983030430434295837317938372571242624362416452443134661005223488905306693788174522285161366715817741553342954742191870333069058862949514723730128924)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [359057019408000589192337411,343610791803286033674377261040223229957,367551906770712188408509281501363378185,303082807254484881893733984622384093194,129132173323,19148456740462739592814643741038604,21905774882800077508576728058009613,23853123972658047252902510973786126,36348613544293942338454814940207121,2931508511770089520916028692499,40242806535670677038394628600502292,36348583891762914606380709994043413,5137999137818796205647425196317059465358524095878666019266590178249401218921857877482668788762296179700635670,5137999137818796205647425196317059465358524095878666019266590178249401218921857877476623421794460085445040151,5137999137818796205647425196317059465358524095878666019266586158540035620322992151037702908732445585844574232,5137999137818796205647425196317059465358524095878666019266590178249401216928015883805294979442614386299082777,5159816296010221388152397010971,22068687852418981315028874801879069,197398795728060430382278419822793562143,26611719832346299201820073306658848,19472262163277692097322184831277089,20445896999212123640973902074779682,15577564092362419610404890259658787,19472222495993072064118043697125412,1341079759840499971006083886958106937775303147144091687,110356576607101798487359603907814437536325272082472,13731926382360396385415947527518626607452636124319827105834,48552154674371923908653,43829788191502278694958,27422946905149825990960749471701041,4753995642296199598409037420595,4753999269073820613670762747958,311059148824479106846003789539679279159,319699861201541503939400867872447010872,5137999137818796205647425196317059465358524095878666019266590178249401216928015883805294979370534801223293009,337644439134734347909319231982154946642,43242770778445114142980012639426643,297766625527204496294479848006830004308,4753995644657599039016400853080,354244615769562942805932459465755433049,180786690887057399443330880924664698970,23139763378729295823932779200739228003670372772479384432037931478048535254958759975102804973934887048827065334888904379177053,10129093363857119491080892857455474781945442445845456927835161490227134275783859067153987570239634565349283941,4157602736834261984170280114857662980684348863506407236922174114890605971041982567,36347989610424589054654002088646767,4516285767311230720409042425968,4516285765540217175348414257266,40242836246231324289218684319471731,24015403004543193477223899436587125,343610791872621556206735088097146542205,329669071140206931710863664183571388548,89998339171397655998443241589617369543239947611751478968457356,904032306555553959085484315401121974477038674990307469,365493630800183196641099065460482795131845591322848228474911944424299533998225,297766625527204496884829701557037570194,1617090934604280949211939098245918508554393,297767842471780715985055144992405723290,69180182182569207021749842775123949174168840970184891921360513369937778693578120468718912784762706077,38944762012252443301271327436413088,38944762012252443229207136328718500,449623820717555523402750645349766308636028297236888446212135336107342696847527,4446972005443589870698123630762,844452400369518044044248433057772553356399180220473259099727984998717946557243993727871839888172440983729,329669314529127012709926804134576003250,2232718758472124010235327304581448242086943340155893363564773948965611179249399573269578029240,2285681693856820648477865167222405009745751827458262994422852024869104676079374568613400058043,30506001937269170889530869017254077,24989711411647997950219589423765696,40288013329350044784833,5137999137818796205647425196317059465358524095878666019266590178606283926148228462819583335616374522039605444,13069553010992042246355860416995210182237063697913593567432,627197160378271021197195458534797298017397960922688723055003639266844712589296182698852865381297234745550,290171713678017475651082453,5137999137818796205647425196317059465358524095878666019266589082123173220744669224719044251586060234770192600,11330145295695090796410666288185233365271648475,42269215117471162128203851665414366,159523586620334192069793032729013033185,20446451664059604868956127637313762,37930559479656249563367,4753999269073784573876480514280,30506001937269170889504483959412969,180786690887019920234345788377034660075,203391599669690787708135267567518456054,19554471368832030211571950102780153,44645703267069510103385085354206734714633948746072028668640852348229187615287604942157175553524978974423429257469,2052652361666616801837239256099342342265088,6052878302063666079338371882343174562322300087913269700401494844807428,13167719555614527817531649824205329782929833043260092815621,353584464723875827563219733036420634888,5796875657428084449430638319462654316847371365659859237245461354256649,5137999137818796205647425196317059465358524095878666019266590178606283926148228462819583335616374524455524619,1023778252741565632822899702773044171239086309555411216,1529978646076055321957495859084146369468702,4446984094996231338632289556769,2052698227172434172356616876867954600417572,297767842471780716280275101165505485093,297766625527204496146905895417153591590,4753999269073694484289868011815,4753999269073784573876213422376,658839173112475542384220615154782689138985,2285666275804271230400720305808539095711277599867550133410688332680139816679987791566826117419,4549891071638355204385110300131858758770989357,107066489577462889866352630024235140246282740528980237018569007,13462141313365143617471599815054015888952075427289453173040,8367202633982715650177244334049623969264562080145293506957875038613721356784315352236083351792166366329739569,1617136797513395282441248437478981676144946,181448059778648693757498328056246409523,181448059778641439907432735099429427508,11196324490950294882225766679309226676273092919,329669071140206929201836254181430139192,12533438077971378964404104006638171305441073466,910066066968730706679114304947423165629213724210617452757539232060,2535573241235889011043306936638,980554908393378670689491458369,6052878302063666079338371793134746591629662299832976215159790987614530,329669071140206931710287196826682005828,2232718758472109208752431287835169264492541032185383183225272663233362324384370915615064758602,341258444614200913996833975057638725687079334980983115,30506001937267399713869420776036685,8762912169371864912962428359252303,219335195448358231547054779306701068624,30181453675467800454776167274781009,4446975634582358083198315796819,4922355490000410756402681747796,16588219622427118637630449924665278158087235347590337848724219263617636066647054772038486430357850,44542469366282470133262180394637659,904041079044299659270721610646288515941388932276820316,1069699889406013868998261840223,360819802238994614319205529544194812821778037980303669861828629574397740981613151588458460925630861759125516275039260597238733154,297766625527204496884811687158528088421,92085353374310275427068511491252082327378348906857,50624458370494252646105667071090776157819532898662704813971819,38944762046103104174287089580906860,297767842471780715837319056215852980590,1484762178059196623938228891740864288086428216508782959,41038341859928901230569219900867728151952723611527104727877672956970531407004723070176666699553023742329032382836,1125562338185324875795901649666545305303308992134125941,42090488937011578516663707208229351140217029393438032029831906740219094785407859732338022717245528355733749471606,32291636445128713828308099138689399,904041075565377933207963028057686032226135089380333944,11285489353470666835774556648649405737209960826,20446451664062114130562110789818748,1050917575134115278266189957350246544841086,460479328611733454270675310247981358455885061895038266491099829373627908004224,38944762046103104174284890556078465,22068687872975442687037827812202884,627197160378271021197195458534797298017397960922688723055003683868335109488283188941076047286441431112069,2836696833206067131588254175590019330316691,26611551471291883068604057329113492,337644439194155469795017474182196631957,25122783180538441357233475231052207756780935686421723620988830481772972056540042495224926124748016091152038391031458336222656621435984294,40242806535669791162333526314457521,8377999082744414205622775774662774312426523119004981789713114939805823188565269373324108895459771,107065778460608850265677198616495065101089477778196250826480061,1520682234550702324294913601362256508964374467061389761,220665883638968400831200044745595853252,1481058415947535167675331137665250783140295,3307908780684068553995091122632,159516446855584661340452117844467030473,24015403004543045903271312713062858,196734181383506071096749467152341539275,159525615574433870866361179849862683087,24461653404212848952348606694804198273368651879613939176041385253008808925432984145505327778966908967946979549733702496000511]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 755910537035407482901408962951879960408198780377669923535422608777934136327761044129038400253804918970717605644371934897795973665413421093813083871460543967673085295231599252259846473385759784257082492510684106208524386432069649015115975787891323489841904194852869856158912463761912237069251903629835813009618872752865608368753147660843154106647034902526163943157820696541524641324587476529274704286789365347737278670865519749050845912801637223888892241439048101606602308561958318880647650365027423025078349889281484076769032026843437386172101879923246964563332119367203468118509396368075490335500609301614295386701439973816922079318173636283442034421127706944228458099560997065455902287074938806560402510896207076985515922479682172212094373934254830837683393851783224729407801539636917135520768886442584415465347211675845768056495875262006198727572837294488323200534904003592979201375952101378220711580249520160524732612378369500257626721905952175205312027770124200820904780375953132670481855635153387212595004008278138501711773454115107966222556173072991314083585848292478423244290767815258922629294049276915340142171448319330807021120793547851966740824742823248170313486457529505262057676671797134009902825972906461902840872100437463773327453195151262647372052743065465454763594916778904979270458480061824054013832551774453591785725107989404383965953078534843218760489951916082618096392910203340533672285886622374755608415670930369983464918157218937404614916927250209443682760362354056708303136771245796910980390910917573892682929876949850810187713675299678709900533624719757601754455267778439763910442015084596794385339770733376288059982356730646941814358707742199681622282492067906998485462829863805523560362668698274111343058657138312716770355548130878373965550415418635594802034691024857358924515885987053986641466928622706829841458012533116243010076891304160665435411067418403285190331713947271026303809201569186343426024817972940365528926715518484862654913527383236879047700418070165841802090757905368463812624246958158419726072330894560634756426220306310337980435451508080277313236490938064183249211802686005382846091445381337935230745199654014384318508109654454631229312811860841624975444475615120089587086206586313526526761063095955270977793716500743972035203017145209563513118640853718873562843057238134348903982736699396383555140794954404284431795031540879273285985396787669594378276525035218832188314233713352649648831730404439053783388162903304726557804024321174229587014222703843280792757926689597036892270622726390893294089469528629780439900945242154002909700886110274326321363858432300059549720022006511313438443381964072624647065593530999786328820245018165008669133162403198822751682954429201886200948613480587674776335807309838210131310985055442128275790086799440450081918306788718277402882064094102868587981625506682229844974263895436613351653412740851462075743968623626398130275794081664462930735710975784730596436205273023583008310396821126996562689396366777709085144905939456588853970308701959652910491183634181515583432941464890686840598168575390982386787532692256292304631732002214629128671396980906537150253160754113542145387991932785823876460222573103554139374528132044856322430285746052566383225914972775715445708467483762587619060046913329444312290948002260148344775723098864383874346751283109988830234046733096179865510339258388443895032474630854706308419504559955250062389251804030904037400699551681293835066389897540889817194492686456767878665262742462981148696793961973093123152552162330851439743074193634774907837049043073633641360249355412630321576796842475431967536099709382793808309326602277392014997614555661125518677978555060007977428387912432609346994195408935065070314005271887361921777758115388934191608598123707107217)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [204715715834702797046487874998929103382,25513157709174282682218376104739414928141933905928956340706017,196739780002063761798353350045605305063,24015571418791378817272311907097350,1022711431479125399025130176104794530386119317283999366966895482061026496167464785999650986825,180786690560200124561358153000472157002,4575714142751846661379248823115,5137999137818796205647425560589727836397682307747914178318841329201091788140803731667193009739584808834669388,22068687851214777970012095779478350,7510217667337132327103559607110678017557905709230374934924509267508069776176936315855941552872271,1022704966155323998803197974456848849910820975703795001003816132261540772202766863017619594064,124842704037979173581270591110781193405208729018100212909870499759760332315778086208641873,28502225811452361162832354720013255841776448674643,27586176753566502289896292148353883,766339854269655705829832441593670453065000512274045794,304677791756888929427987299,1372175370584955330545332924725007549471597,40242836246230291163457577316522863,1484751216796856746489698829498650162331813920358538099,24015403000916268444427422236154744,2700651024622608455476213934232889858726812,8411471658904738788259636833108628996977195179356477266954271108153892076314521305179081492503537,38483145931614320626026079400301460181478343526631527951050498902065177936357324107304789343523335002805311216633,304682513582856280905620474,414717571643689142399285654303118433273504319998928320460785884159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20869157049005765645738649995244130135179151146092001426169144085390785953194147490995572408383662985909615944182139307810150355509882676614555115524712338747574198966381055820510672653658008058360551396868793883167279954261706525124830090952135526573474033594847232566213398954613910222125613189793215844087113555071616162705990178711356982632086518553499066776003347210123118066764172483591925855462689563397039669051917198877841094701387132061008585101211037969915429523044145675545739834280248843894549028595728487497159155463649882273814387513110616318801472258383877511864352315172769677057695071011810017072038661636478952400804916171007178861046910982958798730943071284261585174339054303700382005798541822543210253372232231327066734275350896599363626680726975213419256828063983754250764158599053618496789315147711700173549686542571737606912997374936688021319481722504033141604057959552505977876153995534830159047060628863938170729011341675680478479817034322621147683611342203187217719734266764480282476115328346535132944186971903631013095991924290966043446879434249580487758509355629882432966782048540713780401747348074419873510063427245880537229392171806430851286579962596388198925683153578750986606407061877465055998364893199959390557685229941932933220209060145950513248483733688614897084593342841278263418678657494949607580521308286447339901515740187934926933393597471605922703985328517544886987250426182000983310481246716405389193288153689896424320352921966836558907189662665467981326857572567326596578870634082561030351673195989372968832504516014363577528980547805054142489585649392945640866501853870300727995890907872456808683974118966830093608079599395976846747600534299164074939619021611699157292822364272952155083075659614208709563081455239065795472671690240903533422479240012150913449012322651757190807538838474430031583160529804957640856331852903843366581472868948004527112949372395935993015637446366952080279653817308300339160445183568838727344698594602824059574117651052370087521202711462203817217680533077784380325296680758324787944204623804260116831124338846324199397847191363942376096839027613821020695985229862066446647670394573881350633993980654154019113804237365862831106290369697224128344966266798944088369788918534656345373984234625773375872350844640428686759742766344933478745126227437290896349522581150585123327327864261967208443436758423895765440540636680761687196586471745212657752330614218535006074230587531449451710093296946546872551810570959489322774683251844189409587033816577338952997580435981298978416973245823383718112397643491474572489940565544878206204741844363809429246771399606931283809811665617277796667605078279017113059102433179686872950796071345218487201286182917901481947318200139633052254649008916566242781408061163805443154237787967007931000673777561718924217320612425732011622161247914343964898219809065314758714357439112426390017140443980872335537270916695370805591426588086204)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [19808440474223976912810806775685043108227191236523940884665200439974918558957572713294917757187288256735021745225021104357308028787203150,22068856289640299525054743957773481,125340695066820662817794101923958484829933343496248484800271394047169339561138658874596688,180786690857339584946068480707029900625,2700651024622568861949056900735418999676242,354245508532341465924518042068999904595,150928844874945130524046899275853181993060371176610315141940106818680623017537620952708371847845289305,153399280755970865040941057353226361370210266078881733507939490750934119092562026443548620261977234778,10128755161580764773469417763648075530156092241613746582284903664164423611431105537089026437284277914865605983,18724178131389014959787743173069915840747744593153275976692046737631689904373697602888028626885984,197402040834368852134777561208724888943,13247867792732644139793080597015071192726478195,26611551483380846044780974320131445,43832941104914652339594,24097731134555342127403747580878291,665272821162175848991902962398457543219992751709146353398367354333925445190911193958061198665574839852517,59663092502694815352611225335271946404009977764891444409114110,1377625206665866525575279569104285271596543]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 14863392911188922639861807138540365809237800362537006176673749119396797588528666016669839901836528115001660618479763742983262544761900020365188488064577781904654750213851715934390143293719359575604575717214586739113880351856743476809939724922024255394596523315995587844046839033458296490944635806373362146114744188944693124318769089154163957007322326004629460766057066177061190679700179589287469847339051132769912647003693144608476146944195063061882507703711812104627042172283534702467648053601326778163361823991283752489589754203108703197897343625992020636196340202375057192366503447496679381751944546007218307255332903399018953899891327802824719347268965946904411584094837962816320225244713282048659974440310424775656262115439233707784801875297155919487845636831488634693360030082906999549021593861946279926653502500419760950495611521538052166736388762197824040127399677793623893172531170765881462380573316568709753019138413709441792310121413506064490164428111784422349417666107250504096725456929858689283101932832119716853235238333155079434472030245184732372990366398521643817130566344378617966950360361315827109751079737176324278559383987581280223000532109194171342415045399262344564052840659273763755296170390465710818039739493244935700786504119421659981069479599272310488258314281771811075000584634683336667472921066307985541772670806687796099328710239334275644321718084214905326260361878043045334885094179411962141210288396546761463143984026860741552625987487174478982166599613828010290104788891485826198801209250573504562416872322324674969811805752506208744868577712690881936067501912543387157746664349766167248582472218893959830448511490406801200285242316518073842451137647722126966338088159189435572824951125560008637801555258214283208168021197850772390207882928079777637100580424374124324404867128721304404520782756479424793227622338016736171165044761659551799371696675738614094096932734779689327981055764357368204928737790214604906751614593702366199159044271089173869509127850700052021442828124901606350729474823814418812140047145259893407705460768410394653123871642838656404743747127419675504128115527985708658979613415061813117030653084387676768709607903308376788867793327749436412227056760663040273958336533698247359405439145625988270883918288006978543502549726312455580925425434704617961952539846305057620430221320513322395416149662231755089453053256996058464018437814884208613652024589507334213284145502111298335008315852055893908558337545753972044657879319202602573279369553977425612798120326146175712277419337270074289963722974576893118818750448630146364031420620889713957515894896526816579457988720020002171529209198640548103738368838831352436774580111264434695754261235800867611850046902652165041401248820163176392408633698219613351431211709629933368745998904328579885480321169021026036509215850871484188344)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2177973983284185192088931761632634967268885,12132972043740226352335666283631421527484014127,7283092346520363202223047777144701611246857564529235172944,9913337543536628749230996515681380394393363917785152371371737802062461815498672227348964805025455,30506001937267399659755852475965240,81210061156652063624385652236961876076425074382344903923726356112334895748140392234566154898511077261,108527692215665326691297702581358809210129592983449,81210061156652063624385652236961956961205807816682780347651131694677472515627383396292217557852725246,36429743255250296879570448427261951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9208088319095033461389584730256985602837971478492580614423989335996108283676814562155160427639352018185395576136770766429096689476828328796840838810465024091194025544832159399872964687069730203698886629526288126752142559430928853390283304691243853456263005529200388149645070352353165018520123125286038432873015641887182011738322569782214610541910249296244412187386253615047659489621629616188118727969006759711761023809262148354931814959343026769864805338877639963037556235731906091070471943569432348622260752041009757992265038341065688209084425775086981693441725541479660253266927736467563310794092348120288223712641918456895792057130094317297073015443460539124319699103971707863711493022182938208612190468657413008318573520440094363915555676067499919181919710235323536836801329290878648993432666646894714862319883057826463057517325889818059850126867846460504463626911341805903826562417061385627099994709051044350550635476152214139886647912783956474423999376639705529247656487621941764690692796542676553158278500950870952110172864989207271935736514264022356615077362168785878274571551877848286310371662690447070512034413025707103524963851537245721841958392079633316328833541322856312244206483678319762683349391078217953875556773133088930667475328383069422013118126822681706447098649306704541745119390717686960003417995347848778905877021670532178102741189440104266276574271173018545115119754373694222809404253036807777350889177172766782161355285054314922146721449854489245852253192678830350924371837755818237272187765143975764556558501120736269856720352868948054931290041616295196989188154997079393171630247080656078578305019046682867596926106077065978314495708353398074816046610557131714924804562446277725493837555104466724429421728823267993805382779040765366912773753926079446806229590591250334326392836623787708232676539628981681046200842069921988193202682038506281662276928983003729235876290374001589616647975104079341035593546528489161619872476119609820405526142101636357501406494229454020521860720206269028306978163481579200334092016930021668951542589137419654341990289135590035916241770114627770001344809545287417709359756643498018228486843000837122835760282140908451374149101318893933439624949564616336767165630885685000316387146025025062882763014687736222607821264631130236791380787017627228639975722597664257210433294608748156982587834602394716543573743535421904027943006422180419782547081461854740700131367557038703364270508066374971622803383016831795918168231288800030442480651352127927740849048392610825231031535166896444767368532061942709943644461773971982875272027427677129548560954512021564820659875425830602589550471376544760797750146913803752649808048202982786480397735133961315765870245908576178511689734639719622774257728361559112536791714677485760285332)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [204715715834672573900997509266607874114,8578345653048706911426320811168594752878692307006173929482903569333626089727211670484490156875844,910051604232051325187408919749139571970830519791462430748838371400,68632568485842241111619975632900143337221696986853283006244960300946401208760664632386162423966572619,1256606170408164245802237122443274765276292818595220463738529380347529945504285454148114643418517256806479,562238001036019639186390840384717974218520141716302109360973918465082349326128766338675540657367886700624,562238001036019639186390840384717974218520141716302094387158313328379878952782336876664572835553098178641,68632568485842241111619975632900143337221696986853284834103261531382122690759305833190011820365160531,562238001036019639186390840384717974218520141716302109360973918465077032170717093723329289329075453796436,68632568485842241111619975632900143337221696986853283006244911294304038612589804478375545082235428949,68632568485842241111619975632900143337221696986853284834103261531381879331559459101994367336656773206,8377999082744414198195797806750505778469445432965488648223261755486621238885349882122086922690647,68632568485842241111619975632900143337221696986853284834103261531381230225116617650111608917619482712,562238001036019639186390840384717974218520141716302109360973918465082349082700230967641063725956535001177,562238001036019639186390840384717974218520141716302094387158313312046325340577290629094390076724117348442,68632568485842241111619975632900143337221696986853283006244911294304038592777926080333534125803806811,68632568485842241111619975632900143337221696986853284834103261531381879301844060389795417172306141276,562238001036019639186390840384717974218520141716302109360973918465082349082700220087013413186122798964829,562238001036019639186390840384717974218520141716302094387158313328379214338784441999548280100660233478238,45397236893557135701536178912461942859927017249897623844915997994974126310889438953551686815372281114820035584095,45397236893557135701536178912461942859927017249897623844916030927721850969726968132647702280462438882530566447200,562238001036019639186390840384717974218520141716302109360973918465082349326128766337347339055262974713953,19535299217684954934219511789722450482694482550966237238761916809232022141838366735648496287927188051570193482658747978594927907023462498,68632568485842241111619975632900143337221696986853284468727852198656393159649974428685657590496075875,68632568485842241111619975632900143337221696986853283737977033533204934067711078384827189961722798180,562238001036019639186390840384717974218520141716302109360973918465082349244999127924068858961578881556581,1022704966155398120217413276968743672174837005332107956662527783274668174120224398903655637099,1022704966155605641352343279587729353299532263191963738963170735973032639509063580715682209957,1022711929409460687967757351951437596068136440290084483393939891318532827805518402518530498726,153399248420085649679821327069904949258385261336653768565088316267338354666315505550986863413887803561,1022704966155323998803197974478241212698581563595015593120864160203148036016460212816075399410,329669314529127012710233048909237199091,225986691033178031115696323358743994612,220665883797433188340466011341791076597,68632568485842241111619975632900143337221696986853284468727852198656393159649974428847806970975068408,28502225811452361162832354720013255848373518442745,297767842471780715394615212848554451194,38944762046103104120243892710252795,124842704037979173581270591110781193405208729018100212909870499759760332315778086208643324,21696115886713367581569410883856090192613504910596813965336833,329669314529129430709013854405904572680,1047161333750739739713415233570436683347978043025649372799421012557024896519091964340982620426,1137858962162226774297643066672287849887264040814097927109691686440617015267601620078836905197219847708939,1829383148966739261586213231052866893111744099580427143521129113707041065085066068937597362537,1005714022273599713339517756463200595274558289095261838260565220203161754352496776519270214936873970803103,67492380610020306565316391647655640169391315049573806286116949300032592472524066652116453282788813448408889139709,2989208478740896716428185098252696908833279]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15413800798941833807880318503722296967750676730415703639657566593026945915041266786637247368616238450474181659856037785510772823333562656181065625105356885485705842212448740485362781347448984600431592671488608348014492862427672446736371593524860530762905575260443851832202688263754398640541270368209603667047262598451759796175722829928740021194714763983373528425112079937231391297686980238663636074615123153492460211967290706163758741789670745814137598367996049607699678237167063668055912883937854964390425731155159744295063851500392319993133313087920023231738884070707297580345004391987424946149332619271965193289630193638368141592959916631431998574197166606038182506053909953487171339167571173992298080822712211823780163357457424082549330558082003527519029730889878691174687024465660695192336391608022592923090617491119989245233201028733477887082736608255275016872642100479418155286610500892054429517509499736420691853641308593636637279074351623293234213123828503267735072922640626010027193753618664144038510672910738720924585524948914798566418790946490218031101126912369046078802001531437784427488477578259013402507226789562304509019305800079042123134231033969428106298883902791807398859062788713908484204934363780270245820617536776483728193883921131689533901506074457587501105059279925669163304161095392249201945954392576404000889591511763841348891294732519609456082660658356613447876951995417262682801293831412252230026865718281585988006795480762240033922055383575468273391273096941264952255476778248828630748561691702635158820936395897277284758751144964559235043409928355545086490213556200443204372401679388958329823260965289829908702273900627081597731755620783014230153367701788270882914126902096021072996935476815478331561367951470638470053131519201583348897705658162219984319875875625568334137661207437505645487840424625167288857805424576078745592618502618294546857324658694124947354945393372117338487939418214759630475804174445438014538740323820818450484912148634770795012729525858018406909153526199315503201134990004780975934744193402693449018253213631322627155859785625671209604869339432180889368216512540791939272223019554842481368163816699688548302806643956763817623453562497411921567588891476866174908162908191249714242816791957834057091670324830970789214491457293637750781540818894047357520615186510210973614933411417503734116462153531383167370576778387153746560894591321715827004809481071413949208334554470905179487087050002771233844789765950665896215244135601845630866474493010772983950572490049889749668774360805482029679251965705020477637581537129145510438628258866810574012745626498308786166942919385533223146127160280212372489154185604140199917124773801561886161038059954151119429241199424863878238724618806306238324135076644714940964669365637177642283953486473378155606324269529007239541277419896395295724083887735537135681315771068501149594817039101015303319513134839272087132549276037627131555532727333644966372642604426193769547367959184045333870592794041112131554505)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1069691426925276478632840241682,7339757809169264958650586397706024248806846209101223167479450148675418883290471087001290954368070574596530707,74374902641705149842863271519806052174022187430538193206215046737139516516407283432741921738683687445,609279202440848587512735920290251179409589759430968878745313662881538613499889878421255718143243795407383,609279202440848587512735920290251179409589759430968878745313662881538613499889878421255628066853201486361,74374902641705149842863271519806052174022187430538193206215046750432120992810100588416699106913788442,40888035134631375903984293142673306924837759461445607871951745240024398333446064209497398364212803062489711485467,60127295972714618541265605262766706169235850412190738051892838306238572885797974896162997254239409377565219070492,60127295972714618541265605262766706169235850439157266737272762925074207849547834971820072620242516178122223755805,40888035134631375903984293142673306924837759461445607871951745239659022924113338479946477156033732307575728349727,4991215226395431628904332659017737661723359309258497054681609526236290550966055573185598201740655496196629024,74374902641705149842863276947891626859043826362544750329130964776458423528312508322525245175719109153,329669314529125802308349581039601459746,690804152284087878627193910107730424732343511522458958541278483654005496301144273014775554444938144311066391207846435,5009563215323352200997219226180142596673916456485242276352254999630191822144131234152425134222765825114350116,916774617594864786023383741102377687690174036771285970130629847237603375953478594900799037990,1851304241647729460772657519308004376846887,3479275611749555806009808925782865945187951144,5376634035095492218720995329978991250849403280858285826641772257899934139654923141310145180411565958564100539620536721962,44045386015502272255762393743187843362033451901892537824930252633593474240919574168512995718460788648641257266453527201423916,6861676702078185273178382334953763482531414420589486874834603152286256,13069553034742291292196923496931323401928383117491194405426,337644682622688423273093164504631353908,4991215226395431628904332659017737661723359309258497054681609526325564321791179013665340711679234436784824887,153388467252341794489999651698267380027427181378800559918563340296706076324051229897242895833253814840,4605885061461677959147695112021887833209779691224077632313955494069723827574532127377220503916369711351308860,311059148824479106846003862107446714941,1377623212093755644252754270853579935326783,1047161334600672230397616387899764340562094928905884546760265421507030886215011603977137660480,135617922992669974996868921016308933917445573024563672829655261773367270875230533264614505928552718913,42269215117471162128214846781694530,38483182627592176467113231648271907837329207758012781131078511898498129640929994610296061448434078604144846938693,4697654129344748103895657735178740511606084398959145981939325338481864697854313289011916823085922596021183046,573444107586028821276325407126310987180214822707393722689578352989544985553627702609891403000943044829767,4697654129344748103895657978034590453667122203441930731494633026697870991446874708105314872784031336521376328,4697654129892361788393939913554669211798047298729333106295148970853467462688563507026832507003976884215194186,568964344695389652982646557433356381027835669360123547814299759937612438608137240536677320299875781419595,568963797548903444863096682502616566895844255733194900469364528888972669042542300601049866927921992671820,568963797548903444863096719557894374163955052241784048058845296771261526023798340569717322707954317763149,30173795716886377045067001608034810474703549991158717706628477973533850268093715358288,492562808608478155090648613184941281581858894741986944550700723556074690848404693828246944652938013572991040385819217,562238001036019639186390840384717974218520141716302109360973918465082349244999127922740531236694707512202,1340496007769631485000739367839791082098376337287983896098815567997183850902830716394301137803,38182514079275920025455611495171894326663893632054587765097607135587499107726582685685784956244842515878627091342,1022704966155368472014593485140421279481586946757858974109944412601263181259378921996378284946,8378072417036758761888604194538267878804063741288157912497852562828883362258460912157393739162515,8478221253777267213504045594334866803679394394078669475728327191343238042027480002096678205236209,69453588510943373013025141508791228855741598876292460345166450906965935305273700763182268952686470130,38483182627596004222761563612162177071564558047388230266108483570832773421334062771405736902837563978665571755007]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 124931862773880979247720799317605554385615918544310911308287797598499158575420302487350725844518403856129962145645611577739736424460709287619369172244734651054096029080622277340439564449403109042145103644897713024814984840586744054850746486203532513887014499325581378840513732201945051677609732128313836999779501195027078850695719941704327664791143862126550023138125213914076741416265128449437800001214604504895484051256711996046706895780787666603345953275548421494103935212581516987773618489654910939541290425089498723921776539258195259529263749871869821839064219017712624296703541006444557352414533918716782779361178096807820916783631647675713704465455721126277603156203638567153401086217976269135752757377731070795405094862004837589478116531063272594541136575006806276237414510759100688391323651585966776197471192594973898109755876626254753233609221299133889459837355498965069694554274610774009950389193873389926329374055622889427722560434496522674303140665219349743616981175763245883399315698325906637275839545002733224017522507021682345095158920189896380343974353986148517452246901287114209334164271961471207248684214059577802720453209666295291996849418794221083247104844270632069526183321614993109281431513210549329248026745039616425167060539020964739432648562001004588844007343407870964724353856640553660422824089897231759128100875390843330358369620510192812070282118923115262736170244359195935497905187474003010085205756066917119511756952369946141033922329232775605273766529464230455177589214819642795176419725233215831801357273256583738145743345688728044356807638463551871256109405697481793974735223119620885504605342071308777237762451470162349760730120511036274434445431816907635859488760687724940406034234629640441131705555314105009297672173212974307620088848611977911496913242366602479427677545847252334022644944576213819115617808669989776758945710900343093153062969475020438841321323164521589273240116545925749566389455734129961218336692026411347837913439804915427634018691958784955048091270077043808760202195333869256918720824152181232820583760129531339300407155001475042385674578626545787719069283853891825473483059341059535334438787679845167965314440428649213717383289479887629424352239147567528036297715776297266835246785275978558185014915168531986713772996183511426861823778353268093262638296685751653436943890957549112030612461372598015863195670637099083069977052101917391914129389937863296548453611437443524338953377920039677055393841896227821867474513610047098247396940772153351824676390082880162632130746537367630201379763555451571609808980639139696829828690652455229297253510982987681257491447949477051597851627643229745371759912843626148081954132405085124313559273042051243098328111220240179741683002399559680026026515859202828472269953601522587710688978898062420959407498274218505557246036636207920808463821723169481731676540045473503631032227826779111742776873571836566682652285983842172503228826724670401058852843050751914239636704932814372048647333016377928416471225090042570286663061347066234869398624212141674673718394641789)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37731208597856150670372942326645481954384294462418563697948335358940143215616498430418342653058304676600215610471,8378072418031526740469405112945682007369839025616647417099261610733339353272930742230199180567656,38182514079275920025455611495171894326663893632054587765097607135587499107726583172651787167625660315967317714025,38182514079275920025455611495171894326663893632054587765097607135587499107726583010392510338412296924389307425898,1022704966155605614212467869496686223488974733506650315623580513430822800587786476156352570475,9321351818670784043299613286171520700138872548241281521156166218548316744658763432163542461940113337984590956,124841914813914891702276057868503980379618571089422667910456797112478955558648970070828141,1022712923448834622957302459252342310368749696370206078388017272251055736296381573228849636462,38182514079275920025455611495171894326663893632054587765097607135587365281475326501719922088637330447996685493359,138898799079842006145739891336015929460530037637048530721621441354505720737687579187498550485235901552,9706655106667064285248716730877671951197849269338160303492623571762013702398672417869166948381710565253424241,9780047062378746573620262999527338733303339348991545299452226414622395234433503931727407542081234587223172210,9559871195243699708505624193578338386986869110031390311573417886041250638329009390152685760982662521313928307,4660951425692861331232374450094225381672838578131663545544141495909575079769672822616005548002939898618291316,8807608128688440608320617877031129437199674299503859435001672460709868689295737007100440745840232092309496949,1191613656427102783389572318403921147189571146127709845027139502082464930191575087802062397632825006335094,38182514079275920025455611495171894326663893632054587765048570275454139545339740525697971760927039641680540181623,124841914813885943679966728819648087633366399112459350414290386971469091162646991788418168,9321351818670784043299613286164110006427684311734172978115610192445707465640162436065017176563606897687635065,124842886163187819743370989810334958110106226743741374047950617117173745338054824196940923,573444107586028821276325407119072324941114872834013041288382320472665844333105321247262392365168493438076,69453588567981377546764731749924087608382208701427601257081514135104572501260331924839948034701894781,1110982025155952435174350334367138053853563462187844184933407045576135993817273514859414540170982324282494,1137858962128872347221142191495728320185248882805041183631805646272700851549872980676512029970172899075199,1110982025155952435174350386241994142599160560596666067781683560273496363241989759262597058316451983762560,1227448751815927477638905994908017692387137745677990390654649812786340622399711725468989084589215155594370,312791155337428336848532369368448158324030616633791182971277863110737489203289476542178224815903810729693646059316355,79967838809709166604512267733933441333468912263808606621510010731295045810817237294280743880470992794519561413764,44045416305794837118106820574853236855880452461306700252210621752478818634282704064811796174133131825392080477028794885055621,1137860329427553345733945339739088819685363724014155361384232013594352501356291123678094091100323590546566,2562385144524212935463177169866327312990458811464017370900708456009894388985226480734353691979893217236148108466755576967,9780047062378746573620262999527338733303339348991545299452226414622395234433503931727408575243026700469118088,9559871195243699708505624193578338386986869110031390311573417886665742295248176941159551482876398973690684553,5376637732640971327893898995953764265423083177548637792554145046204477651713204192417362316907886269411471721375947924618,4660951425692861331232374450094225381672838578131663545544141495998788952258723131700266195877591121123189899,38182514079275920025455611495171894326663893632054587765097607138875743965469857742971487580081512833712658687116,38182514079275920025455611495171894326663893632054587765097607134491372879728405497033021331707630251137482990733,51108892454863099380042364949467992682101647269405594622730866222109093944071298502723661194852260804312273364110,312791155337428336848532369368448158324030616633791182970674746425638636509864188878397753018629916533957843268773007,1110983392521440065567019332768967243107719737283568244576649409495175813394184816637699639907158872663278,1633829188361797481423395546970741537289787785975878716190419792704214758068751202084710360303,329669314529127008577261581697711351024,562238001036019639186390840384717974218520141716302109360973918465082349244999127922740657359474506441969,1529960702877365596240735352364027015701747,74648409204474059186425142545983163959480586223624953062505150268936092518071712582703442917723317720,38182514079275920025455611495171894326663893632054587765097607134491328278238008435786738260271084954414471030242,8478221253777267287620030950932319557426874020128331486889348307206305230947449334418821433370083,5009569941119865084802895932022260495266526375791859310125384299332696461519053414210741678419635707591108095]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 103403044942866978542063063006472805129290175734003849339507012838290191104927816611990714710386420994078478530923249438202487348486719667551598975126262365156297402084631655001933112833005424036838482589034895395023321870911620742187305629982302995167961803285509314190392120689123627732605874384301118283015207475494329653404604766758028468954028942944424047828124294963330972622138483319281323677961759331738110924752470018699569414205277356828396482540133627793467934293289971664605112536756611170266674589219299501886424962211736885778630960946017537404181086347659026835141972439004340026750838968242719411326182919843983786829468684301540132259352816797654167272310228631074140202107877674604096069263486866902241701473655002255227719286436225926707773157127508304599425696124359314543753086306150817008747580508205929382785066641555058305128239844737426371173134978981622969647805280223267917106212961562268990781507624664792427034929124012227667637745914126828719150128983530941203076102580954129466112614257034163838985464106881725739463890327961908403662173076851907443362163939615160355715518647244004988989700005173321142938775082430723976738313986165831810575593843962033809491698444047976152979362553280251939267717430744798384708822996878614959659338937070745859421726842350247324507865036084016868738560009097726808500883821516708723934955450219277303480747583383007045769531817976359675081571988095229095433169606441919541179620371537610143819911432716738741702870716884699123562050353916583213695029526466805712336213881897798432448288768413436739069935553334305221587237403694572202141191228220774858581298731262715381242130534913853078107328602371727364245528759551279668347931050547340074407883368746060989912324533313099700141195016992033180731572499796792367776567351608345511152754239206689132501429775737040251334739447093854519531267021635411516495555754117401516963098498917995964925746580046034693973879468476358866612960826033271156592182831036793941334561791194554715671388679159104590836299686965148845216248665873364292842267935100962831436586240773705679168162750989048255275971299238677125870128066271771753544930388560491476228340125856175057155352828626201562354813121469319383046140173783711675265591089818633386796050763873299938648086551488141747872272531528164290287289692509554235999010052720559619484588412115702391893259839039994014102558972186752431590682012680610598095487683969476943313852089041877735437000231058912339214112703409366237341249427160058738519239001529182217522816493992192246176240048821446413657477361079027694532413351244056365646789740577905463407082701923556425693344668433044305633388105903010253774789134501860507706505931526352742179638133783490005002120201865836346593546895687892414819169722748664691965838075794486987831389804108971223288784330596681505207243375260225506375032104414655496509039879638786551459936000553474656811459587831751023338672784132021117480424241252648176288120616721094123498936068095427135038175715925858813943583065622827390404299590868)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4660951425692861331232374450094237142248653950818264572863396733364573656809313760823515530092797397332764177,568963797081648111722701959240019182403400140480745187117113859064190359818646981404399833187964273403410,69453588510943373013025141508791404101977556211028465224257062886009726744611504761163794458611918355,4660951425692861331232374450094225381672838578131663545544141496043379550961343527467431238582733144129119796,15577653234929713199536579652265545,4697654129345215404042099096671710627424475699567353877673127108834294681723862214593872526939291839176484426,69453588567983864284600728646000887615512197740043996627775700929466192649449411587103232323605341777,568963797081648116696541540767335791945083934504494386372473246379351943511172798075142239219501724968595,4697654129345215395891468453423630784170276881015551470246703830933922246357993739510773177064412846267410072,568963797548927891286170038923733315236347645846852849344987321497717668243487619662538884067346255816371,15577732467927930598208705726162618,568963797081648111722762801043530884090086746737779631263309782074507073503996268737860241412397769795259,568963797548923816219449169069850510484008303654931706359483233772532047078144045523559769580054769674070,69453588567981377546690617575806560506241509438817498862643948447006749956993649946045047841992320856,568963797548940112507259919072714775509212911979623710229936581596160685722191318549814864278136696186716,8478221260739914251305006807198171722512679883111538108468826757618930478690478819332522592282598,69453588567981377546883302849303031987688545531058518584306030526874948569173089294809276249364604904,69453588510943375077407292578914727163892620846219700093166948166667658730737625289221777869364111337,568963797548927892280816511743306599547112142140494529545899623092413103124415573448857878092413006882794,568963797548952336712532525576341820895373054678427147166623614327420736890986982040633135039672177764331,38483182627596004589929172087745144074876292910284630840384116879404684329985801074322408445737921201023911831532,591068576128544780360652824746179799851872469325046772539812346765699025580893954577573746595933476146590244617168877,290160055173617902876403694,4697654129345215367372964784740825576412037243284257215526146319610814733462558559631964443253759424780675055,72151925796941501508868749539086065307948877585491814174951925868346650931062843372606732698798077011047634544624,69453588567981377546690617575806560506241509438817498862643948443017362247232195587018015092043261937,4660951429520617020318488023016970753191446564741903636198783299453231587141429099970381876389669751262128114,1408686131614063632028669927988335973134376359485158395263323310904949508884762260016393211657628447944897494627011987401784753760243,127156173620669529763938471877489340032725121345524,4660951425692861367903996410094373841665703765196506130518007071904915655654801689972894157722387635178153973,1047161334600672230397616387899764340562094928905884546760265421507030886215011603977137661944,8478221253777267213504952207775455688538484113536967168767866127693717566436072087305406096975865,184783056765838300692244551509888673786,1600855086957507625270487396411640268302331,38182514079275920025455611495171894326663893632054587765048567274259947368954114525048724345230793550521788639228,254553154962140275082064094658178665165077171461296648552139511885081413546335059906503188150570656535028213885514331880404658175]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4553274465037501290095914186537077958108305079698740016597015803076322993775832004508424171080585920850852969914078518137834194992599381755093394519126542003724839955090948004695516215917220884496646040783814124407104096452703161359821110561644157251203358530995946853401600542310404249497258141771735231239080797808644797152902863934931793712949322928511242393329877140318388228860597573219671486538147393365144551601717838572226719408202020450396662171518165937636719182662750276441589792010172601874522602104661431964749285061265894675213585000042470483031941699925824219125833524921887827415392575780311429745271331490993541876692773172818498206807081223669819112530251645166504232852144397503223324304480948599530707824127468674640334879479098347825518978868201075124389718156743512242671296339918885120683003676889309228624591042903405677779906083708190304173191220654607964010677895197424858134494368165252044692956935633241796294056755749107350871654873206650901043609757393823113215267897536234448152825539765150745546244953017239481886510907903786005735002463701751662127719342886784592148379288475343428538090484458069523330734702507432663205666541882916254573142428658752929430945994084794788579878864665468604976982457083844647152197260699806515997862228885895798192838626288217346153500031310448484681179598010421622380277101547138651785245464290380005963577179737031589284113637188461070944677937517161480722598680053851307506806924030430144646583854930157840947614304410716161943615628496552938207306462259105933334826023500384467337410287475772401232477393000543875898625095982551051684738319790746710293235022407712500492963809813118107759277477386829323924779912281219940251956842018121174620532478098169492568065811925315524575222234634757995118336253187811605543956528419664867592422900875836728698885337087151155826222211297068356604195122062191776823334524707344546333088050596896711046457045364019147619865445688165887070611987802525269528878930336678930470420894146934401010696347875608407677129868070717735177533238157707373282027112517813758622167301798016926095553004143238261356441622981115292892455235550731914008895356095493933338763260242365458071183324239635168848626561278216300129496800359198780312435968468065043646428425477900658928860383679097995216241611553872736244307373242103187596381354381161147392449069817383566816958859047897347896773354294583509650502816503315840315318841271961802377211032305366527990580747042084709815801139141220880742660264302025078988387390125879415756373843131299933285531755058163355121235620545577086866946186318932043838005120558981753825619639502341834228809218646738848862746879047245380046696832413144989617302311563644401490048819596596815838351368604270126232494566076403510769390774249010649105591063530839881448342521388337054580573326338089258691550692951443683441453068627397267669676214009631868292959429275049584201777141586280683772490346533286213206631881972517020976700250069352510495650953910663666483675509282211637004000802830192635530913346013600225636369640767477014318953223749877283950693789)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [126335341539640236102104866420252126510134255797843180235152322000955658555163725625665847]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 312 s12 10240 (Replay.Compact.unpack 312 10240 98030315681142667306543059968278007284348605808081240647702449663587697621263020040672561003680098464222384100832927444658926439765570361356701179611137648697490074809871929827185134782993095902820034924252470442628802220772454833701840336695470293661368666442826620580195177417625711605336111291760741994871855382995674006621883064162058448049641610323450499149848073335184828855628449177189727853132209953372596700634244995926075648655408341376806318071393155656017582435456208895405148597377735657070594120419797093903679009077882410171896480829948048715896376471523439231907266360812225193767763909333662734574028872958533595940302764656193894035309960657543358284382124091816045873099063359975438355493195903164661879573201779869944059581702529884639664040226458432770052786252142204630102528607450217555164035175369899662072171140922602201210318307019224877093243570879977866774927647106377459489124061025832941348729310450092924112519604495257023255441278109153743490774908378409894266806672684998114451550212510943073257728085480474565559371123066486384759576264774694055818057863187363902938332451490373688296316139949312194100437207427790515672030869120849405711700155419512147953246853212122489970861345505043749013588492320437893941765813534790939221102922081917586865873190446138469365257929983818635496508606174921893746768415860692151836283033947287425618998641692778358003380125928426410089934535382800890049472808795276259046710860085750208518479013436388908303746188885352641801730047132745211796433363957826536350032748433817295140109379100026784111120095666658542349876834939828300962268148841555987242453269527315890632836523780901368494872795567002894750504592548779357138837419008189043755320616)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398009417363345999416442419753371979872899683816195751944 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10551
  rw [show get s13 10551 = 32566525367594646634398009417363345999416442419753371979872899683816195751944 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398009417363345999416442419753371979872899683816195751944)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398009417363345999416442419753371979872899683816195751944 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398009417363345999416442419753371979872899683816195751944 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=64 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b38,b49,b56,b60,b61,b62,b63,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b38 b49 b56 b60 b61 b62 b63 b65 b76 b77 b86 b91 b112 b113 b125 b127
