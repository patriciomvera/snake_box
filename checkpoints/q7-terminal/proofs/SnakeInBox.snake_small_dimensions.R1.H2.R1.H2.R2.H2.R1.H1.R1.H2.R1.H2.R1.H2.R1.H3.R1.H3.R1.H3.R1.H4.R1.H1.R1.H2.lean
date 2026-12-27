import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 37934560485379))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)) (.fork (leaf 4227337) (leaf 14844279480323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)) (.fork (leaf 4227341) (leaf 4292877)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43433863553039))) (.fork (.fork (leaf 44535522664463) (leaf 79716807745551)) (.fork (leaf 79716807745545) (leaf 79720029102097))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 46731190542357))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (leaf 48933971894293)))) (.fork (.fork (.fork (leaf 4342037) (leaf 47830836387863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 48934106112023) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 18144022437905)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 54428308889603))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 4210983) (leaf 4260135))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (leaf 95110776053797))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 25841409253391))) (.fork (.fork (leaf 96211495673895) (leaf 96210421866511)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 31339772813353) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 31339638497305))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 67624059232283)))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 35738356244527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254))) (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814693861076803650)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4276549) (leaf 4342085)) (.fork (leaf 4391237) (leaf 47834058006599))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47834057990151))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 4211015) (leaf 4391239)))) (.fork (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4227401) (leaf 4260169))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))) (.fork (.fork (leaf 4309327) (leaf 53331750412361)) (.fork (leaf 44535523123217) (leaf 53331750412305))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750363153) (.fork (leaf 831958574674831012416107118608) (leaf 4227409))) (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4342097) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 53332690018391))) (.fork (.fork (leaf 66528440164439) (leaf 53332287348809)) (.fork (leaf 53332287348761) (leaf 48934106505241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 68725987057749) (leaf 68725987057693))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889394269) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 53332690001951)) (.fork (leaf 866625127531762202371785605150) (leaf 4211039)))) (.fork (.fork (leaf 4292959) (.fork (leaf 53332690051105) (leaf 53332689952801))) (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 67627415068771))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429613) (leaf 906244044492249402425136169006)) (.fork (leaf 4292975) (leaf 4334095)))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 65428660183091) (leaf 68727597867123))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528305913909))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 70926889590901))) (.fork (.fork (leaf 66528440377431) (leaf 69827109511255)) (.fork (leaf 926053502972486242928262037558) (leaf 4276599)))) (.fork (.fork (leaf 4325751) (.fork (leaf 4358519) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (leaf 69827377979483))) (.fork (.fork (leaf 69827377979451) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243728991) (leaf 69827243532351))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70927023808609))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 107211310260227)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4538755) (leaf 4571523))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4538757) (leaf 78624276406403)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 110510650499207))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)) (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 4456847))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 98416693764227))) (.fork (.fork (leaf 117110136283269) (leaf 134704470073493)) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 97318390292525)))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4555181) (leaf 131403384971407)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4571567) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (leaf 101717107974323))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288703145) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551866543))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 117111747289221) (leaf 119311307448517)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 118210990497927) (leaf 119311441666247)) (.fork (leaf 128106595131529) (leaf 128107132035209))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (.fork (leaf 4473289) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 129207314784459))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4538827))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829))) (.fork (.fork (leaf 4587981) (leaf 131405532717199)) (.fork (leaf 1143928535577249675704961974350) (leaf 4407759))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 119311441764563))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 121510733373595) (leaf 121510733455565)) (.fork (leaf 121510330736797) (leaf 140202699579599)))) (.fork (.fork (leaf 4563499) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 132506789404873))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789159081) (leaf 131407411962059))) (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 141303419347177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 134706483716307))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706483601589) (.fork (leaf 1238016210762704572061983342708) (leaf 4588021))) (.fork (.fork (leaf 4497955) (leaf 4465183)) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000991215671))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 98965710602256))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105562780467216) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13691412556) (leaf 16107331696))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (leaf 98966247473176))))) :=
  ⟨⟨⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 1335363))))) :=
  ⟨⟨⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 55 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))))) :=
  ⟨⟨⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 131953475846196) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 13422362691) (leaf 13825065027)) (.fork (leaf 14227767363) (leaf 16107044931))))) :=
  ⟨⟨⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (.fork (leaf 131954818023496) (leaf 113263388508236)) (.fork (leaf 131955086458956) (leaf 131955220676686)))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3530891)))) (.fork (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (leaf 19932512272))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543125008) (.fork (leaf 25301221392) (leaf 30133059600))) (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 2433171) (leaf 2629779)))) (.fork (.fork (.fork (leaf 3088531) (leaf 3580051)) (.fork (leaf 3678355) (leaf 4071571))) (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 20737884184))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22482714648))) (.fork (.fork (leaf 23690674200) (leaf 25301286936)) (.fork (leaf 25569722392) (leaf 26911899672)))) (.fork (.fork (leaf 28925165592) (.fork (leaf 30133125144) (leaf 30938431512))) (.fork (.fork (leaf 33354350616) (leaf 34293874712)) (.fork (leaf 2236451) (leaf 2301987))))) :=
  ⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩,⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331)))) (.fork (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 3285027) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 19932758062)) (.fork (leaf 20738064430) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 18322194484))))) :=
  ⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859065396) (.fork (leaf 19932807220) (leaf 20335460404))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (leaf 25301516340)))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 18322292800)) (.fork (leaf 18859163712) (leaf 19932905536))))) :=
  ⟨⟨⟨(endpointC h 25 0 11 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 23691001920))) (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 26912227392) (leaf 28925493312)))) (.fork (.fork (leaf 29328146496) (.fork (leaf 29462364224) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 2236483))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (.fork (leaf 2793539) (leaf 2891843)) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3530947) (leaf 3579971)) (.fork (leaf 3678275) (leaf 3678403))))) :=
  ⟨⟨⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 21543583816)))) (.fork (.fork (leaf 22080454728) (.fork (leaf 25301680200) (leaf 26912292936))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 18322391116))))) :=
  ⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 35 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933003852) (.fork (leaf 21543616588) (leaf 25301712972))) (.fork (.fork (leaf 26912325708) (leaf 30133551180)) (.fork (leaf 33354776652) (leaf 19933020238)))) (.fork (.fork (.fork (leaf 21543632974) (leaf 25301729358)) (.fork (leaf 30133567566) (leaf 30938873934))) (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132))))) :=
  ⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080553044) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20201734256) (leaf 20738605168))))) :=
  ⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 21 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22483435632))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 30133846128))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 31476023408) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)) (.fork (leaf 4227341) (leaf 4292877)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43433863553039))) (.fork (.fork (leaf 44535522664463) (leaf 79716807745551)) (.fork (leaf 79716807745545) (leaf 79720029102097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (leaf 48933971894293)))) (.fork (.fork (.fork (leaf 4342037) (leaf 47830836387863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 48934106112023) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 18144022437905)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 54428308889603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (leaf 95110776053797)))))) (.fork (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 25841409253391))) (.fork (.fork (leaf 96211495673895) (leaf 96210421866511)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 31339772813353) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 67624059232283)))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254))) (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814693861076803650)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4276549) (leaf 4342085)) (.fork (leaf 4391237) (leaf 47834058006599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47834057990151))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 4211015) (leaf 4391239)))) (.fork (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))) (.fork (.fork (leaf 4309327) (leaf 53331750412361)) (.fork (leaf 44535523123217) (leaf 53331750412305)))))) (.fork (.fork (.fork (.fork (leaf 53331750363153) (.fork (leaf 831958574674831012416107118608) (leaf 4227409))) (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4342097) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 53332690018391))) (.fork (.fork (leaf 66528440164439) (leaf 53332287348809)) (.fork (leaf 53332287348761) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 68725987057749) (leaf 68725987057693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889394269) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 53332690001951)) (.fork (leaf 866625127531762202371785605150) (leaf 4211039)))) (.fork (.fork (leaf 4292959) (.fork (leaf 53332690051105) (leaf 53332689952801))) (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429613) (leaf 906244044492249402425136169006)) (.fork (leaf 4292975) (leaf 4334095)))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 65428660183091) (leaf 68727597867123))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528305913909)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 70926889590901))) (.fork (.fork (leaf 66528440377431) (leaf 69827109511255)) (.fork (leaf 926053502972486242928262037558) (leaf 4276599)))) (.fork (.fork (leaf 4325751) (.fork (leaf 4358519) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (leaf 69827377979483))) (.fork (.fork (leaf 69827377979451) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619)))))) (.fork (.fork (.fork (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243728991) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70927023808609))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 107211310260227)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4538755) (leaf 4571523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4538757) (leaf 78624276406403)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 110510650499207))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)) (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568))))) (.fork (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 98416693764227))) (.fork (.fork (leaf 117110136283269) (leaf 134704470073493)) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 97318390292525)))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4555181) (leaf 131403384971407)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4571567) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (leaf 101717107974323))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288703145) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551866543))))) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 117111747289221) (leaf 119311307448517)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 118210990497927) (leaf 119311441666247)) (.fork (leaf 128106595131529) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (.fork (leaf 4473289) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 129207314784459))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4538827)))))) (.fork (.fork (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829))) (.fork (.fork (leaf 4587981) (leaf 131405532717199)) (.fork (leaf 1143928535577249675704961974350) (leaf 4407759))))) (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 119311441764563))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 121510733373595) (leaf 121510733455565)) (.fork (leaf 121510330736797) (leaf 140202699579599)))) (.fork (.fork (leaf 4563499) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789159081) (leaf 131407411962059))) (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 134706483716307))))) (.fork (.fork (.fork (leaf 134706483601589) (.fork (leaf 1238016210762704572061983342708) (leaf 4588021))) (.fork (.fork (leaf 4497955) (leaf 4465183)) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000991215671))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 105562780467216) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13691412556) (leaf 16107331696))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (leaf 98966247473176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 1335363))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 131953475846196) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 13422362691) (leaf 13825065027)) (.fork (leaf 14227767363) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (.fork (leaf 131954818023496) (leaf 113263388508236)) (.fork (leaf 131955086458956) (leaf 131955220676686)))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2629643) (leaf 2629771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3530891)))) (.fork (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 21543125008) (.fork (leaf 25301221392) (leaf 30133059600))) (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 2433171) (leaf 2629779)))) (.fork (.fork (.fork (leaf 3088531) (leaf 3580051)) (.fork (leaf 3678355) (leaf 4071571))) (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 20737884184)))))) (.fork (.fork (.fork (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22482714648))) (.fork (.fork (leaf 23690674200) (leaf 25301286936)) (.fork (leaf 25569722392) (leaf 26911899672)))) (.fork (.fork (leaf 28925165592) (.fork (leaf 30133125144) (leaf 30938431512))) (.fork (.fork (leaf 33354350616) (leaf 34293874712)) (.fork (leaf 2236451) (leaf 2301987))))) (.fork (.fork (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331)))) (.fork (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 3285027) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 19932758062)) (.fork (leaf 20738064430) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 18859065396) (.fork (leaf 19932807220) (leaf 20335460404))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (leaf 25301516340)))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 18322292800)) (.fork (leaf 18859163712) (leaf 19932905536)))))) (.fork (.fork (.fork (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 23691001920))) (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 26912227392) (leaf 28925493312)))) (.fork (.fork (leaf 29328146496) (.fork (leaf 29462364224) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 2236483))))) (.fork (.fork (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (.fork (leaf 2793539) (leaf 2891843)) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3530947) (leaf 3579971)) (.fork (leaf 3678275) (leaf 3678403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 21543583816)))) (.fork (.fork (leaf 22080454728) (.fork (leaf 25301680200) (leaf 26912292936))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 18322391116))))) (.fork (.fork (.fork (leaf 19933003852) (.fork (leaf 21543616588) (leaf 25301712972))) (.fork (.fork (leaf 26912325708) (leaf 30133551180)) (.fork (leaf 33354776652) (leaf 19933020238)))) (.fork (.fork (.fork (leaf 21543632974) (leaf 25301729358)) (.fork (leaf 30133567566) (leaf 30938873934))) (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132)))))) (.fork (.fork (.fork (.fork (leaf 22080553044) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20201734256) (leaf 20738605168))))) (.fork (.fork (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22483435632))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 30133846128))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 31476023408) (leaf 33355071600)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [186104251986542214890497141950568992778,204715715923834479875035254791665913870,22717804197570936019325552790081552,43567507215594198805125342282715158,42512821916204311943080085215842327,180786690887057399296261342489443831833,252573765106100831984798803976665862172,180786690887057399296261375476134842398,4536095224758256227553485590559,32886730854116157514563312765433374896712696565795,2177945403340812686520137377560824216293412,43567269502090665129625028923592743,252573765581478272060221599536183152681,196739373710084838569004015051107209262,180786691055417244786286724495748370480,140940972081,145237708850,35569088025425112076343,42269670743487100654289191162679353,139865002044,42918648374063510722972253082226752,159516447083345077272912675471578501185,26854801702185222375792807223038020,1393966071032206892330924618769496099524678,2341300881777161219535163002824500014649445,212692057929625910616795628322530791541,329668097554835392535778668967513034870,25962752021863400093065534578921596,186104252075675106644611919399380095102,24016036828635119678110564402598017,265862232723678548598829126245079847043,25962722379003041012121119165550766,186104252075671479867369263687937560760,43162096766047774152942870219264185,2341300877964058310528334680080217579884748,43242750948432238402841872903016654,285803329997958015855437189731939979490,30830530399284353119650688324735204,252567355894381476621443718037472710886,3149471794041146863022618120423,3038615125215753267580192490672366724572018638422547311195061850063841462242808040,2860758473496924537864755124332486384974103874846652907653085016510114437361078505,25962722349988821341376621411569902,265862395022569459364472591800288678128,2700651025758472944734267859712008238141682,32454242362093741088905258800255221,2911758290802637286683556647158,2341300877963929563555027474510490168103159,22717804197572706780649241734025464,25962752089568706389893164498194682,25962682735907564155164629111148796,37321971159045143031472553543995646,297767761025218770251015761027040022785,1038996776174933951199269478240845802627942920875644100439817994483578359773197110246005575939,149533593860,140939268357,32453915510862602248077773164220679,42594189297145527381072347183255817,35374632025900666463176820036079883,24015016763624158979734246875468046,127618220568187833417452039377167061265,329669314529129430118844100839923421459,4127987098110112980580315984267566848520290587027423240500908815892715728140538132,329669314529127012267078770800868200725,291386100670714598491164950,44542568424457712653901311507501336,160191122265759653997735013575931203868,212692057454248473050364196373801210142,1312285673601271479247810171397950893986080,41945152189828673927506035142103329,38133366589275718217158620500136227,1393966066326093581734714407189207264792876,30830976061325863755319076650914095,3268289863133308068728265838896,329668097554835392831448998308226797874,40242826342711010456606833787801908,914780033428878536263248119037070944768310,218009618434841479800169116966624727352,4068701548420607088523447639943118639699416354878615271712706532880664205764890939,305741993383089884747231710163694391613,3941850149484205748954369036621,3704068939758483449699226030415,10750097204917298739114990341464076493489705302,40242836246231324739578647056716125,249905249059177049409469909313230999903,1644360053834124834132871930343378427253091,297767842768886324675532517439380132197,30506011845625926320801133582651767,24015571422417713554258430401974661,329669314667782341886543331485206188423,234326218075001363492988574409432273033921731930938485357731053272560206156170,171476334573531860769539999293702771084,15603949494671905190964016970213203221588651931362320175904459959280602323878844404149,380176407275923842260080016913644009504578146004177334,8511412701561444708653455560257959726320650260413362312817152387419339797187237304220766030991830,4734354587784500026420398068612433156203539330481395300466148319943154026646225880759035306485089761990119935]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 52908420008802322214122989705595551009190441997079050061244964831265617469140066808191086837037745792482798615447897611156944956526269893924316209287120187993938971676667579234408613368873991008576118577593146615992486530432166892473692673771207739963121755813218161744686739815104860066054887503803378862459133545480024804121843041648430184684990869362415080044213818862291333845721868320215932175153085780323900111304599849135564491794499500046816275212607149936065722511439982305964023033360284867915048261592534048058007394595148928354688431636982773780085245188680178812847429989551315733861945855662859544741265276585734078143439625635831037017161009184350681996555622555809474347965825639001645813330832310994647551016326258420809080070422480086519139698179783300272064196845176558457953080770447933794707059571719333597552280682652804547818567454168413988321962176688943550639209478163873154823563590085682720611340812471266835353972433123519130779299712233262223707155309135777248209887715026357730779514694511289642289605015757880578294958192064001935069242458947254620493743484121074064167382828685399686243319480111337342983394005604306041250482169000483722077235074678986368170671253677654321129998888190189710235276178867203731996587181032068830343482231750257301729351635374446487828792932397462084712889188817742424684809197372425128317469409808214906901492021907453197309426445156434924039785855186309729038574968457621158796228237317459546118616450334977493197639593898975372307025518018091139148587981749176240598113130148967231610464652745208166601184676637094797092510950521019258317289787916771704818222465728702932822445594977565812665940399462425416580525241672050974086530365791006665551066555736429054903182028930698464304481462168170399226510006953432643799207404071130313239222894034052010834393350383682395574724598570084038370886409331591914548769844879821111187769205933615892720850453236506450023237888306021520930663209402328913317774087338636706706020585230471646214338008618829760050742999538256418819458915980029939752405374945108168061425253702078922000457470056055241417770552280539521133707617836198563278002856405641923135714473706798589368518099339980696370422237771779397053259739566763469636636493462175292052587713527686218209564384254574434247041412910013273013050864546328654339636897934570928428562250938038165191842492826048163404974914621315060502503346956039024482812821191170071338775370389323047882954495084389133394850980664653737900260828048470538987032791890035642558885398688932795060818723310129352471081829903170249240600447981699656358661935690686345636335984376380811408377001825657581702795865619438667806737551852984680518745401184449342196103618993163524079183152836528018601676411159695420243774598835123717096760736230550159374584467161580825250036238081811085814376552725367098295244324530334859796363445406503315367737711456426844468966832588600199963897883903906318869508992956762857041897673688346895318948799637678402602519541545818300098655200280145036916624714199395722222703109498818152336379204545357451624175408119321285730645828074576797157066511477032784197954239855506388351089880649516450139375811821797726398671204070506890432891342840799389331430066808303670500029344120862965558912870353804986423893973588113969165195666991286660421445618774)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [289791419692923541869961864077247124032,15482503021701653592158189048911863990539504040003074923072625505194058355033650598467,32453915510862602248077773164024389,41864280006663542030578308029223498,42513317113980395484144620070376011,42837340469862738669863241236419149,43486615319706200879726026239840846,4061290857359729905561171430269098326732099142989484772791551232021730223222723153,45110475893359959425771834543510098,45434994447018386152554990564086355,138791064148,138790802005,138791588438,138791850583,138792637016,41944676733798531495709248820712025,41944914447302065171209562179834458,139867361883,139865526877,42269195287456958222492404841288286,145239020127,145238626912,145238757985,4009415998731101196466579295618670430878542122729807302924504249868612683389244002,146312434277,140937826918,140938351207,140939399784,140940907113,42593713841115384949275560861864554,142012093035,142013141612,142013338221,142013403758,42918232394773811676058716882440815,143087669872,143085310577,143087145586,143086883443,143085048436,143085179510,143086752375,144159052408,144159969913,144158790266,144159576699,147385389692,147386438269,147386045054,147383947904,148457951873,148461097602,149531693699,149533659781,150607008390,150605435527,150606418568,150605369993,4157629872954865926608750156429790952930727703101827224895009957398741489328362122,42269848960903835281478738002481803,43243404621879115461828206064210572,42513000181990477314493308056507021,44217594224227918884573400583508622,44542112777886345611356556604084879,45191149885203199064922868645237392,19148456740462739700920832449974929,45110416416619516040888584421905042,44217990394058842542234905365320339,25963197756440607443559670334100116,37159692081219635016118158491751061,30830976061325863755319075576124054,2931508511770125558515583160983,2931520601028285667213412930200,37322020676646271670718814619046553,32291636424574613711617968346075802,3169281252668872081673844429467,4437086614293784211702045217437,4437010451524426632295009489566,4437086614293820249297304687263,30830500683885788332523516058833568,3723878398533908730527935632033,3723878398533872701730916668066,3723878398533908756916214698659,3723869935610413541557664486052,3763492480381300689683561190053,3723878398533908756920510714534,3624840776211147409582806471335,3327718237245794467389037351592,216680227991626147812073671582868935337,4516285764802221305012859179690,4516285765982939033117443494571,4516285765982939033116906623660,3307908780684068547398021354157,3307889435804919377075756274350,3307908780684086572792720855727,3466384448673483194015612342960,2733473164185317259833700913841,3723878398533908756920509665970,2931567749578026538715247284915,2931509719957967308410813944500,3248480404358026903089242706613,3248480404358026903088705835702,3882421773158038008253802222263,3882421773158038008253802287800,4516285765982939033117445460666,4516266421989107470946063880891,215350837716757361802056456785755214524,215350837716757361802056450171237143229,4952064843050818288247933375167,3882421773158037992859834127040,4437086614293820240499064181441,4437086614293820249297305211586,4437086614293820249295157203651,3169281252668908119269104423620,3149471793893482829642153792197,2931567749577900431328611144390,2931567749578026538715785073351,2931567749578026538715784155848,2931567748397308810611199840969,3248480404358026903089244672714,3248461060364195340917863092939,3248480404357900795702069695180,24014927634359034497631122274652877,3169272794910591342927906902734,329669314667782337311174340452933964495,36348603640773628055414814773613264,25962722379003041012127721604518609,170161873330821970426600879783838782162,36348613619248818930118715507741395,1038990808296074793536798774445551724404376252491687099850023460021888851632125615921099641556,1039004734803866408923897745480564284999374680917352526493580389462738896166983547893090390742,4549711394572603867728902718383357571207631576,26611551472501989533895802172478175,35374939035030261663501614721929953,3114405128405215571334709015980356638424259097627136955107,3211666669366701461346791100682493295813825255,4242450562759657111378152362174568001466306203283219845870,354244615838900883189965544579389297392,30506011848043778176203183173145329,36997412994932974555177245632369394,684519688769783597611335250345600812914732148486398072219345562910010564885662657846307820480,265862476172014914599450145013847561172,28559851377683448706738262461387733,30506011845625926320801142173078486,353584789282056866021444330250694628312,36347989618887365047954577283879904,10544766670267242386942714080437423178983288814222006817761,1312262408297648055287418610448356491400163,273045938921432743866570194375540789973069215559086717877621635465111485430090289772794852,1481023850745019859579198114395175669470181,108163253709872121097190598311940256327146248868839,1047163324500679628288208043732050998054299652052478722762493911082032008674715634878027764712,36347989610424589072672802137445353,30830976061325863755319075576910827,7239232804119049745371730425634590856876680098575943128531986326590452,37484418632984506334753979539854325,36997412993724048735567014506140663,36997244631460116396829827500610552,305740289611161949215212099532488086522,329669314667782341886561352488838501371,212690516020761455292052988652118086652,1341079759840499971006083916684386130050996685400183805,5051104882929962842451007738879]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1385375257739624410847508078365357981136089952724183288645785016230062332726572100671437866069844719223162427794933856956791422456706438808563051189487481864791915272228025853128820529352778762482744957392001682618473881598927558092820621668728005131738583780755854081589204710614303074143104220627979905797354952132081231745489271074588583886606153882182036341490251861022424062894760594117985772122908286013915751983010887929774291474703028679564193846196657230925048476536023161940555842927258806387578961804919976166603436533271268497319818468665672289854563005340671703854482250249226277195379930651287585490052033528546559612321659568640928339074939604801030695796613327057177337067809775580013074916299861684108790755852299039139148471500160490286765881965405851579003007937312953701092535909246811572279587602131163441675210009235672155740784080222466057097251251175865492946170047310463477951278869237809596406953468553105578207261948136272905725220843670370130210575791331207259974760890476677715743706031720004917572309119166550768079352773026501654291988565297571855347965013158599923823394674001859437466585783271470164291196557688579226835999323101166395114625225084164165290891269498769910482528806950624922715146197624860454409112527967760328185319039158719141383557606249126019902670070798921678617604849574417759240037120341354859738378719635442728546635731948595021915456624050405093319933800005635773946609140585571848321169581984609284463301879128741737729307366557078118539021859884257188513445674661015669590550544460227691246775524741343505983956433156107392623512357229572197250005312176831033565139505636215727741681414073330019771159286586454824478295315070183959634695103009574144438697320786816568096488410272216901191035318517247056696390200594253538367253842423926585571590780848122272583414639622254753241593847002223965044434583182630806308582961857369628906560495355012769834497677002676122884679430069420320886832596888816351157571146198270354830183942219899280540317692076323611910705518430347632796630253748999202425536671900479349086109588607993463586614947883992325753584629797862888980248093320464852192499758695167615142586822946472251187428928022756491568633511614726431616941182877215347052096764294310502499526395744549351908150741258715553611623266855026593832064495833540856594051522845815950699045803821178475814227609494892609160240905696503832495445429641489312679493823350255507152912723076897324211024557336797631105249839980255529534237525025675881341235352083910815302284872844322462894475367939363789435946695760862837612734335961716901722345846841831057752345407756129980139705280252920317159053885124123947936118274931368201248426927537484743428323814981394111880751446343858982025767264155757488083450102442864741173955479993512416646748896292305794633442884892377617627239395864058239196617598311126023882080178385904944452129239914180046885562276937320308786362049773828475488542688287935010154606486646548047160512110121167942785242606086938889425506969957748463220896082916685835780386676032314855133578266751417074209557971567758844119824281098455235763192972593704654112531237071547215217593262053541493851701220909658832847740402683275304065653971828116503048718366617227105262711729429693292502548941590004868801053244718681243815165560744523577003120441376728958500271257094618599408614305871756294454087357451200651772987037620713510137195098058204018770379361203688926239432757416047128077894877742587114252853678661292810386680885857443678201420664583767592)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2700651025758472939899007879572004011414534,33330803090995207991524681930608006588509425727427577784731545424463147630816916706311,36348613544293942338457013966607383,36348613619248818930129712503493659,34059303925579856393119480145666826178500328292072130105200975078115236737768869893149,1677031144686099795064038543006562897466399,25962752094399687139712835882325025,28559851265248772599960081387230245,265862475865002155865607695309296112678,233962301564951795799709984695933473836,32453905642403350847595833979311149,24014927625896553688260121381278766,4728248039213607473803321072649480717419746351,265862476172013705378482625205320029232,180786690887019922300633359198328099890,36348613619248819020188510105637939,2177944740024889011115678203638620816970804,305741587804222453913786439643521487925,273045938965896906133699613418192048216405372397755288492404578487035794409331454905717816,233962301564917944548577176378059789369,45191318289781158529746954191279163,2901980534962489597410538748409165874566204,4516285765835455165716335203390,108163253709872121097190618865302575331717933470786,2931530272730134617810258924613,40242836246231619401088478442165336,2931567750906282192812317611097,233962301564917945138872986736766784602,329669314667782341886561350289278375160,126832664753779946226959889630623273844897708187489935517720113880020596360567899761513754,43163374320168316665386566115464475,1595459959802725429652189596414422045134519129371415837,3248480404358008888690196354335,397739251164516792961963299,19148842992262549350840910433326372,2814859607507293618933214021940750292456744,8438462950027488275032746026439978,1030085803425866628615685379373,233962301535207383458027994200604153135,52093929536524157818163,138253991962742876746046859520825103669,1039004735350330965901789248488284420235311611709051493301386067060936695169298984064309826870,19148843016445345784024781799429433,69725893348762082740029243653141808361448190567877659315867422608442851776502957685858234843276809530,354245183993966258135752028319805183292,289791500535351403848500148974770361662,2814898825899734948486219871193763530478911,26449272401930184010181749831210304,180791640716103037802978328794078909762,26611551483382321910427464744834371,285803329829580036330057194135986017605,269415772397458143863466829732639541073837354066744647,186104251986539796595883853344057595209,37484418636611283793597867063973194,204715715923878005484186006542571312459,36997502145959059028320866741261645,329668097554835392536229035534836045135,5138008103359483716415867238547916487259439563311862490913155491345402458342376798185354315608435328460887378,24015403000916416018380011912566099,30506011845625926572996116450415957,31804799165710647363615147497198935,24015571384941013092152927922165081,30506011845625926320801134388352346,30506011845625926320801133582128475,2901971893925831704530549098773975979365724,354244615769565360657607717522465985886,5138008103359483716415867238547916487259439563311862490913155491390003948739438044468425752189760848491812191,24016086405474498940258565040117089,126832664753779946226959889630623273844897708187489935517720113894528296743961984766154082,539746387497260025930386816404320520631783422925687570998591853927,5138008103359483716415867238547916487259439563311862490913155491390003954720964025494501813253027728478803304,1287202962679106736687261877917840783126101621098419563,24015571422416532836517127920325998,1377018814961397298710094143134070100016189727008232815,11280538132163766671033091220603819863560642821651993859441,30506011848043778176200975827375474,24014927625896258540359344638301556,180786690570086717552731123186665788789,4437085412451604391172205090167,24015016763624011405781651561878907,252563705030939839788697532302248220028,329669314667782341887047811617607128445,24989711416483701102559725712348543,2700651025758472939898860269590617316038016,24015403004542750683297541253535106,329669314667782337606862684192157209987,354245183993957794326849152608494523781,180789044280397931634582743388680099207,25962722379003041012121123461010824,24014897915335315691232747059418506,24014917721167018437698118224188811,348267877318712142683245419468543038861,11280538133259982205459231384879482356524236259778277807502,305741993452420571576293064305409398162,30506011840789780536655427723367828,354245183993957793293813470082250151318,5138008103359483716415867238547916487259439563311862490913155491345402458343188134194462709929957415805097368,180786691055417244786286724494137726361,5449923915134133511259136097291918762211015029057388964463903052891787638205219945895421453966424889888970142,359053624936848659371365793,41468604950067456087462,455767690506018993347859881,2703702151933648721566110946730,24015403004542750683273349849847211,5810288147196029972334507090969635514151530196579012513831028620826031,2931567749135250637747737105841,627198254804624477101546293768056211823662056068342589222797301178735287543263221672587601699960998958515,5110308364664699418077940553140,3723874771756449886640411514294,1000039293707990480111427778669802285903482256560459889875475489929552084297325288827717400780768632851503945217896733400527887541844382679406016,22068687851210498055109441380160962,30506011845625926320768148233295299,2986071227425027306325491709630436247378749174421160201891460416535049154017386944363039114207349756467445821411187332554,2700651025758472910881983727260947663197643,233962301564951795799818071074105234898,223319390613647755483963414978244154835,364510647879031653604185999710746612228851217580708032456047397164691262190324095617560911805451046339766351422395862,35537218121318102841946314344469976,30506011845625926320820924791428582,2931588303825807262225699214824,40242836246231619959596413208761834,249905249039367588420165059879319672299,1916619174420104949668499079423309298800109,1125555034958903081459006427133241683011721240740107759,22124778550444591446594293426587290517248579058,8511596049720286921967570325020816951248768835217285194449001778430486165503376884777170679993843,36348613544294975410161736666748405,2901971893276794588750624522022908462208502,11419370053895514066152933494851187809124259321,26286993318060046896767398479762938,126829932653329442570410006646185513232956085509239147930911066897203228958999708974749179,180786690877146625427060645504041391612,204715715923878001794837172006498735613,2901971892952276043554826052449351789286910,297767761134168374040505750267288229375]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1037743482865966403645028398894216203625807518420334693701682696245487946906535983822097101351531483653325536769379511497541285121329758461522180214597293526879572286093858495210086015123955499013495202068860068752323154421179054601426190122186029625151485352077675047388710508777685004893700097364291570131504520357840629619111727999774793908359522773268987405826668711718240344796877063464294876778359783443332121128614639705009137781958597155635339411955931826595446451966775594881010430673195841052909606586015329536048708660997434416532507325001173180243206487853799553969428801224575749348584242476372595129519619611549463509230900467040050944895692956042242287058887728014073592580544969045309723885223403381378939382535673770045959238378529208687469093851077784541791609925853655595090673107047604910762419921427186293356690241490031727018161059304106506542543550852509747587320817921089579218272213034884445074745942235193442497339822308985065780855886792137760557832797172706575562083159321182418896129716729423552934676035320754494392467866635699068614129176301059335420075563118039642779970533193472671326801531405317472330218692744947457242467808924858799929185989968213351439168230962140004019187874288259580853677731205648369568676382432526870275823713369333474418001943149312018227389059896436179430646247497459613960688623434959461897205439189332204053630091653876773841294872662296293079872925040776656988102461524349268421233461149767094588497318617213978356218536209843393640854306839732765768603128568718532212598247885494753394139328872100061514331907372504883552279345129208988406429582656344178944713153758571999343177653486295744838705255129986631033325395625647564346702936327490552831276384333855175055199273435480763703961468076452200926324113474059615050709275785775365411992133054608087611427805097157118298507038278301888270715418256896707561405984477497911773471772518689167494623771739170308328919827179614834189785474011271698382726856921261358402208232522882392293492522179871709901947419354616828334827774831329588240789676873041450333021855334844294169318529716592527011425160876511203529862961512906574752137440341787961395407799083504331835247229234883907910412513492387283350377210866079961386630463885809367979146955529436045756715791965217739265324764761641087174083463074159448382216953022985421356252619730899299813638881578593176273785035677819473396616635665411554512348732565579012486559013291699068378315064004181563785372236156819251559743568171955992952778961136225751374326096380930738238563990048328094933331079657810304976755199699412624602184649956331098251550124630982558455164395107070148276213738335211191493380471095951692223136762656027271621388922327532507476657674922908947534354515241633958518516104501512901874748450211819126349026910099498753855279438869288536326569109843937502547012630542177740157128687792914669022931404325559646389403063493125831702408294996192386026021458966528477757689972168629767401639543839940242525166231161983534881546399949492995237367540323579916263184866939727007327721187411673415236023070476332280559770702402146403867264779349385422899489792848413083584975362865455299534049533252288615492418491353290824938170704188726444783714747420871253280244456103617446360935606735733767055996983986199023015595279078549168019673901463556712298587562377670206326618935089687974911123141466104054025652)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2901971893439053865579837921443282954589773,24015403025095670316473141196265039,30506011840789780536695022758958672,24014927624687332720740317417150034,24015571418791378817263514471896659,3169277634155644630609611986516,329668097535028352350492895297073059413,2896650335486922270927977336381814061733463,25962722379007763540757770020623961,1595459957349382108992000183049648198050710214917854810,25962722349988821341376621411341917,3169277630613869768457377846879,265865153450081387399248813215248291426,265862475835275876673440246468148991588,30505942510100885079679265815664229,354244615838900884223001227105633670758,285803573386873259675482277098955413100,35537218121317955232211248051066478,28559851265248772599962280142050928,126832664753798944471055050186887541916940695636185160197566509576479453663689404940654196,297767842768886324823232579614715319934,305741587804222453913786512211288921727,343610791803286033674377261040223229569,8440646110385587357759043421182359891527565604863412775652896428140865603860786068296804455266073374961538690,303082807254484881893733984622384092803,37159692092101738334143883918808708,23853123972658047252902510973785733,26286993318060046896774012997834374,5138008103359483716415867238547916487259439563311862490913155491390003948739438044468425752153732051472848519,5138008103359483716415867238547916487259439563311862490913155491390003948739438044462380385185895957217253000,5138008103359483716415867238547916487259439563311862490913155490854677166306209804254836310522855334946641545,5138008103359483716415867238547916487259439563311862490913155491390003946745596050791051942834050258071295626,36348613619248818930112118437975691,5397655544949697129464526444172,5437269626206829298261298419341,5159816296010221388152397010574,22068687852418981315028874801878672,265862395022568250143505071975924012689,28559851265248772599960081120138898,28559851261621995051026607250609811,3248480405686318590380841637524,126831632733194697986058257872105031767005811976180795465099728978323445949107900542916245,3723874771756197669658719721110,13247584645229733836846057142770467518093039256,5138008103359483716415867238547916487259439563311862490913155491256199477548903382351490623475972391770887833,627198254804624477101546293768056211823662056068342589222797301195068841398857183161911668109114374985370,26611719832346299201820073306658459,204715715923878000761675388690687989404,22068687872975737888951016173573789,1377018814961397311337922372282001047773227418799969950,11280538132163766671033091220603794473461703446645128140447,1377018815095212671564847581162046185396555404418619040,44495928696170856152854736292815748563092189646082523493169848286705476341592296828315540991876348414751143990945,163706025371154781616953599482190788302644208735907,2285681195501363523999984967275983500336480613552163284048253559888298080712141890040780822180,48552154674371923908263,43829788191502278694568,55635704398676391728809,330041766593454182076880554,41863646123334841000422768004667051,42512683230651694453989080045819564,4728297049179121278206568344148675895746467501,16772077008469367557939073700137227937635112622,107872386159347065404812297706829627713147262336835170689193647,108524213413721982187621044777635611778373124200120,5278814491212348181706250032825,269067353074624947143466899939051269065683108625866366886702288542420684480632708815689402,24096740695467087333124574486206142,388070205934956382462777025,26611551472500956498200064340235970,30506011840789337598651277476894404,5279133646005376947520297604807,5138008103359483716415867238547916487259439563311862490913155491390003946745596050791051942761970672995505867,696981374021534851088436015905430244169438,2901971893439123215611988925883110001841890,25962752021863399894898354881599290,25962752089563983933311912147687245,25962722379007763540733579691071318,8511596049720590567731692330792328237931232209125381208390783151582996868093790783984400903280586,1110983119115099470177084215388077853447024809810571007183530071078247755240026194862390255742276836890572,8511596049720833356891724144011768954845025142492062803627426659793559900447193697712873165395917,1053713460474265207640304190184732580617089451913910240,1039013189662965319491255415854068671871322283871385700962608282610695047858045386065442871267,8043506418802142182666729138110498995158386073988648507373,8511596049720833327236283435043828099583860504284604232492069680383979500028899584044189333166075,126048834611672275612690579423959571660518319028446271815807689794423370351730692947243162740709234684,8511596049720590567747976697795989195864917039246410615548633940980181282673921643216111581370365,8511596058175996227584395601498953123007260816475988258208530895601849775414618531076120428779518,8511596049721319157521741388822420472703452125353279240785870777575007697509697398901088953931775]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20573223289638485693469356068984482493748878798537697723952830793932342601971261544691069733811840852434512950500623464045427989806319264814463283221541683304613513218138674416270957741823601702514728941050057756271768025484239619547514615538521522987438967983008505836296712067595233329625588309236803920341780923475107264244656406755865926976874492295394686188178789641832771951231738973515139200008198753956662555830274603734012528016350528198543248743088385182140036656816973367788575073700487841799969311403898144301979528236099178067730161640111155754557798656736978456066213054798278856477537932707865330858866541611253366068034551537453120784199834842911143391991335824429998855992426432293879913343107327114711852659860843642837431121830185049388672749908794887068642830555927989448788150620165124797983132911458808253210227012701609374208098292717368168767650995890546236003334363992791255534360647706673589769336243942478218834099449951627844220737951980131982623085331157699138444700312086541492005060946313036093607540940036805000865330718638014316491602411055023271129879745843012785468176944251922439471344552230863563644632430491257662163853455237137547132206488255037143506402723355526259570996462380272147483699049161049943729135968659309462326734023536818393099922011533915836824268486574934316116778706590710002601664189776247071250286210754531426868195173828260071746984504322141417706969781923623975678973251867628063602959812725733593113619229206911022575537795843069918646332208290430437478354057368748916756560305211985469716201888565566196014636753288386784766457071678777824242464035467634713065679482183580089806154869084694798780693955418410822136284762118451767181924327777931936140947490095325583212189628321790910493605903015837155847733947238276482567393640628268337131897218376650892700197411178471698760520914603865538959092735818376065226933093755204851966795683702224576310909063452801115385896330683200450506940777285646494567108936022865172261529765437175289237694885481584942104333277195028768414644448777036216390770250539817558796337469495149148854631034769256863061177756122209245887476038787865019441025148160697115251997376323430992571732622053015556585956967302714152631610510763005377217539980142514056074985692729546220960884379633158327711145603805445638015567299958643869861687731927746348612654980984872379819149194922669826332537648284615182935138165475683867043309981226891323455466542116543831960065256752484475053681476651511020400117674721816860047641300851958792540322451966309497175734987917215666659919659136646149353205539295216869518331182232920482519540674350361491159641438917757170285738569218971743180166092726159470843903573325569807583506417013232858252033417558363607936569456279381020940813031166745033304993283279575469978734379872638748775301869187948407537035471035707755652934111709652941235987509595188558666651119706391766960348761457214078141188488694598567911727479059708266642922563700863868777134762488923455174064211464375226262353928188098584427632805814401280749074875008379370868444814508490504038190007965600626036581716650538618548498373335379997566548182183631942164135283388)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8511596049721319113030439246323345370409437320561311369429838849705429664945277820739953212102656,1039013190695408392085028790352893262504949397261727869090642750388830951526711855258630461441,8511596058175996227562683480312292968413096096432676605370058075673463459395138097594038822737922,8511596058175996227578967847315953926346780926553706012527908865070647873975268956825749500827651,8511596049720590523267530063662909195279973965789224592735109039977020276942078524945759121545220,8511596049721197651778606489524984593264292685545497116246045078090973107865081575555361851676679,8511596055192056883228994357660358574104779588151990882396820089948225631682282264565075859838984,8511596055192056794300669823401520488802263101479677651085471866736272449378857746487792296368137,1039013189662965319491255415854067868206140725145414156111693692554154211253349887029524142090,1039013190452515495007123150595903655807685085722606139976976502263566198026336768085603751947,8511596049720104826401698786642233301368801684694613329927425128063510070375247494937237379979276,8511596052208117331372359949156808760609599927618501884965089419956310095428838931123579333482509,1110983392654980002994067326110626109672838989427178607521315162025420104607296571423710598510478398429198,7339766774709952440900524649911362761831876199905312299499301098369268246302598143946638671919532004169848847,895967623866030261982494613136817226556844195409115344903765335048853985859625243249349377214467576797200,9101173711790894884139085590835374372819245198656607423366326496796904588071957884861881944502163272114477073,8367254154673771570201234026181377544844969995041051108001854231672263328582279657377563495259541019413288980,7339766774709952465344956305216792914999190994583661160478735155878935167407077427359003316549873246442461205,895967623865960994304804236476659291381737181956013325253751850082877828052572201190547213230352927660054,1110983392654980002994917547596654030436395307675651746403084416238774552330286814142137904899802422941719,9101173711790894884139085590790910210552115779613956165122990340181248913960351908270730232243124630332741656,571203542124207261395920503159651894379252042755326418226128954037530408611332972016071021078655229073434,68544546035089997627188937660914504607958297483941839672712484154813877651394599349554276179970689232228193507355,40888108580340687992199370352628391314659899003887576897737860808623696321552409590336904373364882631132069337116,9780049302123388455916168730639340455431687101388463485358035302309135847948689302324769494256865062582065265,24989711416489013764852949767592051,2052702877929124645903210152585007542147190,4437010450491282843585693620348,82523071487755204457508752645711557231749395795908738054301169804356672684631423235900939799878713461598821914756,9101173711790894859690674256709551067983259170346065643922939586941641722861700063631139455817740628185421958,5138008103359483716415867238547916489247223394318957383485495648082463183004023017205353729002436619850061959,4516285765540217175348414257290,30830530399284353119661683441014923,30830500683885788332508126117271693,30830500683885788332508122896046222,24015403004543193477223899436587152,36348603698803543262541502466758801,5138008103359483716415867238547916487259439563311862490913155491390003946745596050791051942888093452794435730,3169272794910591327533938546836,877108569188086326858592598543887985618277684290802119848149227671,960911027232220818239393647272359377425656651473590459,107068917050387563242925899095298320969759679980099353473816765,2700641055169211539279876315016958179711176,329668097535028352202810854116779628751,1110983119115099470177084081989258340719529425010468771270871509061365694856320375882557683723033913694417,36997412993724048735553802916239572,329669233399488593970904145081876879582,2700650360008570948939381839642366060173535,1595543630771462623844256757371095052337394431509502178,25962752021863252519119547878775013,2069001871613459173593639282693170227157230,2836646320513669412425570823782266377967890,23139743209830981387567884095489929111809367469276568978613776956353252177801621100637610973078151674232957970374560541940151,329669314667782341738987399898625219000,2911754666534079767403112274362,19180029382980763326010922409612572752151484859,94768699838,960866084763298995719095220484887620528316991672523202,1481023850745019897055898432343699773168068,34753566459996380427636555832741417969961038425321494710163916,42269215117469833962630544577698253,4922357907851473458932661787087,8029210258143395572575752797456063657709017555,2429059043897729396221694809334389865878806004659433876016341565897251738622447910256002358399092358221457398055636400428434313026008,571203541823821860264391622153805004488983171592946897612117584587787224497108833676758557692563921410521,4679299417081505885355381186939036559071116382742134105876881408995814542163424389270424746034059976621791706,4679299417081505885361349430026371291101181767119003485367881878256665037048870191707969486042763853104781787,571203542291081248577545197236029213658735017391527767399857317131866728991784198193392402518619222809052,4679299417081505885357868167415966946873223510424626997730514841816739277138392920460869081822714761257785821,563979546506720717335901166481568892961137761185917891216036477727737585999174480451141093015404670263572581230680542,563979546506720717335901166481568892998191229741859073751579021291017139532668739409279032673402531847323098152016351,563979546506727437116940381089953546381105023298157597490820539399645395072920023429242883298084793701930690307791328,4679299418448537588350732186338253061875803634166200158653392213682995331712658164320629576142916128230971873,4679299417081505885361349430063424759657122949654546028931161431790159296007008131365967347626514370026117602,83575218564841162986833561603894029780107387762905949381321971115527062505111168132963907882430475850721678957028,16815703876996580739945405455302284090326227434,1481023850745009956058883831352976476477931,13462141313365143617471599815054015888952075427297774672364,467937156403009172342026432468904089820998930068691536005765531767289868496839948951976702787327078082991138975881711,1110983392654980002994067503983559545194176117965896410986971031805967340428387350610690493896756203461104,344805887039249535835167001953767685026851462370515169489392187679551790602207788788328477522931166953440651503573489,40288013329350044785138,5138008103359483716415867238547916487259439563311862490913155491390052962693203694188602388093403338232666611,204720584246881338859006714030102190580,13069553010992042246355860416995210182237063697913593567736,42270324398794924303762783808035321,30506011845625926320794537317669370,3723877190198438932060203424253,1607519175187752042356017750890372275400455142766647806,1393966067137469206136686692278718388673023]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 881413878585247989097864446835110662188640085372661045471767107556978978696836149797008412000660577593341603265249992296899348979443163714251707841572864697273645796808162876017810846817491210962695833516465431628784353774131465742105810374102421332017526542736245519282213865339299461908889703615394107409705684540907511681430456093265743274577921444673161908903435756738658250826402305343987211200499068601506121119539187674982715043146302711889051757242372866032289391727016292219263395167337657175394526754645323094355685864815722396819165011234687860866493706960206745396984313153040360316134910385115269273812657313358160520278569262922762616445063404661450917248594995342393259922179974613927418101284578977630277028734563339052334889900218376881465510671448397862202048165670353581674368152009679440260361965454659793218066091498090199124042621962457223677837856364249690034282479978724923464582902169680468779169270490245354402933285868116963108061855625639135137523472593670711282591221512612452819548038663132999548255315036020359247145629882215588527868251539257619249584803832670274724445601112575588946465811523747450696017514480463787474735419104719700259301295652595813465207441765965408983144473646068353728461015909386161804486663925892069511746469292611665223529859792421951094488481786691527815484874473331612474383361447087092113558971112398370368422072613850573849844072987718145949791647799921111527847288392062962571701765867115994218250512239943383642378277584324943863813417842447799880865726323437639422553183520985572910734580680253684382870195259601822074077046547430294200706388130352851285667153688494453904082366640725529927345160840726239538810769291656332371527924038636787752027035763085412557421354669571549934140138681502798860082940975635860588191427978204699755415166813932859882229982346986253306035761948231094180828464401712535283765964961685062925507828938064664717761576226384365256809201551929966372992617988558153539369432516081810932916848811157393835593115202170460628175946708262055149173682319559162467095936398075451370868983824346199298907151301843647980688346732375492226673591503767269651245167083057815531706460917229783032186431718656414567768962031975829538192957514593418572918016917855456519543622055886246993559758324846338757691671510042629965824748468645645055801217625220874050714740251987383425216074178540241498487194537023041389356202843219946024556991866588805819899478556629803190407632651004106026813539119056720830069417496306944689482907066359234868511896061689367148952524684320149196659748519715083974675576340977846429288141617903568478108814462042611042030839802214756152272743859579399803282350439950736021901772626284744199553094377319116443353656715805534176323204076400428669876429647793703793902113138179978402755734607953360443923938768420571487032811172463279556089106312773620428560321520711386349935682142778635965002585759410089724138587505723477631235701776200700845154057792183391657599044557231356074164701323098913509466885230846655785554611836749524779150841981430600997517850368493867079078525817315566504622106091910967588933733814803665912857987306674880815390495772103258250620317065778494508914360734614358622456545842092196513980373958827596950544624474254858858801364659231186)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [290171713678017475651082753,1110983119115099470177084215397124883414280978121181683079990388906135147316234247011267057695608115665410,17201266187924727652883608269265413,2783106833409340887774589131271,5138008103359483716415867238547916487259439563311862490913155491256199477548254305619211442553870679455930890,42269215117471162128203851665414667,159523587204661243609578335671493106190,297767842768886324675622598228019943951,30507051718886294101131069737441808,108163253709872121097180694791625973284947055876626,5486560503535783591158812091441884316251036183,4679245658285678530981925451953719385807097610258442739369384629763881845217797295345592871408616664080882202,47371563053654512605725,213350911039757357404988684168257968675,117293223019939310667490138593108784160215018871334,1742442458415276322546730273846432054680108,285804709538530755002259443099572312628,388071239078751689385286198,5138008103359483716415867238547916487259439563311862490913155491390052962693447083103846208138490704442792505,133742297399653932553023550355443696488937003883066,19472896004294431820426746929125947,19473212983437327904354151263148604,563979546506720715968869463492186440265377337793345720405848298622259943746114246537925449008421145131409047076051518,109644454175802172796078864369100910476148450086465102605802143594731691071756071526577286356253383234,895967622430771368267023166629646272771351007841541501326231384077322347165532696063382096577201141455430,49585583476035641812614151563683237535872846653664982704886065761793382987,13167719555614527817531649824205329782929833043260092815948,180786690877116401986188172019386980949,5138008103359483716415867238547916487259439563311862490913155491390052962693203694188602388093403340648585817,135618056532604915307307888424711886800546420437038049669210846118870913003502979471962629349765651034,4242378718261098697737455650577043979572700360969132546651,29089035098830401641121909763013044140623106251937457971956575716965874142124486975249404903229494308577821203615121865284188,28559851261625537006045940329486946,19473014841702500154664995919534695,3723878398533908756916214209128,233962301564917944548577174166419577449,25111423198109535113332885581654124277511383157483258131880562,17363644247759757676430328708733556,1496748683559338275923789573420080080966150396565920375,250574081778457597195904783995239504508,135618056532604915793101084226872928222337022662963670787143996603806654668251684093329078920008538750,2052698227172434172356616876867954600417919,1110983119115099470177084259852240010148502303812808651563592890301514627628259231287917632180531037837952,2069001871613459173593639282677774916885122,279013817810225039550779414950681579630918043646493414775498300186230057972191337762003589,107066489577462889866352630024235140246282740528980237018569352,13462141313365143617471599815054015888952075427289453173385,1039013189662965319491255415854065859337402025471917551761163173103218477141184324081004157578,2060145019929749903983484869259,250569294921735001846295281856107616908,14318020414759203727827894992865140775942462094,4549891071638355204385111628441567045143861903,122075109095213681654227023763403599353452423896540513900814879141791025915200840921352221774995724927584526473264682735466725356226977307280,25800473008111846123168991139437201,696978715322273208258412663338382350359190,16588313329563292678858924768254620726510389610806513143515251697157346597519554219822640864205468,44542469366282470133262180394637981,8032388858218151860399957738625695,11419370021990066577314297433715202036602280610,571203542291101618936033524824140558234024314441770658811563438586236488316125592966344141200080121207459,56671067013093254335387289891646270380136149939941867242900283094499889453914566325286789561877787467355768593062,16772077008469367557939073700011100747978513065,571203542291101618936519192047196990501754179918476538538224040295999523196438555740185424188414820981418,14604573000963122890918333606107827,449627133232277684344897649501283286624735242888399852159897112913129415940788,26449440761774346104072076018162358,348932491227475346269392866984326142648,30506011845625926320794541882088121,20892646864586795759316194190902671780450075600534528195664573,24015393153007870083274670648597183,627198254804624477101546293768056211823662056068342589222797301195068841155468267918829582856685067803328,38332820824733336751064456354505027926177985326386065511435438054846115952699329415380880248454497710624422861506,14318020388172696730525442357800960131483146951,1641610017960585033289594985469677046874200758979312998080074218329161440544914424504981740676504980771937623941678832478052927249098,10680974192794213377294599786263614638872860013808735767286969202284201832872643551031612026231500,38332820824731696212880177018120849901753234205312309251982034891270263450674741002650173581849750590406097214157,467937156403020371065737341862803256559311568185315962605433823993632297200163064787746497570305317530560098491013839,4679299418448537588347250195049148436238323796238210882304665309369038523521336280878455390859572384305879760,18324393548120117803030942809108308984073107223379243472738355954765223541925612055592271715244757,16950243382032016258489582540312572082906766043,5538029581334041681234156463641916718823883750091413138175872644446945862419434353051805664814346827382793407770453449437,16950308711590272831140363584301844052973492959,159522937622840962524201858569100368608,13738239137268529531071750836051649342720482019,24015403004543045903271312713063140,196739780002063761798353350045605305063,24015571418791378817272311907097320,180786690560200124561358153000472156907,26611719848063515574542745813031661,1306767374813719508593625189300690286418671,8511461590425058928226226031877662153497093575180378334456471157072999205459499203836957875804912,126829568402912150135713867831761013055947785578041000066167062344201083766050038199130866,4679299418448837973751864140192912231804822467977921816088041502091025676687878009344766118791113665031543540,76562286963455136364934850313483424294880622078655101223485998680374062920775455240709340897780800251,34888101785837554388561617619229436,12163081962518817783158759987986129997195563074266295966463,13070103765463135331502226614322835946057890073998031690497,26611551472500956498200073198607107,24015403000916268444427422236154628,7339766774709952465344956305216792914999190994583661160478735155878935167406671472152963656388916103220402949,36348464991490261164546344451316486,1039013190634603621236707000483018810964440950917841771425525410990289975148080510643824859915,343615579333458902830439810956124035852,26611551472499923282298785941789454,1617090935334447697361250998844663466662676,233962301564917945138836955728106527517,2285681195501415408807729404273830615653980429840929679305063913157614418612686364301974838046,2177973983284185192088931761632634967268127,5516518345920857878089835911971,204715715884220399208252957143729347365,25962682735907564281258820534016808,2024940590530601189765368356157430211039392475451689839223637935640253612242979265910499973930,496672308280760805342683032054346471732094624790092214526278016093217338202927,197398795817199367060891443150150802240,128627131405549952104529320090909648764060173867861,13247862305009914000015025851476462140643613528,96167538006717522145164910081545658792780958831146947409978544093702008117424378779350886137071638909464149490933436004600744197399685849318955591768923,135619458290398499629840655246041923648854055888054355482382188325078975627172479440070788361320766447,9101267782164025474501526849518901455622587891077997926215540457352435454755972603915897133878445762016287743]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1559665381569031524232023915583255301112667817995065455858017003086439478064006225862846154169400562050076170620941437094152944104578121161452048534180486232547011934155407776264084731249888070919533629994750225458179703694661465209718045744176411926612220533604246559129820815082540146022022048455473510216397456737800094878149166794974474653582636335859138003271474711357825911825410947722557273285669256150391369617605180290512021066877991820069158449408177776691117016859241804117818051978162418897315067746824795532250833563785726912514546318346238314350711736412126157448230755674529824156013150211119422650127692476308763887214888023920111324276596621098068617068496061691674541124000355683552157819186553005695205473741659913252440507333706136098885953990228096426142308846929598594657877719398465473189323129178928009580086210175820791950152929486809014343899255399667314189969260685870195454624660547992515618870207126135627626764903301146863908860893074681752475056614562670282276569001521654592095316664790825188364073362985678099369590893937577623900559281333793173337909129850911283631957824939189785333120584616653023358637247855587529071073807475747450668529872861822123297223321435224711172439949440466610087755240900434992872741596703613324046490031553222910236123887764761105791898252269420962757149575431546590079412589384387338002849787841481333706841673220161388692736084439369335666935147153879663030873425690811989053625265313019841377062110434697849408317476555175566465783689294870645165087946285791423321158858240544142022035544474948717816014504813034165034932206779087636892639948524342054655965248909911707324289524119878555183545600009697863475510087958729749935897071198997413822034778760607084680336367454866355446559669012480716346148685567980142678193024907287877129801270017118199378553293987020838067839276486588359817986708020169563562011209065078156259305632345493697344940570862707047166394916155927003854244239539824432045017381918457342470511328884565774375222569353098292441117735796731328555254700847865810428402189297751110227206466064926544347479818745821574612477848180070316946841247358957182032595593563232035586894648260448270087880359689348495578627717793007890411764659435467788668334854729209472182183249190505858233145486367680951347302668084700132327472834087462154652218726451769397020318027183942436587952402161971757424973061166293995574713668042018732079918610129711362361634939379824399031642784732619839707319410516249565741876994855275428107387022806467095966653235491055401405769417343808251582731488017089547145644892005442772147456650914398826182842831412812678431138755021624663968579099905651257369219409155843235413803358602201641656454252928645405171109582887522762449294847628109599843498755315673965746508796217001269788178209980074719631400065538757142096791918107395781034099668101304688439517171448494187094618265475012869717278076138437027565882839910799162093343056570667823316941206001630791435238814544709439761061787507171589609271092063447717821554040071094821393365584080599349682903006709174144314284913992269867322476829877069682989288969947568774941090467243026404575464508739638463982786731470280714314979493843804327988325198099843226116232471128226144294867200899066189983811837105945566472842830568126704806088972757772866632200249558475708677682517825689964740399170177746912564857894867126363624393125265105567241342)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [186099059659935638877296115249930476558,30505982130226771093715440998554648,1110983119115099466196616230220716902741851678336920118206032096777148523416195550558788881721412542372899,16714607140439362303886676357586278,571203541823821841861306769604598406246356199076746708360334571990194028175338196947488557303824503643497,353595011656118440685056017081438379370,627198254804624477101546293768056211823662056068342589222797301129721333777613495450584694192579983547757,348267877170094058631378020885573541231,4679299414620748528527825056600870143970149982836709034902827322197404224032056844229793511367113303992147312,4679299414620748528527825056600870143970149982836709034887860813743576918685335725774938621527389085274054001,571203541823821841861306769604598406246356199076746708362161538354175320316383473595805704150792037047667,571203541823821841861306769604598406246356199076746708362161538354175320073024273749074508506308328660340,2743954517935371439933993294185139336572182102542528286355050616224214536273906980085789127740916061516362944472596716917,571203541823821841861306769604598406246356199076746708360334571990194028337656897317029806194191906217334,571203541823821841861306769604598406246356199076746708362161538354175321046629452325926104066772355358071,69726994851540752180335299023998828887494653207610682172892403807396731954994920052379213290706935160,656327998529500117551468461610880741769078810692349494383427685975891244391958133357814142390397966091868969426328953,571203541823821841861306769604598406246356199076746708362161538354175319423917830907622625747889291369850,4679299414620748528527825056600870143970149982836709034902827322197404224031813415694422476890181892640447867,4679299414620748528527825056600870143970149982836709034887860813743625922669404629270502949357076079939001724,4679299414620748528527825056600870143970149982836709034887860813743571473502850992864646091240935284386405757,4679299414620748528527825056600870143970149982836709034887860813743560585131723520728691051344630256293223806,4679299414620748528527825056600870143970149982836709034887860813743576918685335725774937293325786980362067327,571203541823821841861306769604598406246356199076746708362161538354175320072994558350362309556143978028416,4679299414620748528527825056600870143970149982836709034902827322197404224031813415683541849239642058904411521,4679299414620748528527825056600870143970149982836709034887860813743576918020721727880061505234654192409353602,2429048211090896480505358305515243987494903785499671662447454948339775939643299339063568196680707621192744227511075911261549330800003,2743954517935371439933993294185139336572182102542528286355050616224214536273862378584092736064813682159096038862394334596,4679299414620748528527825056600870143970149982836709034902827322197404224032056844229792183165511199080160645,56670314736581668871045915664389724666664438690042778549460419388451336827536811958551500686499186833513081052550,48102831394622725255705090447302223190797948792068439072916038398088720082065902311663259875723134716875823488391,4679299414620748528527825056600870143970149982836709034902827322197404235330900476405528534172273520714816904,1552867664385147857097757615388974832986854363129982230675186835393682261955000173664529683062794123089801351510393355646669041016201,4679299414620748528527825056600870143970149982836709034899834166844150534855575697692390563742857954144132490,571203541823821841861306769604598406246356199076746708361796162944842594586852364264401199796562167963019,44045426392708423376745509990533816619600229312034628059046204204065756733158784273177929897426315647357365957443728779091340,571203541823821841861306769604598406246356199076746708361065412126177143127760425368357341328933394685325,4679299414620748528527825056600870143970149982836709034902827322197404224031975714591378904685417514987003278,4679299414620748528527825056600870143970149982836709034902827322197404222038214850552418373809800609464950159,4679299414620748528527825056600870143970149982836709034902827322197404222038133720914003767128104820459806096,5138008103359483716415867238547916487259439563311862490913155491256199477548254305619211442607913874179071380,627198254804624477101546293768056211823662056068342589222797301195068840506391535639648660754973558152599,44045426392708423376745509990533816619600229312034628059046204204065756733158784496196273577173377763117538126820060587728281,30506011845625926194667358667447706,2923872924840597328651607569360796778831259,571203541823821841861306769604598406246356199076746708361796162944842594586852364264401361945942646955441,1125563068936154430283264480819039556434881871089442226,1039013189662965319491255415854068470758849505296099448089405766092658361282613689232375520701,980516218044207988565208047038,329669314529129430709013854405904571839,1571570618656076730390539442261407337980840708577271238,164063996791537425579104490436373376381766579396042,5376877839217897857436225479266878467621051537258082440689558421605278390361623477230635166460177742380271178599314333135,571203541823821841861306769604598406246356199076746708362161538354175320316383473594182228531723894889937,14986323062072297977041231502993625815626853477731970738382110248866137948809081459868881914011129,4446988932028720286939123031548,181246230410505916931546282452220936656745929416191]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 53886609192567586029895716018206043462393972739101472362166037066535116196762577351510052090917643612697937407360405573994223913692385964414347226970609699569730584735319518746409629309446644433127651107465825640109396676520515876691569394974564980703071991033002747801470353218137322333556492103260837567871081670200129809144866029241602542505381303086800263487160876690668983731775755460590085713678813933541761636772580391248869379048654742223560174957023216177214069609280095432778925338630225131766818118027698353471564660530376591618680608511912308718832200004998337300240753890667556712395886896480603247913473366408846483986453986547346142096518740802295901165031603474615773387089046190678251435450223534187155379463024979782884530249673950039012542592681472004105390311807765152744190922497718643377583455055231510307605461563663993222887591748990377865986102251854391979565479288215685083748540799158827097503747621055254316464609902784062989659853397638825796742262580519561113065584825633433372389307301993929221070715234756139090591713582817422807092099668174023078234472068082530470247420460623587854726964428077637234981188121851707746995758863063484646443770447590413897491968329611273502311808119421260420676124135353932203647910589422643936826801369784877422079066570831777623027951139753850782941040636412242542231799034325510346565373998455285360930391280759462568420304857964491584344321471537893676104423590687036394828059043339689342814853945920723258755628876813114874459639945897428643084748722006012794626984475911104143316288746996115769893195153283212739585699924110100222038392371609071483855368204885276188616862229956077680878652477172064843469085081876861116309568680987614500696651060494161729246295455029263196112561974234423906247877659548822812958878454321893615093490664534458084227849529392410849156936680503068050746236390899168974348442199378574522421434303133910775266491469459005824596179778843917932045338425298434807084813237552582739895003705550252775976869253687708964797211785928994145064659919083638906422064634347316604499171702349214401125225811567975974697845543744954549836202152225089744517270156957834749562004062827024870061043318670527253258171503388136964505304762630861243663118510560799466647585811423645872449569878878567974116243216747729618293804162361826895658013491492738109473461552340149908238018869058219712068902313678194388838737959996447983797575493832590262967971929039935812068460493197733705279108435428168025001782279375907570169626654184526330848618261109182089754755072605446040882493906827905595062986859918677303648017792210390446529868862337941076514989163820808682837542771683411013449397795201817591377400818235807630101139485901849950549220621729761597362575301082113473707372570746121253949710800183361911610970239566754182360540968229752624709556364743533872370055609445394987443313414952053605750572448779614948276271220863124953600363000612762338594067174981492281112040854697736054106215631114903133749636)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [571203541823821841861731824768314489980441047044928141765145430602564124176273605864219681246223368560225,4991224191936119139672774701248582924484103527268942288571509493379494526594412925944395304201379902214217363,109371047835208772214659986955177884101175462019484381204657230709453713312140560487410244047035539092,109371047835200316687598173398029698654997214250942947050970933074194863759367595976486192561319419541,1747805223165612392653747998189517231201942,40888108580340687992199370352628391317373776095387175227977805769764819161863424855937855093039669745322417036951,7339766774709952469419028318594167969590115829409083767613828398917529842421811909994297540438346573994368664,60127369418423930629480679985923424006882228901485743914155810083601945787235493494355287930967997697101175824025,7339766774709952469419028318594167969590115832700896351278369978365239188582683501261030373202397697109237402,40888108580340687992199370352628391317373776095387175227977805769764640603453342063770922414679698851412033248923,40888108580340687992199370352628391317373776095387175227977805769764819178215587822382791953043208198657677565596,60127369418423930629578461194171647356835422800669233040416395873213786789606280649617626413840515130270693826205,40888108580340687992199370352628391317373776095387175227977805769764774560373027794691572021603124448599405076126,40888108580340687992199370352628391317373776095387175227977805769764774560389643306937785261555326050015218081439,7339766774710519906172532235685847109719662388727057391774961730200422095679800305328491024863404848593346208,895967623865960991320864825428633149637680198375826025415676987923363188126976510519397239655951031705249,68845159485681767237397625499085030708543122146336198442094100921540048110697567855459885189111799277070940479138,40888108580340687992199370352628391317373776095387175227977805769764774560373027794691572021603250562582305676963,669741501052793603087434263608826733371044,4991224191936119139672774701248582924484103527268942288571509493379472729249124047000244565427796852542119589,3723874771756071516092595740326,40888108580340687992199370352628391317373776095387175227977805769764774560373027794691565976678878474672225230503,334955385490157646476317540794084391671408948064273472455450514675807438509998410655003555632436042665571648494739112,84326752191325508209698706328104279450481279771222392010007089451382467224834340215018283887642724524028128763561,334955385490157646476317540794084391671408948064273472455450514675807438509992966135753507820411826435436525765369514,1677031144686099795063595677013812167089835,2069129481395296976457563914099343244435116,627198254804624477101546293768056211823662056068342589222797301178735287786652136916407646787327209086637,551688214137298088191930620153625129861037894028389315379726224709633784112921028438407795185377726096944463666585263,50421923469451768464721107650508454493625634288435926856212144,80118163882994798230865254241397477022657177392351750348272394158238660256970412729222310309603405860137737494193,1038996776174933951199490482406941180846813180564011027151343186614718477179887109751635746483,5538208122276341415249989312044122988927878810688918264391343720229160633322409876453287859352919169925738288963131645623,5376638963953664962981629637516335036572293617191727057989038599129120694965671892010702959076582515475334489817609248440,270789598507582170771273517935514200081726885773217908830739427100161127418915715691278566471328648173640744923452942475862318778,247185130857874343974276256086026498111844687081900253633754301602053813119079983667781307,181244044937473800445988390233830422494896011615932,5376638963953664962981629637516335036572293617191727057989038599129120694965538098431206216168433704155141492365322198717,7339766774709952469419028318594167969590115829408882900358296025133087097160269264668982265064123724889956061,3495992240590191189818653908722,627198254804624477101546293768056211823662056068342589222797301129719339935619818077218096368554805927669,68544546035089997627188937660914504607958297483941839672687964226160023429660865797119871233032789406273255874296,397747368002151592428150607,38332820804573171945699942863674328219403468659398320413801355786187783531283843816764844830481405179853237493584,37159741609703309695206128017842002,1829385139413144554587182791281985336728223633893440368141942597024444593662517072114948874154,48253138119920250582290017205496740760551428078878623982635051139659691347510182823174060278888444319578972069827,15992315341173478412426984622808586828067833230695562627069002744643073408579198800894457354257089329482747345623045008757472043427012593,48253138119921617714284455742220269973836753284532736506794432508278125919472321865871834350543056649032082497522,87771946927972053552487240917105965245474146778801229374011365278669265411754113338955895944117329916,48253596828608989317477905247678687806893281724335835286301498874648958411432064116823859897477939243112680497151]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1935362384319602182344028211559670125147815806516454160925932703367642176210044093011522682565316448191095171313816264522810625736677463005203735927532415094840343312164691400437810322188551087458867576876468533382920543510347344138343018152402974698981278571474953019247552692380587532169069423410206912118557579031545340419448926308631029291730009460724861316846848913235466462039569732720580082617816148361085523771573270424542941419376826458959343307899337345798981560990309581398512648463537329343358852508615107955331126251182997053373802427697705729112044219607579867539211752241133199786073141077906703190692327508785036521700443406611094728281306349520485864196267839060671002046290572512769385554841189226424438568468787335324575720463938617681249524707378188330208412556101719946685933042600007522161698746754283030992788810398342869969526245594645090880353062283862590662888451587141122861914148904247697009937716513397272971680551350723868311867359157585048497149143268219378899800793928499567822706436382100514252779471666216016613653681770771782090337066844026606059277206030239850109566573091134705473118585797175099140265208983549118675110421234565651161697745383676797570150805312075234291903903475497005212563770375989609013827347730997595710705565692862701483390503322968192751173849156049710011617540058052003324483191373094283263836859794345163116025823882277117982208767014385415069458225032422838132732550445776143535322321440271805814286730250893748282388156020627848546055138669043150155637157958161181188991360426872262798650082923139424694135729273044546545550586712136522862563083160184953622236577542008762659173061125245897267221947941493018409378317315454626376292033799137320566344910174997545115053556554835548802703018362606008048595332858092477892499405751352543617296555528576784518822940530094712656976224696804286382182409662816302246040551900219841815580373491275285318448672054478531704634717704495005536887644987111589898340383366456907348099725376747267661390284523123269530471049613895422350974745396776769859851422425419871352562025508880707727439030245385060059032935176631114662540074273281752731846320484007032451665591522130080725242621146300060896011956240037880535499699932135309588750185320569783073858753555398851639050194556549084435480712351383031944244595074969558153046396860025220945747627692486044970665857937591056451911154948440591531832790538757436529547892347708833386747106450839357148948776351564006239286054573515730236787414703530959865796411620483558252735125098214453471587198254384795097649083565276605872258572997289077018718345563410209648224797656747055646000560989778324734270523608207290799336755295175618650064252164345538696331319345515585118824149716241391983630999645448833518734285973562346708874894533395631590753404302705857102852159598352287423531281846211824644745306932751633870884873198313980267446736826356248050538933638771980064457782631544370369504014063301028190363749372659038849748471660330425033342961688668729)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1307903929471516116502460695049184527499047725114960687979090641989722980923102875331999146148,571203542291081248577970015243975386714194749828630723170938885207900748992727391056497147155718718202022,29089035098831153174748398756677671763796531572600111464020878308843641970966275605432953466350795748102396088817196806021287,42269215117471162128214846781694120,4697656369089490277625796764962750270581362301224785484211454791346432377586585009858256423914062460015976617,69726994851540752787493453781109956311773189605365364423197253845997188829527591617804159178034487466,492563560655906571257842372891465128574328340175971303747031865941993940668488698883819837646611797001973756378325163,571203541823821846835571347020938022661687807049534297451957020407724920852741804418883737242728824676525,573444380992369418655492754334580542063027072928863546763617872274771913508588301322480967118647002767534,69726994908579253976602891647143355593088824839307703114884301272447213095466916318934967308358099119,9101173711790894859692167258535742692320056773855166763381463032818720528351438483790760369703369579297874096,571203542291081248576330925428676397385230232940240869004272674984279665438686708535913391927699058041009,69726994851540752787493453780999528370224540584766408329400821438757971085972865432921558790453698738,70000534789107595050719325839758607628952696908231369833554369301071755096187325594639017014284361907,4679299418448537588337303062535940743088237349752799438839455299714444801519635895130224630856793073532379316,571203541823821841861306769604598406246356199076746708360334571990180735408582705422721513135123980198070,42270492671591704640658542677893303,4679299416261286863549316873578609672839478375475750081025173985006925141658805377817407986139082490344743096,30173966169174114254672394541751281507793540903552276973712583771257865366289291452602,28559851261625537006045940597924135,4679299414620748528527825056600870143970149982836709034902827322197404224031975714591377576357692630812959026,1340496505092867893882755826063734578075871219413615667989268889179393081719316262630933504386,233962301564951795799655928293380366723,571203541823821841861306769604598406246356199076746708362161538354177980395245141721589650732129408098718,9101173711790894839320314129188386182466364019653699160942263578477050410112431698576098393741509926093693365,8511596051213470725138586306640482041930499659132163351183154761888527523954690195525219974750664,17200721430230537551976871223206353,4679299418448537588332328797951111899957288470329018693902050546894370792481471320578044843870139729943044606,126832664753779946226959889630623273844897708187489935517720242663261972996188528594493951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3620064780313477192696445705033437403543706046739167627936773075263768799500617794616170469107305732712712560547849506644437505578504182483072488571681630555196234635893597866856585770893919518946938533542387955102821385556673109174321175577845414670500407487503628467745704019165971207922162015220883729685164046113260565218789241706602027177920235444008164955815448912535149348930134073185343563387652331025491975248459101997164485295079361959256440589294787383988897879560311082643552007667502904307037683679166202084731151012215919861308626973675726862370285949016163936784075255835323791906352939753342568584528819304626986047286889060384604805962734492176817619886163529250394045485741955450185616860537016469290466106686139847889836636891337891929080642404568427121594923893583717420457505840854662093804012174724316059746063574649505383144544844552931492689766374310105642826062798874551481628983947082416954600287889809157653554608954534994841928306743182638590476921238674184627220745140935017445322244891086943357523855221374617077385664294781947923230003689665817820730698862424851666554130563311155315874368104089638617685357889303826692374488493619605964290103839691613907049056498299336475402859785516709069138329307875398074066497082712832947153553990216652801616587145878621281436687651518892577259398210062433771688042174463557409728884536487682973695495215859951472402671954681594887218794367521639134251871730476721699283001744207749606589437802633762905917557316848913879465546639059356151804098492882774428108285324567400564156819028729526520297190647658558711491512693761521195647479991414739492532133808286165557497545089500031825585731184296548077572077679343456387106344684205221687865040468706462078707595343442741230196877841190841321781178275573826990345818887865877070890530857540926860275777865930945174442991568367622402345101599473951117164472499701737053909340531719125954328140095202406133580051753588967525857104607208392423132549995447727196251070954680424076503128409766832945237204347262647313401595587392623267479592298440699864826124745158535301548859440410156307905190289360127749551113921995417957782270727715290783942681777570971026835049302560746944574692207053021967677466060693177567451410256055773123027880085985107472083808798090626944106453873351520089836203916596634974082967455056067528914199392620430645076196677851824486285792559743431649590502143591652321125792590392326659125144697611816141065824571807658499181146943094299856976483774923145006732100932998673214859642091566012387386097469644146860517246880144207655652224739750057806983817881032840272393830595340092652903265900443095827366682975487261259185494572409148524246424636359111592344090864341245841305352557539274852571448006763623729397838774058717419141013020947212067430424412557917919878402911211975202092411364574490473115680719414355146396614954011472867010764759511210144458900641626163601805303676689683963050889084225)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [38332820804573171945699942863674328219403468659398320413923961423441670751842414764384312675014308024987613766250,38332820804573171945699942863674328219403468659398320413923961423441670751842414764364505634385741940589227778667,38332820804573171945699942863674328219403468659398320413923961423441670730062349196041851355100366266998626296429,571203541823821841861306769604598406246356199076746708360334571990188711506753876048131360281540184613486,80569084058888195798049270217318018257239384307733841553826876119871481278214515743760975109110221014312887100017,79967857157698094491709563184539947978231209575213311666925809631159235767785175982234268165523720226336711746162,78915710080615417205615075877178324989966903793302384364848943275912806124533831399562531014247343847378404876915,9853441257835171035721947872987370096068289549666012454285041988578210851094140448248421546944947424883483252,9633265390700124170607309067038369749751819310705857466406233459997066254989645906673699765846375358974239349,9780049302123488747350401604337703313962799470012627458325439145717829319059308934390180953245423402913735286,9486481479276759593864216529739036185540839151399087474487027774276303190919982878957218578447327315034743415,38332820804573171945699942863674328219403689542244657196231918722638754133034267661619611919390530919719185261176,4679299414620748528527825056600870143970149982836709034902827322197464129017028788104909831852687623050076793,9780049302123488747350401604337703313962799470012627458325439145717829337668825463265767609653800494031807098,21073691100040983135458040630854377740429799746697823899469569301006204143740429991954125597304534629271511151670722459443835,8511596051213470725138586306640482041930499659132163351183154761645029643390454547511874701861501,1414231470010660731663747226402480639587130732748378713169976679106677041626194012340667292122136228872333723586948650208430139744896,8511596051213470725138586306640482041930499659132163351183154761645029643390454457435484107940481,1496748683380823423312947943000415328050303825649214082,80118163882995619818294489942734465547984688902466707988391575041408703400253226969828568299943077784486414492291,38332820804573171945699942863674328219403468659398320413874921566133426948912777593595846431320160148797826114180,9633265390700124170607309067038369749751819310705857466412224521119254436900165989435433793246844045309878917,2572472058110471574152592850446091032767309539391824206483156025308673408950648135123150158507613949856403686264387248774,189559041062640119274628615159786966917340620499265409017967142992392854242553732136337339227186977310166802887272075089624015496,656327998529500117551468461610880741769078810692349494383427563370253990638601948304322815264334140474419886354965129,1191613929833443380768739628561436354789602899182041163248967227937364705065035142773558213251971432948363,656327998529500117551468461610880741769078810692349494383427563370253990504808368807579907115522820281422434067915405,38332820804573172412987854156405736057755389784875665893797787718408702969395322924639320469471571419093465670286,4679299414620748528527825056600870143970149982836709034902827322197404235331143875224292668500387690270794384,2572472058110471574152592850446091032767309539391824233459558943309627232115495879427429780475072434531060347124655956625,4679299414620748528527825056600870143970149982836709034902827322197404224031975714591377576483815410611888786,4679299414620748528527825056600870143970149982836709034902827322197469573534899523120325245846406531073024788,5215248346573233176128134689266146794426687005139900588437122992020725455573814454405104866704457915055053581048636089109,4679299414620748528527825056600870143970149982836709034902827322197404224032624771510572827853289690495034142,314022468031063424579173931939220096773353215257791040829860706633380513588022824007146815693651400078774046277346083,4679299414620748630384598077157118163136123859332380432800448435994983631761825814391166725650088160093381488,38332820804573172780110627448071111992411126682617390195364601427340447229508887399174440296222584770424278721393,4679299414620748630384598077157118163136123862624193016464990015442692977922697405657899558414139283208250226,4679299414620748528527825056600870145405794106100558824465420501989157341049035273804963487797890191345165171,38332820804573171945699942863674328231164265317175777890020724752294998379465608337444696974702311139972747469684,38332820804573171945699942863674328231164265317175777890020724752295176954227854096056566513065820487218391786357,38332820804573171945699942863674328231164265317175777890020724752295132336385294068365340536701490763232939451254,38332820804573172780110627448071111992411126723057309191607157898507063505672183157605229817225093579223238550391,69726994908579253976528775661455272137480484702721484244212128897405850830154880360724781687436845944,38483200975581104354371639669956010831599295153220397678198388922418524773566241141509460550351491890906499490681,38332820804573172780110627448071111992411126723057309191607157898507063505672183157605229817225093579221627937658,38332820804573171945699942863674328231164265317175777890020739718803452272120457982292465914259718715310577132411,38332820804573172780208408656319335342364320581800879321625187216952288231879674554436778779095102203593796723580,69726994851540753637411088701780782767313703916500341453990779112379235191135743689385477895843062653,38332820804573171945699942863674328231164265317175777890020724752295132336385294068365346581625736737160119296894,38332820804573171945699942863674328231164265317175777890020724752295132336401909580611559821577938338575932302207,4679299418448537588344265162820152289723283218493331219410438013229548530885520847759253560595976971526185856,38332820804573171945699942863674328228450388225676179559780779791154054097564675864010678933387494919692783559553,172635677491535737603945976760911917327203081025930033173005427325545403657566874343402697914105250951815056269255539350722159491,38332820804573171945699942863674328231164265317175777890020724752295132336385294068365346581625862851143019897732,4679299414620748528527825056600870145405794106100558824465420501989135543703746394860812749024307141673067397,610769428864950359577380734425290520787637547499100493497954563254877636668646770961382670638468554720809766302622598,4679299414620748630384598077157118163136123859332179565544916062210540886500283169065851450275865310988968839,646477496980401497748398701585844838317808875874733132716440612624829813949029381538569238317774978659160037263516554,76562286963455136364934850313483424294880622078655101223485998679044834905183498739239449439114470288,8511596051213470895593589356572231973031631916397395267682290100520389000673916875291079347381156,54886124644040712892895384279966209861006793715498224669762474858880738213,1113222863857220233400321974114830888505594259498754557712133496955898334806696727677717717455470424335275,1113222863857277271901025475619712755489162687164257191593806292406276061445902313004134033117193024152493,69726994900431110071190833127068514361847358244250303424204274417248048052441434955511667592024662958,314022468287942000014282252334661446506625070245419357925632809105646539573529280723869778248125977399450423384974255,80122604105281717417917977555896949276154439588852302832587520969022247386025184220864486522453158793549453566899,1039013189845394375627268836259824468009094196671406659079974946489871782640436335134287963060,74709433627855166874497830466070882532359664692119022445069371753613528067309332157558316158578878482011239064512,636663369732270589481444576527294060258632293898205516269360431647962724157335185651983177165515525460660483734479838,9119521700718348152015438219084598315156480491695403020411348115533121315660266957016919468044212844665873398,74709433627855166874497845883698391608107817343452263121112365614091290748275599057935342511103135090511381111806,69726994851540753576702684009039724323075128659127462032853320503463270082469821375926850730653230079]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27142163084405835778856090678961050971219793245619977596931930243461788390624789296652419946652509913663611451421790168246074148281220090827686335722084017526946109353713540144790111580895915934781511050256907583421622798567178650044677897195168309394828422307306761408599288766240926548011509079682307114177650682182952239965838145336761887394116200569155583767079617147700127253677378437518143338776968557515548712812147908973461958605820452703792913409412640289899300865921925357110164169835250486283137648908190486931363077380977299049609804438815338967347850144644689397479064704738024349548655060658151227848507289642010763743599648281426166022651063007942790511130813475685311091769881357252866247811505215063448645139672814577152402418680372727416940263440432272400104641985529151742175340358733981652982496796135869342871523089011582941473617273509019344503286076083263759308950444943721516368479928514757161450004196274455742341276306624164092170322696422206161841823568800149667718209817559361443724429561309860235082963557051159316910912180904746643054259042936975122324618707744567719914901794387554460878885954386076041006941009569113515603854256301057895331953622535134019355169332605650913510219891904081644698193574782936694557767255008524758766944724783469337343286974584732760871346963882951587463593615201949308948825832712211355797675452520662058652616536509140720713773799033889414939792985131968930899802801856769322915365247141657050722359516225336910551362795566420943448403236224226372198082976623056416703249069151911135783192431571116857839882457925678387242451337177521743770833209717503936016879984843697289698716409370873200639806873989354961213142178646474590809354792091929565964207929008644525526063991761029441221184911557894159202357284107828473395861217955736963050563880375258053811293568037616636698122722585841533416589714284168059732973389858100732931701392640608625319484076747763871275113738715783267507256188076017025449696729851321730788250346875438801843323223273077118341099349754306275025123458210217401450694087788121840195992022818027188004041064941189773176758111133232657090377470541889953491167071840757849636204082833896642829805087372678899085446399567959192945500446349152862865100293175345154422280661793472602291617605403762221209295766457369660924382649118293030357860194347847623893185384937130287817643512473784696394427310432387824603375752556582442789766072414603692515596909788409629163817453097256874152448646857412768523646448872171541299737479709578394048023017130336600875273684438986985546563339903781663579986262851454243775687789487647815751744770784494569687833687951673108018998529963542791112631525802162745945843930580700795013472418869923043891819560097833617653124403887751884541859387807807609081023773233916227995942969040769795026354158470427822595163087016753152900931185778171376001006724258548410473052241235784031471108789828156686106248156367562486892435564246674855570322093054314366576670191122532100753235150226818837940062181784473289292071008169285842476691935644861870672519987077622673937031611107008846450288595023688128846339386901023911081138958322368183451078513542279986001982818297)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69726994851540752180350132172107448707655014785398799674802530702588937824992355259535015503542199580,38332820804573172746735829514483655545202270408775810258602462857062119532268090846943996821551437885437535954396,38332820804573171945699942863674328231164265317175777890020724752295132336384629454367448078765038866299869046245,571203542291081248577241588525375763828406266251779596271891816236480448844253988229405385843590484305384,69726994908579253976528775661455272137482292508021275608272113608747581092725698562067571505281213930,573444380992426462627419782164972267600889214996333829434841582196468553423225225646125363079271371875819,571203542291101620429945977061711239286896835427264390710518131410556032330765368926750962390855049127404,38483200975584932510501264974251731487509278044238503202349416680172550988964719434154061485606293676406211716589,571203542291101620429946036347261039220730440944629314114820748717195420356477711855218857042765005563374,4679299418448904743718588644557742295947597417315415392749655439510831481885572849982045672136552281521890799,4679299418448837973751863350961442683968822697425196539911817600305419474700394512500398806231728479524726256,69726994908581740775139880730679469454478823338507897707467565651529758320162269663742726539697038833,69726994908579253976706650405577818452613409949556603471656497029903614531124788266595008865890313714,571203542291101620429946080811423195922207934946866958494883567940462292744710748280746233481019206510067,38332820835931787055612873064506808901588806886070144756015489068949210440006484461543687752362288307032452867572,571203542291081248576330888367970614835584456423472110955666869040328414330473408204417334717505754736117,571203542291081248576816629705201385594142633959661951511063789740437793323980154264775000531201844946422,37159741609703752417063897047082487,656327998529500117551468461610880741769078810692349494383427685975891244391996246976913580075053657816274610235221499,4679299414620748528527825056600870145405794106100558824465420501989151896531326837691338876802372908483716604,9761701313195568175257515037175286618436426950099281209335538800467460605049259356189030001026753598329038334,1038996776174971004668046423589476723562015960694524073546436191595211103606769641953120527871]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3433442053979940405475863413271362955631497958033471535716686804999004173845763756451937477902570498013645422677273834187169471391598165476009502496260269548984833010724340306650994379159985248428575409844605981034243597416233790601013578600559728328173596025698566199213930918846700409082208843403055632972718409677626281509248935829306248719474289448255599739708602595685369986284288898950205438267043992908980487297376334277103051218988630024719069019148823406627832089332358534339126506531193823484112040042461501063839465563987261510736612606818324271671782440582602512106833066875241324942012356123734016996761764613693360901252978444458127686417416871994431504042542157890623327906138166515266678065084558290876483681852160441995128358982035525654632547445075132327814280375427742390551102487362368340439454731699717686389633659664497140731059209675008839584702748358264192569390645262136244168601226191680743674007168093158165417510974045660710729653453646049981622715623316579147898157540269117221037259031245991209211260600299804793484095298488139374045604838021705856634984490393800115962399003953491047713756185572693466585825751893352776384406452446126510292756582952475077578603104288147636031080317950644390929593599253259474511580310247624689491781280282033082195885133781979659020300438285056874634714218041875088656293982438466634542642118241736100585249273850943903218941966900101971354295418631636751294703041463931252417581007967875286996391328378421095637729459310283096914011480347634001217180489077190258348404367096604469499073738021506708382255022515547619228877657023230112973939011193484219859591481131038021346995961111049840432520439573731955384671245417284245494318178315184968814666505725832592719176530420442643392213523947794979232392588833517480560670153869606124751806214191109217554536097186334896485414579033068100089350693776500703354793757395164860289701434320031698372873822898610432062733421046656344347824301617948900216024799585557114420728968465392161345293280853948462301496760711972193289050679060204059947287872642832355879389215521762263845726859449657229469245903417826432081791318466082087484478049220216458436585441838949686233173275599000885605924824095256642339222854745773658290967417000967484892921202054300567253848459798000363053748038469992683285539128517476716878536251283350317570357940721269124111558285896755394829678552904282009467890993180445989658021671535823046465159382399019376496240642767113999930225500380865098707490725352694252330298428229101261270445799835368125563149901566382665817295522034063722115340261388968895844971115950345956089351331298126091880693846297030603347867796470879919467268517220189498651660900053697449525168828012373262317098289512276934048614150645658550405968293775201559035220619880156482786455772753928270476285039954762018793372870266901761212981276747059935744244945654788392765)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [571203542291101620429945902947536900796068523367437132920964893723146813033981089327695888040288934012417,69726994908579253976602891646259756812818170292048300302888353039352661413379465474429079314298414619,8511596051213470851129427089442812930380373673061238652026615988914392597645872771709522480834076,1414231471167538988276222418948516852244113919831336230720381947094775886087218163502420971084046189105518710552819579851612811798131,8511596051213470725144920122151292711204902038647653784828561657431857947817830191682268474484407,2868469457261027661887601926964453685995563791705259236882935722507949242872629031109756927222762975626439547548993335656749010183660790165211224221100794838105128964302564,571203541823821858772846953250489040809873343588280582707919832939460626502154692175246067030707717383909,69726994908579253976528775661455272137482292508021275608272113604759734638091180910378121463184074652,563979546506731917426643758494490445449040952358382048006861368720436165227301994659047302075553544202838969856141214,4679299414620748528527825056600870145405794106100558824465420501989157341051306943305534802425989469741098911,69726994908579253976602891646259756812818170292048300302888353039352661393543410626192243815719479200,69726994908579253976751105520483521542960341152859420824940538619724681315513916333722372621658597359,148890736912881508309737664857689303025,12918736756628936578234370759824782664301881299517737109669655522167877498847896770979416796732262335926335457966241121531125838886480164291125538327393764690335244808969602078255221942271]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 931739702405354390375856065667605633726937985917136047986579002404549292561168413390582148551277041466648633121038525986721494926115993279248666086414688949054316627956871661802386848698791133636415180488944774781171226698102100708711019429371390589827981219658292507395010692874033670854807943019722386086205777861620083410283290557535806837196807236979585868689774400627507543447506412076868515387684606891279846602163762656885518023436428949527260912483416853310113003769369914061726978277913547558486353165001792856533094340353553716428452299775657908188782533220810883874517807584860668017333190265768227164036745924655642301692076257281958891079709477983657303244427188730782675933288237447351801106323384953289795290785472875815322530958376766843477301763392582397190184764331697638105277106940287827728072794620049262241782644490671929841181519080592210337019147317288431550364966516358592840666827218861273302106002208912024687294046603583953266972979041479242684603033104507396010746953357447150818589066317395367315444658310632815226246540431798899028198188024046225838861904463737379095201152014955474165645042155590360409666968493159435890646080096670138711663833646830064112692584298982568768825078976847267470692999356747802668120260332604698412212552576884573833447111681788871572677340317209262175941041332271406072072538185533365098555546847072188807236661671946990653382453519694253739632924753932780308797602111607145411320716596221396653688216309440509493399516832980091606872312876502579259421692804462493953138751603952685101695441294352748322694937068525205336798031076388241391116484233857946833131418080293742479756294493651423749500676441987534580329562076508660247014514844368937777527473382671080784049216885650560739969194398799781120350778977788198112855094907125082051398915260536041697018682206782659540301286935951809093629884079017938264215712953502822353451420196362974227190742875219627584508370169630134048775859810227311697463357382876879851790111704492258651783183047455790054071779783646883763586102111653207919447434274073503097727503156667396870076557490014399055319618159868372428076187891409261672942187535131764168188835219822991568495053054931914298355366034535291174241120292124527193020841211540406896569073256014274665423681882362750820177205368383832298383156960504502032843261073286289602177358662495146484748519676034487747793778921556987448518711847254154199535812636305435886573335506519136439866092816422932828108921236372566797915861993441038355444935742954842182285679922420559028054472586083088313777638372889527755192607332591983376591418542092831711764780577670868213629393584628344093072833607257585701930076704245207948468048237395961204237338524599491033265197283197299557987964542739336903817856092098070470462613386321173789802819725010225438960815114316051512609593433538986507911004066833179623316492407615901037609785095246954)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8511596058176178463931735310236239274594663112709748951453341617584911971991851396023711359412253,65538411529140311147638193029009697648810591038649567692586067852357800041809997842698156624738488416752040519712,69726994851540753758827892655201824721774682423832359530578961664601106810910782043084425472451389484,69726994851540754001765262943067196208074545021664483857872832170289850973797818564477748747849279539,296514674205431699280439246278716307067248997253377888482355340373507805132238688850533227133210422364329981640604501015946963010,1039013189845394375627268836259824468009094196671406659079974946489881454046993252167685613672,571203541823821860264391577677881940728749910949858632374453324696321944767066794382679592175792977717354,314022468269605210631660108508419283234055732692375403119978311053985803531405547699707721496675597599707123943581812,5709671415984413500116467399503318622002063477,1039013189845394375627268836259824468009094196671406659079974946519595641767301222652788713851,1039013189845394375627268836259824468009094196671406659079974946489847603533496010821209270697,8511596051213470791843877399936920873512029348613029831152383840106423786473999186980045785770445,350158112627461812816212976584050906365589723425938322106500293353480250111879407346289997352877692906526924725290894079607093059593747359639791880126810828139147667967]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3357978543538547852047735610923400772322318155258593073031115124119733588943408052523244801217572995632895426084798440148919588457319102825145362038644402021508458129595132399907567408614034720340092997125383087405629127599143644934699289964401312142146513198554330363020765013209913521114592449105868297425878532592232869263947321361269898579795160358479673602066113303857998204768321240663250215217364811974423679845341161051837938573632953140144630131624499956102613560943637059339544767440753575723521712928435391622067319363925348978245398984956296158578736997090200269009303690013622609650489520339817431346866467940286136517183994182024933818275639948048212748719026019166880144829676352976590767326507546308463217501762795650860712468705993471030909510325094238891113691802054621237146480036724117536216713922591026173389478010459045620456374700209660060090274408411961288117140260907812939922292188823074861619358349009684680166996357532502367129286577987666138344561923581569745280154093738631832620723295809711664919601186719367550623624238521094775106607533811889174839247138425327905180527117408117833535976934893399601369380433431113415077435713743334922590086606614704811245978101705262114106783284962713426007572461762524574046037719212365671041878369530973019938625867082087103474100326869533630292368123359713266196247502258225881738620228166584132477439888751815544020723953388172442373188027826989736609317818606443144289194808447988080639199857032540156040311296705669119209794860841437518559994068018213327515117691145681408862326768191147125047501973284313674207437194462187058449870032587610237902370009071014996249261328097557840765764486169350178695110268307902285446783645999015245140729240012780491678231669431769745173185903329507004348507753042557749530577655691155573407215952259749275612165656503009003443151095228102013103825345293469465778792777151141930369009367021332782937258518162704039706454155227536766946602428769838088347985302248528459261495925313164551430812415313007690639508614400694350406234764646078528268185136578902641206550702928861238609181770345929246543074316199537739400159917784022444110200665210753113746248990739799999485807520024683191755791106676183859886794066958003428757922379763809903259537031624119613758604499494526209714188264260361640224460275187852866997107668562425516459832897812505933892063035757557893306284447639153423483296561398345739066278871007407201120972942960347409354213011344744161155474498907005263699693516751973826337015151986000499482304291628181602886323090852546732624237343324680805926891443561263486476865718638929935474299395075888850842766987565960861672643794003292673751894723024935511329009473988856631994030443757050308263418308995438541033249425255370111013205200803262301466686468400748210615983421071455927377022792055478783424199882962729735030273358851637147239169945692635368959417292066724110696268199361)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126832664776049118118563090363748104005016381429615070688473504210186475040709962258033254]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 103 s13 10752 (Replay.Compact.unpack 103 10752 1553844138763839704050344895354060288547696071537535611833616567581608777059601350407599418342716960981292203788841002670927277457797809121194705764398541840773608088373193476486203466543845195455648198033934351107052395793284005680592806960080478047677528529657171816252990409633019946464720670933206575048856399519057569391742225759035115608934017555869131791721912811287696928461649230478343078828556845292974073518327600290781663083726140306223285509580707457425747928175155092399889414040026293594610343030904625803202294303779799361757363832784)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823140115876329809512896337295360599071599998038794456793096 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10854
  rw [show get s14 10854 = 61514547649963748823140115876329809512896337295360599071599998038794456793096 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823140115876329809512896337295360599071599998038794456793096)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823140115876329809512896337295360599071599998038794456793096 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823140115876329809512896337295360599071599998038794456793096 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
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
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b112 b113 b125 b127
