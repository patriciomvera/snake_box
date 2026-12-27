import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 4374789)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 18143619719177) (leaf 31338833059849)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 43431850270727))) (.fork (.fork (leaf 43432789811215) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4342031) (leaf 79715733987337)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 30238650343447)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 688339999733882083300511727622) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 65426780774423) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4342039) (leaf 48929945346057)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 48930482233353)))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 85214231765019) (.fork (leaf 85214097530891) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 30] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 4227361) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287))))) (.fork (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4309291) (leaf 4358443))))) (.fork (.fork (.fork (leaf 4374827) (leaf 95111849812011)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4358445))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)) (.fork (leaf 31339772813363) (.fork (leaf 4325683) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 30239992635415) (leaf 65425170161703)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 70926620696633)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 35738356244535))) (.fork (.fork (leaf 69823350956091) (leaf 69823350956087)) (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 70922862567481) (leaf 70922862567457)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042086981) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (leaf 56630687948871)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 52232641437767) (leaf 4211015)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391239) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 44535523156043))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 44535523155985)) (.fork (leaf 831958574674898568059919335440) (.fork (leaf 4342097) (leaf 50033618231379)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4391251)) (.fork (leaf 64327135158293) (.fork (leaf 48933972254741) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709)) (.fork (leaf 4391253) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 851768033450251791294591041608))) (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 51133398294605) (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468))))) (.fork (.fork (.fork (leaf 4391261) (leaf 69825364451415)) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 124801348558915) (leaf 124802288115811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 886434585716887172541300916262) (leaf 4260199)))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4227433) (leaf 4260201)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 67627146567723)) (.fork (leaf 59930564993069) (leaf 59930162339885))) (.fork (.fork (leaf 4334095) (leaf 64329148555347)) (.fork (leaf 64329148555315) (.fork (leaf 67627683438643) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 64328208916533)))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 4358517)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975260727)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 66528306077785) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 4227449) (leaf 4260217)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683))))) (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551)))) (.fork (.fork (leaf 70927023824959) (leaf 69827243728959)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 950815326183445870738781503552) (.fork (leaf 4358529) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 78624276406403)))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 970595771292620742025836265480)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455172233) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 88520417992845)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417992841) (leaf 79724190703633)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (leaf 4571541))) (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4473239)) (.fork (leaf 4522391) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 88521357615247) (leaf 105014166282395)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 4538785)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4555175) (leaf 128105521160329)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 103915460059181))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4506029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131403384971407)) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602810945587) (.fork (leaf 1074605100974805312646807699506) (leaf 4473267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 121, 25] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134702591025331) (leaf 134702591025205)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4473269))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 1089462195056333739222426124344)) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 1089445269836591205483652775992) (leaf 141303955857593)))) (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4522425) (.fork (leaf 4555193) (leaf 4571577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4555199)))) (.fork (.fork (leaf 106115691421881) (leaf 141300197744829)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744825) (leaf 106115288670369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 128107668906121) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 123709622460617) (leaf 132506789224649)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 4473301) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)) (.fork (leaf 4473303) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 122610379350171)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 141304224555229) (leaf 4489693)))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4587999)))) (.fork (.fork (leaf 123710025212065) (leaf 123709890896033)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133606032564323) (leaf 133605898084451)) (.fork (leaf 133605897822307) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 131407277777123) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4506089))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590573)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))) (.fork (.fork (leaf 4506095) (leaf 132507192074449)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 133605898215603)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 4522485) (leaf 136905775538391)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 1242968575382764907675556167798) (leaf 4407799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 136905775456441) (leaf 136905641238713))) (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221737177874552) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067245789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 4 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2105473) (leaf 99515533533201)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000722780211) (leaf 138003004481621))) (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 1335307)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 16 1 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 32 1 (by decide)),(jointC h 4 1 32 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 14228283476)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11677319203)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩,⟨(jointC h 11 0 59 0 (by decide)),⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 548899)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 131953475846196) (leaf 136351522422836)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13423370312)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 136355548954736) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2727947) (leaf 3088395)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3530891) (.fork (leaf 3678347) (leaf 3940491)))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169867) (.fork (leaf 18858770448) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 23019520016)) (.fork (leaf 25301221392) (.fork (leaf 32280543248) (leaf 33354285072)))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088531) (leaf 3137683)) (.fork (leaf 3285139) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4169875))))) (.fork (.fork (.fork (leaf 18321965080) (leaf 19127271448)) (.fork (leaf 19932577816) (.fork (leaf 20737884184) (leaf 20872101912)))) (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 23959109656) (leaf 24093327384)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 13 0 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),⟨(endpointC h 11 0 49 0 (by decide)),(endpointC h 11 0 50 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301286936) (leaf 25703940120)) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 30133125144)))) (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3285027) (leaf 3285155)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3678371)) (.fork (leaf 3940515) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 19932807220)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 17516986432)))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (.fork (leaf 25301614656) (leaf 26912227392)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328146496) (leaf 32280936512)) (.fork (leaf 33354678336) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (.fork (leaf 2809923) (leaf 3088451)))) (.fork (.fork (leaf 3088579) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3530947) (leaf 3678403)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 17517051976) (.fork (leaf 18322358344) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 22348890184) (leaf 25301680200)))) (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 28791341128) (.fork (leaf 28925558856) (leaf 29328212040)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 35 0 1 0 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 21 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133518408) (leaf 32281002056)) (.fork (leaf 33354743880) (leaf 34160050248))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 25301729358) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 31073091662) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 32281100372)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 38 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 26912407638)))) (.fork (.fork (leaf 33354858582) (leaf 17517379696)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 20201734256) (leaf 20738605168)) (.fork (leaf 20872822896) (.fork (leaf 21543911536) (leaf 22349217904)))) (.fork (.fork (leaf 22483435632) (leaf 23020306544)) (.fork (leaf 25302007920) (.fork (leaf 26912620656) (leaf 28925886576)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 1 0 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 21 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 26 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 31073370224))) (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18322751608))))) (.fork (.fork (.fork (leaf 19933364344) (leaf 21543977080)) (.fork (leaf 22349283448) (.fork (leaf 25704726648) (leaf 26912686200)))) (.fork (.fork (leaf 29328605304) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 17517478012)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 37 0 (by decide)),⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 21544009852) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 25302106236))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 31073468540) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 4374789)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 18143619719177) (leaf 31338833059849)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 43431850270727))) (.fork (.fork (leaf 43432789811215) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4342031) (leaf 79715733987337)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4342033)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 30238650343447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 688339999733882083300511727622) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 65426780774423) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4342039) (leaf 48929945346057)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 48930482233353)))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 85214231765019) (.fork (leaf 85214097530891) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 4227361) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287))))) (.fork (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4309291) (leaf 4358443))))) (.fork (.fork (.fork (leaf 4374827) (leaf 95111849812011)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4358445))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)) (.fork (leaf 31339772813363) (.fork (leaf 4325683) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 30239992635415) (leaf 65425170161703)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 70926620696633)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 35738356244535))) (.fork (.fork (leaf 69823350956091) (leaf 69823350956087)) (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 70922862567481) (leaf 70922862567457)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042086981) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (leaf 56630687948871)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 52232641437767) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391239) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 44535523156043))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 44535523155985)) (.fork (leaf 831958574674898568059919335440) (.fork (leaf 4342097) (leaf 50033618231379)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4391251)) (.fork (leaf 64327135158293) (.fork (leaf 48933972254741) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709)) (.fork (leaf 4391253) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 66526426882133)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 851768033450251791294591041608))) (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 51133398294605) (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468))))) (.fork (.fork (.fork (leaf 4391261) (leaf 69825364451415)) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 124801348558915) (leaf 124802288115811)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 886434585716887172541300916262) (leaf 4260199)))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4227433) (leaf 4260201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 67627146567723)) (.fork (leaf 59930564993069) (leaf 59930162339885))) (.fork (.fork (leaf 4334095) (leaf 64329148555347)) (.fork (leaf 64329148555315) (.fork (leaf 67627683438643) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 64328208916533)))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 4358517)))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975260727)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 66528306077785) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 4227449) (leaf 4260217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683))))) (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551)))) (.fork (.fork (leaf 70927023824959) (leaf 69827243728959)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 950815326183445870738781503552) (.fork (leaf 4358529) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 78624276406403)))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 970595771292620742025836265480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912455172233) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 88520417992845)))))) (.fork (.fork (.fork (.fork (leaf 88520417992841) (leaf 79724190703633)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (leaf 4571541))) (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4473239)) (.fork (leaf 4522391) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 88521357615247) (leaf 105014166282395)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 4538785)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4555175) (leaf 128105521160329))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 103915460059181))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131403384971407)) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602810945587) (.fork (leaf 1074605100974805312646807699506) (leaf 4473267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702591025331) (leaf 134702591025205)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4473269))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 1089462195056333739222426124344)) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 1089445269836591205483652775992) (leaf 141303955857593)))) (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4522425) (.fork (leaf 4555193) (leaf 4571577)))))) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4555199)))) (.fork (.fork (leaf 106115691421881) (leaf 141300197744829)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744825) (leaf 106115288670369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)))))) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 128107668906121) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 123709622460617) (leaf 132506789224649))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 4473301) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)) (.fork (leaf 4473303) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 122610379350171)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 141304224555229) (leaf 4489693)))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4587999)))) (.fork (.fork (leaf 123710025212065) (leaf 123709890896033)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606032564323) (leaf 133605898084451)) (.fork (leaf 133605897822307) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 131407277777123) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4506089))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590573)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))) (.fork (.fork (leaf 4506095) (leaf 132507192074449)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 133605898215603)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 4522485) (leaf 136905775538391)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 1242968575382764907675556167798) (leaf 4407799))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 136905775456441) (leaf 136905641238713))) (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221737177874552) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2105473) (leaf 99515533533201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000722780211) (leaf 138003004481621))) (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 1335307)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11677319203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 548899)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 131953475846196) (leaf 136351522422836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 136355548954736) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2727947) (leaf 3088395)))))) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3530891) (.fork (leaf 3678347) (leaf 3940491)))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169867) (.fork (leaf 18858770448) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 23019520016)) (.fork (leaf 25301221392) (.fork (leaf 32280543248) (leaf 33354285072)))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088531) (leaf 3137683)) (.fork (leaf 3285139) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4169875))))) (.fork (.fork (.fork (leaf 18321965080) (leaf 19127271448)) (.fork (leaf 19932577816) (.fork (leaf 20737884184) (leaf 20872101912)))) (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 23959109656) (leaf 24093327384)))))) (.fork (.fork (.fork (.fork (leaf 25301286936) (leaf 25703940120)) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 30133125144)))) (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3285027) (leaf 3285155))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3678371)) (.fork (leaf 3940515) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 19932807220)))))) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 17516986432)))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (.fork (leaf 25301614656) (leaf 26912227392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29328146496) (leaf 32280936512)) (.fork (leaf 33354678336) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (.fork (leaf 2809923) (leaf 3088451)))) (.fork (.fork (leaf 3088579) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3530947) (leaf 3678403)))))) (.fork (.fork (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 17517051976) (.fork (leaf 18322358344) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 22348890184) (leaf 25301680200)))) (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 28791341128) (.fork (leaf 28925558856) (leaf 29328212040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133518408) (leaf 32281002056)) (.fork (leaf 33354743880) (leaf 34160050248))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 25301729358) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 31073091662) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 32281100372)))))) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 26912407638)))) (.fork (.fork (leaf 33354858582) (leaf 17517379696)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 20201734256) (leaf 20738605168)) (.fork (leaf 20872822896) (.fork (leaf 21543911536) (leaf 22349217904)))) (.fork (.fork (leaf 22483435632) (leaf 23020306544)) (.fork (leaf 25302007920) (.fork (leaf 26912620656) (leaf 28925886576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 31073370224))) (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18322751608))))) (.fork (.fork (.fork (leaf 19933364344) (leaf 21543977080)) (.fork (leaf 22349283448) (.fork (leaf 25704726648) (leaf 26912686200)))) (.fork (.fork (leaf 29328605304) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 17517478012)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 21544009852) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 25302106236))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 31073468540) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [2416720113589386319141960028167,186104251986542214890497126556064026632,36348583872420101510567642270797836,337644682622688423273183280481670402061,337644439144631823594504201035474407439,20771693305280312827445610525757459,186104251986542214890497141950568992789,186104251986539797038821883895200616470,43974660955555465882030788471492631,4476666847251496850742612987928,25152079700950013291950002081042457,180786690887054981592196098807461842970,22717804197570936019325552790081564,43567507215594198805125342282715170,206045106109574001498458168018311352355,32886730854116157514563312765433374896712696565799,36348583891762914624401709066096682,25151990491887668129870123727786029,329669314529127012267222960764056244270,40161567950068951842328705229721649,334986226631124635566015799560618381362,249914984625695158228618696732784169011,2177945403340812686520137377560824216293428,204715716399240931661029344854877540414,43567269502090665129625028923592768,20771653696034759424101890259423298,186104251986542214742670987781759832131,20203191553824763773782839824879691,4753999269073820604872522731596,22717804196366732980586532435136590,142012026959,3169205089899514502266808701008,334986226631124635566015735788138664017,140940972114,145237708883,143085244500,110339657814,297766625527204496884829708158133866583,337644439194149424428049649083057311834,41216362200273177183272971102195805,337644682622678749505226878858565652575,24989711405599679413259709092335713,147387617378,42269670743487100654289191162679399,2951377208353343733151826251880,149531234409,129667010666,146314006635,139865002092,136650199150,212692057483959033993285391561339703407,310727143239329597863497841,310729357443093595971653747,133428187253,3347527697054309484932488564854,129667797112,334985983202574757716887362800646361209,159516447083345077272912675471578501242,3288099320137791868688260272251,3288099321908733349556975439996,30506011848043778176203174583111806,232140323415797669238149248,1393956765137815488747451103605635253276803,212692057929625910616795628322530791570,6154882267793533346930356730734165266135311712500276596885,311059879040742439877716464795069845655,39674790119581311752153971198857369,33208120983179205939354,20528096407647412101169656234512540,20202993461656632660168403024515238,160191122384636960750403366699757211823,25962752021863400093065534578921648,19797345269583599251689457998794937,408123902059121738862393850217407231190143658032299478584337371409,36600988642528737661249,45200453864119479017778571668486270185622900774081697569608020,90621219900544957002248549313181153279885924503897,35569592367029250036058,180786690887016294932716542378822078811,162181475219470175152569332468890636642,20528264717921630841987060077302120,26123706422601350320490,1838055601256762775962258761731747416235657623413585698031795587323240896887820656,149555675062923970888701316846254199153,165508114913033589042080036710906237309,694494260387797326660819642202562079400359524678767020,3033293516637715687455053237864036550019512554986118566647520994562477,170160007250068168348747534942336389551,265862476172014914599720371987679809968,370275087480189901426199986160151847502433214776383154213102031299,26936109646286007343011323707789764,220668399459944399538034935507264639431,43162096766047774152942870219264456,18824304655741567259948039819170250,24989711368122979023220606944547276,27499590739130243844827522408549533439114507045220839267052664316551795171,123349823369178322212313692373864241838510139132398789343687914501383222123962607759102463]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 545483346617155642426072086791929777846608581331162435758532432089769854452256843082757511334163401266370753448030464042480582057075030479023842582366261066236072390973048126421053068182360988412269981761460161390491571938099493048785728784812063997577752496275189666005653369542232724410769141231746669127150421230578489163745155553911813798306579789071457192366543763154956040653179443570583287775799798974156515742657688396952200062858087778016676775516949489011191912272858591825488899851895074929841553487323805370577391065909388900541233603596998959270299647425146139455066788534106455030989800879687327040977259391424543978393553674350899181802304539343550311389772282614731578193734285508266826527353731860043572417095534977270592167065928250002037223631571634382525696741538633866953675167619459541081321195162469871201814692967284112110483041373760204923832214376530018185156580344711454005496134423598870620851391392703946491294970557559489288072429077989367059025415703781430790844200375912228326793560531735198990935316774127661145868927395184379948572188073494115512717283285556022127128447270981720278904674617963667830558187318222345725837163466481735543704476799702282051408728581777441787877805697323537807168879608554455458775183973499558311813835855001360762416926994283149408613845039668224411251995600902067473778910578417655619131998838616406219058268311717029822460401286872107247958464675795976994170862909565642127704807860122492743983401124278601158514910017686102676710742617813600523104801711931883125136841380337659377461777248069061982466980375789949418333896438159473688242609836020987999415217671205077875105609368429137773366296715535494865286032933496442830522182725954763455113429570259881555612120588674082907836093368425553944246052930761285829295656462413761892457662715503146989788658516743934951365495914887561359773703961600518336336383106614107986871089489289050115598520144122292695728190291414095632821852682361969197475716901925180594051793627104955515380554971767183237030474483296685662708844499412193772181538126334025493492039928547743936796199079326061663378904683121577635291142710331525964756793274761720159925083608645017871870753157010999467759126286593513212867760434871367104942040329964964093522350839487356912750605215022362812053782737326608192760449951378667981312466531703903258272060101827759919338512580877329142619150438589636008371937197042916336208924471591300080016387310728742829205488680847541123721790371045361471004697012446945690814668073487466442741278006977873318391743272642417856220325185599637451676153511745063692152903051733342606418020624969043593231005776315535633714937345604823780363273414155946427628800060033895268987995509477237376346860752904622205077084425262330701673058576031721586382643126464958757900762031045688957955861935568174441556645503304739846424026895908175716369727418013868136433713160617962008445478757305195068181840193576740059825408757205391413871072362222136683758310189954452380352183604187991540058155423091561076363970995099391935508848646448851193162936743905819871878360125655768467528282487149016954562663385441656239323637364192673994846155063784702387078072377217891187213259776332218267730699446409622139838326)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290127,2177966007916359039027399922791764577489488,43242750948432238402841872903017059,33207904783999414309841,285803329997958015855437189731939980243,337644439144637868223602263186231661525,24649494089877461479490614969239760935414973380302683350276806287856465405475006026710,215853706329770883851402801295139375994130246596175914978185152134267944696547764772901847,203917948529947878969593431113292717724230410103166636918280974138650146398456961973720024,200934009111483730920645024498972878194024320854448434675202881502465515476367009286034393,191982190856091288099299156315376007296761538242520759987310575896796696217527559596905434,1898643864738890218983207851237196584862384284238045321694798623960456040139218079060058018779,3723878398533908730527130325982,204715715329584574506237204186199102433,265862476172014914599720371986606068706,285803329829594543882776625237187826659,329669314529127012267078777397937968100,212690516010896621932307325074059301863,38182348963055150469340313706390057737955487596324880658339711795893043349720338077628370214482185161412228256745,2911758290802637286683556647914,4575694797429831507103958143981,22717804197572706780649241734026222,337644439114907962696301496089840587759,568961336658226705630724336280419932733465934837539803680384017769180928560891879988557029527537015952369,40242836246231324739646833957540850,4437082994599965164110731023347,36348465030176330186136438178845685,69452720729527965731146636766414245181479551772342466702691967049202790248080086260767788393155367927,2341300881777161219535163002771723456517112,25962752089563983807211123655054330,4536095224758220198756466627579,4952060006904763897976056321020,28801675310632249060991429987374079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5903783049977562378472357568982268056626793663670275670892534945465972948034683968530041834264595176890436786619592210100166535596459830481548515460198050836992155158352393012087654697333287704002515256505986971545728101365489684736795872621704910771286954126774983710468619096879473228294715494719452107860069138597805560968698824623444891693998280295740869811691507490251800074504818953944872139556391178600699642253226708175311001247721217430025344324107130813419256975350111836193538896543345763028623650646107992212830686643391517534934844487026895385200356257317243600088718569727534649704724904394256011387980009187290622275461157559376188474552869672723240420226073073611449684303676147832480153049682731857770522929154897815024647664379784966915858294311868098375282893541950557595068179802430022017298839042806235620751720851202715299476126477275132238758176244463314937715563112680846799428404377541543741348757265475434113069870109698985598571099186622198955652887437956561971151309324628743596994574393820483762028867247418520673107736196440408170116965428856535650346536201485894387319776882881006533092086692852437405314978281043461255801003522233080096499856906670696790045020042593704728549943018474005383973842811519970615089859193257047781465318996734125191786368808965483794706826210454106127743696693563080107459937016923749851192251288274951869595779516296295137321349381253283808519200230843450453597214277416889395450502338144996995707417253708979484349294941474941293244596591055627952388894182333137345702127314874304540404088217281845126704617302444668643890389963714079478935112957609871774640674192314559839728496205726287510129950271421907598859312042366242764766988385326118301585747502301829959999096498789024821508660524598689074895828241682052724965598354043933662682807190330538020886241203963145957511215519635084667343881531596474361945787662760532407436485649449225968527612591339557527938884957485336671146326632749906720369169474342972852560418351249703642037489590971823936337692381617595245010511042835475220316510696383994376789095377803444343453611085215408657795954434007922009259452733429038039045537441429452768656275452020832994745558284639391236079645196057417823922806133043275936427077368344380878924830286784027074884457780854141728196888807766716165347711336371484183319121599853221183444495499780154078673620631526450079744873030020498901429607677734048274881355950990681102283116767865319682549922379968474926293796211121179512269008161549083295665159754572356840413141594585087780799247341577962109296165421779258938245350565665165118144172883251879271474450089957545078627224392240030343188230386046754726632138809663419018729495253639323764960124355164241847817184886182043356475979733042260317983682524576437426216155588741182305458265141451688522873344141796346021557448013655625099385818241398388879312400309571115493987657898306549639919044277095343536804708440792060724600406305397948532713051332137322340424861894540)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [41657524977320113908159717963498964063937754141696,3961659608259324773984574608387,42594189297145527381072347183256581,24528077284116666372149050842159775170168984479302787435937851745906434994673169830923,127618220568187833417452039377167062030,329669314529129430118844100839923422224,2177964678688214697677821434996383518561299,277024464282164803907869520748482370953939540028867219669629915945526970206670766813058068,329669314529127012267078770800868201493,44542568424457712653901311507502103,2753282619418823563321563878424,160190229542621812932054165234733814817,372204367044940739490769006057225262116,3008971446518244809508131710112275504811398117712729901156836705060603686117545001,2562387610757273638353553059442701878214520350267886223844313591371855690890423334048386593155615237255840895969351799850,999813279286761791826310117152228161210990778504025135,914780033428878521755695561808149865862195,914780033428878536263248119037070944769077,273045878390886510770626462763307804233135890822488437930106204130381694230570499808793655,30506011848043777671793419247850555,2373977959347879584934389398718513078211646,148460835904,41216362196644038415060470910030914,24015571422417713554258430401975365,26936099741556029352577140663915593,30506011848043777960030392468935755,271056585445269075660570034613113531137791990460808578772743611019226678495148967670682701,206045106109543777467506061348937241679,25962752096817538833002882751960148,42837340469862738669863241236419673,5268800961895575607762986800220,43486615319706200879726026239841375,272548555154498435587036181357553993658093358913200621925065002949906156986186567797281892,274537848100137582155657710350141277018495183516390012794826858857478794974236701299414117,45110475893359959425771834543510633,45434994447018386152554990564086890,138791326827,138792375404,138790016109,138790802542,138791851119,41944676733798531495709248820712560,41944914447302065171209562179834993,139867100275,42269195287456958222492404841288820,145238234229,145238627446,145238758519,145240069240,269067292499608217633383404778133237512332241616109656190582492315236418254470232804529273,269067292499629929091948505620526247777390165857619187902981755111654040507098834168550522,271056585445247364202004933770720520872734066219299047060344348222809056242520366306661500,44218049870799285927118155486925949,140937827455,140938351744,142012093569,42918232394773811676058716882441346,5239090400952726481165407818883,42918707850803954107855503203832964,143085311109,143087146118,143085048967,143084983433,143085180042,143085573259,143086752908,143087015053,143087408270,43242988661935772078342186262140047,144159577233,5318318563466990818758951769234,147385390227,147386504340,147386438805,147386045590,147385914519,147384341656,147384407193,147385324698,147385521307,147386373276,147387552925,148457952414,148461098143,148461032609,148457886882,275035171336525657339247991755895087593537715425677828799868060037954332218620633310925987,44867086978116139380684467528078500,149531694245,149534315686,149532218535,277024464282186515366434621590875381218997464270376751382029178741944592459299368177079464,150607008937,150605436074,150605567147,150606746796,279013757227803950476491049741069654314341364632056610539391771853099608194720900315190445,279013757227825661935056150583462664579399288873566142251791034649517230447349501679211694,42269848960903835281478738002482351,42594367514562262008261894023058608,43243404621879115461828206064211121,43567923175537542188611362084787378,132933509403897990269499990891456271539,159518069715737120298897820064782914740,127616597381139409817474135336864093365,167493437809288859307717168816780907702,103692116287458867488220423915234006199,43162037289307330768059620097660088,151544324373458365521513712977047196857,42189689927937241304551167257416890,152873552389052739874658866889665287355,44217990394058842542234905365320892,44867027501375695995801217406473405,156865131292377609901809105535169205438,25963197756440607443559670334100671,215853706329772697409540779589058119145675561003777134222918991045762918831837400273097920,26936753373896771997326899487872193,1898643864738905046703672689033179044348377775565791115035263714219478514713160417927617418434,36672854840490146402280107889759427,26936753365434291260024493385880772,2931520601028285667213412930757,37159692081219339868212979138925766,26936753373896771997326893313594567,32291636424574613711617968346076360,3169281252668908119266956416201,3169281252668872081673844430026,2852329916837526664636671988939,4437086614293784211702045217996,4437086614293820249297304687821,3723878398533908730527935632590,3723878398533872701730916668623,3723878398533908756916214699216,3723869935610413541557664486609,4417277155518394959670354580690,2674044787859293618926168249555,4753961791930654664802058638548,4753999269073784576075503768789,3941850147122770305940413682902,3307908780684068547398021354711,2753282622960706511864854680792,2733473164185317259833700914393,4991683760158784831759117456602,4991683760158820860556136420571,4357848779192263241168394654940,4357781079346364821934611109085,4357848780225334956889704502494,3723878398533908756920509666527,2931567749578026538715247285472,2931509719957967308410813945057,216680227991626146631373964474400740578,3327718239459457803827758503139,3882383085170482968103345067236,4991683760158820886948711503077,4575694797429831507103957062886,215350837716757361801984392577199215847,3565412400770423373424914339048,3288099321908733349558586053865,3288099321908679299764377228522,3684259481425906158219733636331,4753999269073820613670764811500,4753999269073820613670763238637,4575714142308998702820921644270,4575714142308998702819847902447,4753999269073820613668615754992,4892646137688395506226247963889,4120096588261364548656664417522,4971874301531059630702224676083,4971874301383395579727426819316,3446574990340905884941785371893,4714380351523042100809141458166,4734189810298395324043813131511,4833217761362263787724288038136,3684259480983130226464554358009,3406956073380423191238185063674,4437086614293820240499064182011,4437086614293820249297305212156,4437086614293820249295157204221,3803107770416750586911036282110,3169281252668908119269104424191,3307908780684086572791647114496,2931567749577900431328611144961,2931567749578026538715785073922,2931567749578026538715784156419,2931567748397308810611199841540,4476666848432160529054062220549,4753981135186490356633856152839,4753981135186526394226968139016,40891843652658051479112226904380681,40891873368057206489992163032306954,40891873368057206489992155247580427,25962752096817538851015082238055692,30506011848043777960030395153749262,4549711394572603867728902718383357571207632144,354244615838900883189965544579389297945,2896650335649181557428597256690425469670682,30506011848043778176203183173145883,38944454997077481061004461380474140,38944771949623418457329287430149405,310727142518753657482908958,265862476172014914599450145013847561503,34238985495089327314007140776121634,7239232804119049745371730425634590856876680098575943128531986326590765,2232717763825651190662374250668486588879242186031747187234515902378696716311698106038729413935,303082807244587407241764982834264806705,36997413005813602061590891610772787,37484250257423127868046414793086260,265863855375867962913309200399693518133,372203474579307724337596985681841820983,3288214172222996153545508918584,674819483464267656509252844553505227624992929519532802726492074243674245194726779196189021437068923316189622100399420,3479275619725248328983523385117586881175983422,12163171762660447947238513916862617852124649401321390511424,38944762012251852933385782236812609,329669314529127008725412001644814013762,1225154777422518482705378973963418732336455,253903155390880393487528392234463106376,38944762046103104066194100110497100,212690516020836410021178806148493481293,212690516020761455292052988652118086990,285799435577226783487580343066581996879,337644439134734347909319220987038668112,38944762012252443301271329315493203,1341079759840499971006083916684386130050996685400184148,22658934746913373379651392106468664185247765845,18290423935186788787812979254442081713655280862962954234675315125918049662202719482598820851848535,849445816059123958796401291844090178442586,4282233127266247505560042566729314347337979227,4437086614293784194105561027932,160190229374238994456246301436775503198,1937304864022783765156811261900865477808467485381319824735,21410109336719332861214943151164139838624240993,3961659608259324773984574412141,2236791835778194181945452666376124258399149397349588874079443110142099974140216704228978169198,2232717765525731069487395807863749221179464706721955405098435138952144726587910731928636069247,106066052055253374378616006709090222466923001871917217854330355,4660951429520617020313016860184201407119434947449083879429354444667049175185261322996800709151816697409279476,89994808340570827677623193737576812433005049207860741767173621,2285680699210221848015895362897949334264384638797571344094710480926605125334536785177379706359,305325963217623212414926723840206007928999238502028792,2662033696037152139917414928366724990496119965181836182740492970938126852982901203130942267651460519428660961283163317828850399942143]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11148908595700693953176496093749873286407086287142117586580485971746949503420658310907538650956562434491928667356822030451507200831296291368975634685853034868886896425083106146557376830089454104357626160670353643750581739221470672414550019416360497358302739070455563829060439623427331116553368426870908953993685800901840924604291450630912888310329492148711377433633680758980304632415389079383579196367344728402945930165828448473950112962153468160506375257704926729777920630469353285389128086437663490346465377082036706948096155090384900740689958893146468220746006899232169563927034412078077989402756258731287711352605495282707988657548360952117044176462378113890906671875414270855644580574367918512481585800754496235492602218777544007093299282088502139821362169528507801061639948425873986325032425372568363567825017348484016446836788321927531191183169011636360362262845789832310260530946844181737065066988057043092502236670449502789472178172411413694310830547364894938953268795460942076061568526599471348857516871456880230106574909663567577761024329736113709422151043070535805419778600968251654929743760651510538539943906076574952050992832634585112888210465192356552768941666786992384590291090844860239914439034033022093476580469241093661251003794074711092507305381546338925795853399920074261220176657064595113489430438536282649600215292164762404929024858516153887441225615669535632023617047969287832986652651066108815233580293584758815499735802025606108944207047171085522883222230030990134930042573772880642338735468034683534858824150753833917161649924770665339874094560979030799405970906216768809121028686463654128651626782485543129916660573888681120470437675627369071936553548642562010803333113880151795097458704569828189821963310892939691981098302202286166524509618641040260086453758615539559247977927125299454957101736250523417677851921984976861991723892494833844333833192152998803424034004762845033256094526011315263690157431672706821099693119022187659825330116253232462818403511756876136254230115021619059628456148177884837164388474173735304933210280982426120609519294987108370632435627615671596031747585672131535126828506196890464011216380091766116517109192966211881590680964047262778590706699836548595248916673475813854899148168377420563389828535715183418006963251701218169545049739606176599256143815380139048170325449319407364797039274787822028619203487643279540651543971524555623496279942345588476854060972589868822655952113606768983216008525393577922545959663222613845984848225244524987802780895313619952243784260171155847528414505806996177268139347613955703072312488037806903325195351680395077318893941049631781999093003855912269823714597156953881503174034540614673558730608307677151726912302366302184992434631523930510869688893929270460477424476114793605144669557173982554197581248182401636493789709010103314901244098931556143123283232670615366003396106439877090961177137819037280204525754637275606021230890252360352161056709650453711251125237005984352665612732124037152354538222049650155282858872069262879673217271657797671933872130073434421446665076037617557426085734396961424865556988426712065923536420356778453537785237051213232636164406108375290971578706624652832832866948359946329779491063394336597569431847427092445040351892593343743554515665458048629694799455125771742412170444419758888818589600976331738682002629870601076670891027849828416844882789090953929863802338989762105969995362173265830173141153970145601947594541438030599534653407988602875994211160661733295214142492531778861373861214166817403270520917611279604662241984542739955046180977882172689938776330037730761190634664152855747401776841822672749104565889281806154175014968935555336602949246504956508482361662823149909232084092479093916085767161979970913249922883896956245706545243240476475748644342070043247812028069754518548904229374257081976118512959089083877714330661888618732135725949580377611222387649734886892949115254707667164609118345)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [253903155390880393487528392235268412954,38944762046103104012139907586725421,2880193821469335973430541766318724724397719,37484091789007808107531414598555308,69453588567981377546683205070856234514316765059409164158474019519396326463020072170350844950647773124,1341079759528382104999911124498852189135359725388961736,40891873363221060489695665292318665,307072032922867508349105476205824907211,69452820882447731103607361682362585874871134603116589390052502301170916589026652723964738746246600653,25962752021863695313050305719441358,38944762046106646003185838929745871,29288928597150031582962950339631056,10074067314483781539354205262143111685994717684117186969542007641757239500157489560070285063023025930905950161,40891873368057206489985562741315538,26286993318060046824709804441835475,204715715834672574343773432228915320788,337644439194149425165919412031439378389,265862475865002155865607695309296113622,82525731952869260406535588264820756813859239466019221958343262910963271497636247250597557791427042508481417549783,24015403003335005581424214561462233,8141586134879372922817173994998779313848241154857617168350,36997412994932088985341109347817440,40891873368057206489992157663500257,3288099320875715681430851164130,337644682622694467902191211262225815524,285803329859305104825625751834766809061,253903155390880391863926667978708064230,265862476172013705378482625205320030183,27748545081548683731161803732522986,227315350190570389639691804869464365035,4753999269073712500858944395245,180786690887019922300633359198328100847,24014927634359181999515117696554993,40891873368057206490011954241607666,1034926186941958572885951523666503780458912659929081822187086016201862690493941317259663349748,353595011675925481313622101479824365557,341258444614200906683808091031364788934652587824748535,2931567749430452586125570873337,24528077284116666372149051846496052832037906693029095149164478322283306108918691895291,24015403015424263777570506307540988,36348613616830967308897256181635070,36348613544294975482219330707953663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8920694864213772528892259202373065761736041239729994105243146016391648155940666298861476072978078097706855543754843949537439884455407351506094191924903263737522481619389265349955008081014298856985748966778202658367786900931764932072072509439481496137268940852190318832580635379123771300799738626672751787283064460824487516228912009619277837556484998454347250499677633556476997158352313726934791154295505518776598481691625736331328509669267625551702121989094160557824796380009568008181470248008397523895607743062648718311388474681968152205716247824245313446583043208648289802558791698508092927910935277942801242992537763660890651155427240361999692423639884098522748457804044962439621058008173569213724999420345747696772050342157828939085572659015305908500275163979341422527555062283066686908058027444485861227233359465959335604025038343698359435320889608461999164579776904973563174290930305709789543874518262634406510792583363122272345186623919087689847459329254576314480277129818174154516742031291021629489083498525525938083572467018513731053174086634111731835148300576738022457515758198501442066493769503863932018394323825363975543771155826449147880398675297107129950278072120303761305607815798341430305276467059270546670447689547764125173500675091084459772638439650616793096018961998560760992882652169147293526876076376256461329377481031892339981056469326641906024573105131175476243163408137396415196550548620118736653148855799207277958050406850244625698632327023656207525073406945333249801320503350702684786947092099624831632167141767919737588087928633254389412359097542852236376479961598276864202604392735645189519224044404695228603519668025095620286911717746166729588815632755841350908095425417327136695878099225458050299680655323569513859568444208664176511049067295791784290384336837265675046261348851082122948526131014195377788647867029310828120256229648425540548366660841154438051967332224942761452279147882717339609779537112722755018221344467775440606096540717911271327130708538005842111557865544556617614335444590706246244434738966820685697382591058204868793190989459449686936940052939485148063797344565301075607356907430300857683853637779646386646613672301239769856162778197893270611691734189019898761535408930307707040575480327334335544459436295901965311231201179898250479418708968110731957424414222543805094088925813312816795066353204224548170315458259992277916593598559042269128198852875767629963764936014984978712857227574764698517781322615647502465165670914946143931577041972779918335105270723029376398828556268975948031873102621868608207033863906857453108974065826529417382809612052662962240510856376769625308068322823775965056541496749462083642884427692519228939552769448750850040832589157063875853294233864617747705353187949494309379966279191807392087393524360453766199780905467360563924784523436248928901258384328871904939421331001981902889773349459124797625068381231001199799910094800821729777030)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36348613616830967416983647238526976,18323798718695330988914440567154007323913361287848969694042169305939733166533370811590434514638849,4660931269904193168451826435218462186165980757226664110361399312138006446954835443759275531639755986910156804,30506011840789780518643240049317893,2901980534962489597410538748409165874567174,337644682622678750243096641806947719175,212690516020836418285482280756957943816,1677031148742631301095789977472634523883530,2765985240045063563448456260643141984327693,2931567750906282192812317612046,36348613611995263976402144514283536,329669314529127008725411999445253888018,25962742118343085792008941171906581,329669314647975300667699457731209992217,329669071219445975590522201567422584858,329669071219445975590828439737497819164,204715715527663444600999124053932513309,11330096293040006539402480719477573655202961448,1034939117892732813243817368548172643624371503115155568175768282079674291722367745953233999913,1595459959802725429652189596414422045134519129371416619,38944762012252443247225932884711468,568956688216346062183766736624724554566228668981491044867629097852135108849763217694086389063023478282286,1030085803425866628615685380145,11683460271360928952060639893887028,1768273562799984725336670329115563320395897261658167278936116358219640518603775429110497646645,138253991962742876746046859520825104439,4660893189867873036448180332313020360980492758848165987370857654021571811081961305254261772481286432951998520,79197345849,269408099157023010857464874322448136472502234062624831,2765985240045132897769147393483157471631424,25962128096455789640779783964760130,285803329829580036330057194135986018372,303083537579696609788990885333387450437,329669314647975300667573350337057658952,186104251986539796595883853344057595978,36348583901434321181318742463748172,181245383063859461870383145730450198027520330602576,993845963730354090201080174089524756296421469681981521,204715715884256666982841400419165542483,42090544034732784305106650596962344783781367223638403182173985659021754313622441202643943860513713493465893017686,3169205089899388377286107469912,22068687852419423748623281525495898,4437086614293784194079521806427,2955855452891219284331233362420004831600162777672591408931316236457354743909519903870797825149158776171786910393691736530358949222498,42090544034732784305106650596962344783781367223638403182173988652177107567311617683790481263461373777612759996515,3723877189608053087101741963365,24016086405474498940258565040117863,8478221253777267206093351883146630296570851353522643373119046178494501017091544277915385387391080,24015403015424706445376282910922859,42090544034732784305106650596962344783781367223638403182173988652177107616312278520405613956820313382896107886700,4437078158896686718790319642735,2700651024622568841397317967286723029670000,24014927634359181999515119844038770,344805736732530969027433681690315528468736960296045813680521875000558677303596028122589601581123678693014881456724084,25962752021862366931282223063636087,212690516020836410021160769758677702776,24015571422416532836517127920326779,24014917718748576448615305640974460,196739779833647096794409754901029820542,24015571421209230582608956893567104,30506011848043778176200975827376257,206045106139284562441307294615890335875,25962742186043669632272908510730372,353584951561122601090581810463697344646,25962752089563983933305310782462087,206045106198746787804854419809362548873,25963197680277837977869680838187147,42090544034732784305106650596962344783781367223638403182173988652177107561867099813055465848047344029907449649295,231768049894885869958944420047995488812057833931370985722078090102589340741134515968252048,350936555684355638941192705867319154834,329669314647975301553575556216891381907,24015403004542750683297541253535893,2824648595312893698272736720407064809215893178745207184329681429041735020880264006694686981792183820968103425303273117850,24014927634358739277657348667316379,24014927634359919941346655232825500,180789044280397931634582743388680099998,24014897915335315691232747059419296,206045106109574001941288112178397485217,25962752096817538760938691644266659,2341309521597240974910751986740209737210023,212690516010925636152086164764332398760,351586159847331051444157930458828609705,38182550829012299155496851495544462527755637819937023560141099278652503096731094313215469375369517872109930518698,359053624936848659371366574,41468604950067456088243,25962128092829455029901055595911349,455767690506018993347860664,2703702151933648721566110947513,24015403004542750683273349849847994,2693930422095688636439908980925,389921727209222500266753248382069010722102865963069437845642565264358357702849,389921727209222500266753248386088363232214834294360986492795070052027232000198,25962752021862366931282220647487688,24014917728420573355390289171454155,2765985240045063544105643363012635304302797,2931567749135250637747737106639,10074067314483781539354205262143113495246112017182740462838648402505799707500999960704098179547776054548601040,38944762046103104012124512275962065,238233251842223157278314806235423355691161884508183629421672988544278151692321764885502162,28315135193648142646317009315633363,329669314608361220001169399044191557846,22068687851210498055109441380161751,206045106109543777467506034965490145496,2177954044864248418350395662832740449392858,30506001937269170889537466087020763,303082807254490927555939795688977864924,38944762012252443247195142530570462,59463573672597853981112356173369148333886686391015804340803807,2700651025271695116663889076865795320355040,8478115311492220483269212653260274884818134806386158603765727779071332393966290062407973573073122,2986071227274720587758683976310172795222191059919085732509319254921192251419959216396736407620535250868220991496540756197,26449272401929003310474641363015910,40242836246231619959596413208762600,329669071140206928168818579449109289193,269412849394183482057630422354510742272736904391792875,36348613544294975410161736666749165,112497825749077833014131803464053098886557636612058702289574128,24015571418791378817263514471897331,38944732301690467236285229141334260,40891804034950016888066559675472117,116933333969600480352173641170382078465030152788214,303082807343626238195071916825347627256,40242836246230291289558373325347065,3169272790188170816862733474043,329668097535028352350492895297073060092,30505942512520360158487805540702461,5387822154583283352093532559614,329669314529127012267511116365095770368,14274088619335996136739944808491782799710492932,329669071140206931710737561194981759240,40242806545342525758679089252145419,40242766921589419978316412020594957,38782482925964897216424686163695886,265862475835275876673440246468148992272,11062503686205093260427672151650747025093368081,354244615838900884223001227105633671442,10294117755913032754580833116599422224857139180696189760150093680396450446607853140160829337183025594504419607,4753995645838190659735691204888,216672439516622949071969156922716821786,285803573386873259675482277098955413787,25962762000337853134059480454011164,212690516010925636151978054180261370142,30506011848043777960030401059363103,346270789683889104256390365249716525345,42269383506330724808859309045881125,30505942510100884917547477791119654,365738052524365536108956921743516823302685571783480567410716845933587475299279140421655424926087707413481390071716145,10128663332319808671476712543820917284945475548024350359449127951946171587575934874855174561830262059485468985,30506011848043777960023795399170362,180786690887054981149402183444394678633,42269383506330724898931301593291130,679729252646174043178708200587991822125026240971933813720312980872488494318517317068072412252602675769817803830434244,82974762285909917380123772812540904846162229040029571355804065104707326066316109301998288538386858676883317430767,136649415152,2253088123588870070635600231883399283687561144498916364084532233736935024538323397878445349362,43832941087319783905779,78315253877843148377487664645373237982811414379983645750107390524113455964814482619267005939871275648336179403263]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 144269710360398704021496698338675966166077300667093371194617328584530670560013992490966601244147109680796730242689417984345942389573740488878728564028607349010799288383670814290692667754657011716387416171197919837385525015432660237414395928759020691318584609231259064576983472779786148401792722464567931496197621891207372756968304927968067169725175062809535863887290246921520553055774467292812776519879468471506073906685451450872280492152143647650538988867209580283198058514571298494266643715841968787954660031852150877931422524656747140076253418947494176771878463529279187128187818244068073667542728063348479256983116879390428453639461886963061355348918775583235880480034786382320484197459121215465171172964707036046359641586015958516176484418435649846491688587508936543676028682963843260006433977113853162608924124170618704606940140425927107322595650339372742191025141769784082633876853623792494300969652444315732583433864309175689928523053021843552753250939209569480128251984181082966620781918265540282948689269881961793676372661264463134216624475694552917948049833986745309788931970710870554024548767739108136802254267808609312265937393601322454234106297538099527544103040553486524591661712247272867144527316821957930354222621631913198957935816222854271796528922524836465372667004998166624490186044848290464841280061600797468636527597730881002626526873716952101986927639028239267513285704914223225884077473372268451301144082547192954078644824143343627935860562926396798919775152167051709428227016140334041314742722195834587084848427791009191880595833791704646223623771819414985610459758338967435339934709650474465884548457951568403905304749739939360084690394807911711008143197668118347695106562862164111410056674525367403307582419725897951275853824838373234475551679020992244837397450398067200154682405705162705224060203744525914439136429370762566604839445198025899943817473373680458639902278323422263257267178006264007211938723995072516151146691409377647525162480362780907065564506972831035145802182487059122592680709841255448210549837857818418480523860597894736025384227851567292958271138778857472412345204572074531256676359542132166819490745716624652340009492252205794992452420744479513000310375996183499165735621052939999593482542478846058866511189589377951639243205093698884838122522506172927131226554923579861232087213886415161725689968634128290136179869846754954724286951938943855383687099367409133963969517478334724741737914142466560793066281896481368794640357829980222886534163369115975595096934710078814877921652673932770720720289988931242127150769830159513534166858002316405806664955927087557853307763717265208123861524870469091350614289294485600386862167290183943270976968890699690632672381293507823639743022653416338156330110996266754763303562990506589706306076603264004505501116376390297246852931533509845074408191002555105358913731061767690579175659618590763206504682595873746397435631367262281083932335055593896256851490846494733199928405997534196005322093259733258553061361689179158558386704445398151657471298105129208667969902537666027224794996104017611802039221049462083798561018171878783747131211678238443423987405484182730075106769007564237986730403242808773026935473188484501841038820553886923554594997030205249537780602971456063124747051264783201199328355005930592525552667621617960476180335335457624408084259274237665966313281576357207403513839892029042111840697215419424027430048908531082396913873504577473047962614236856)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [33573947999607879489991490269768429661204406213057738823170219117691426573072396819060,359057019408000589192338058,10129093363310306809887626492462851578316632350166802251918167057946034230192071101970087246440734684595985039,2249014051636327079352521816175761614167653933181074677239605025973531766709804799688196594333,44645758364790714857050405486269143469566109836850655201503521229204150981196446178698480940779321963503474023076,359054658098656165780101809,133427141350,2941636919735594027442944318186,367551906770712188408509281501363378923,2253088123588818184923119548464292557737921419623991383736501242827467057653457881652682398444,2482854357028740152473468802026570443397869,665273642082166178446395106829463916428592858049691167566591822461578368295448673073212707855226577722145,129132174114,27422946905149826026989546490665763,1426203646406363384273394834212,21905774902143333542426947486849829,32291636405231357677767748917238566,23853123972658047252902510973786919,36672854840491327065958419338992424,25963197755239945819331059543710508,24016086405474351366305971874011949,3169281252668745956693143198510,2931508511770089520916028693295,40242806535670677038394628600503088,25963197755239945819309065552829233,42090544034732784305106650596962344783781367223638403182173988652177107567311617683790481263461337748815741033266,42090544034732784305106650596962344783781367223638403182173988652177107567311617683790475218094369912721485437747,42090544034732784305106650596962344783781367223638403182173955725640631051774851117527696648458761326173238696756,42090544034732784305106650596962344783781367223638403182173985661944980682854500452110648287707657855229055048501,25962752096817538851015081432750902,3723877189607836879129082043191,30994037522091017821621812698258232,5199430377267353556949168986937,5149973232908904978650550704954,5159816296010221388152397011771,5318272621038750063339484912444,5278658539781617894542712937277,4991680133381109799695511460670,2931588308253061875310080957247,2931508511032147689380639906624,40242766921589124632237455900678977,265863855375866753692341680591165987650,20445896999212123640973902074780483,16226640818596233474598515771611972,15577564092362419610404890259659589,19472222495993072064118043697126214,69452820890602340696737733880072065482748122665352348879119427851222557304737288103627990073706912583,1742442458415038590910637794005344580049736,41657524977319446616675792362226858838780171885385,568961336658226705133279594142878684672939956150014332320698914388853187860442248415597386320412665813834,69452720729534431418916837966885321602322835569029668562675390719344273817422587294682572091312675659,364510647860683665497886227576925390041771369619029020081704010610497101003412990282804737258366119490734236635339596,14274088619335996136739946431877354068587584333,1236409098183570394467372136696889317009945745608514762779151835671088153209426954878331849192386225871694,163706025371154781616953599482190788302644208737103,163706025333054456176746963439358066351512062794576,32887310717063413337113088666322112093838343510866,1256566253082436949368686690827554090933094233998855390913867473195749213993327454792392101198241992907603,13731926382360396385415947527518626607452636124319827106644,43829788191502278695765,55635704398676391730006,330041766593454182076881751,37159692092101738298115086899845976,43162017529416284924488251405867865,42918628614172464879400884390435674,43567665721489318332967196431588187,4753995642296199598409037421404,993845969037969559076463646693601009167681156938832733,4753999269073820613670762748767,311059148824479106846003789539679279968,344805736732530969027433681690315528468736960296045798868369290542653281753949512221561165788316547143755328265493356,42513188354921815660128986882415479,11419359170177820790388746603412444163606059899,5449921675937105333832868715087682853693526801086201700381072000784375760927507561027556219846070788560100325,5449921675937105333832868715265542217633230095253714496866627038954463331293956413201325932952931890389687282,5449921675389491559698535825960588802437269267193683496277284210173106839059419413328817024319256191823879167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4217315891526158072386038535451335169453480823738232235696554038054117884927944261646619733362191853314474346670487314813860284828387919230909757320948645790937186269428459376814860813887059647191446715249576084346864743501430646804924971182393810668458981794820425227823739312039251976664075538575887913446956330198876515492507545949659620640878847348246786504558556037624208664407135572564485688171234863051962836623429612225384175102593013916991475314250026613881441086104366908348949238839564205807087151475073687274191089085644672381212631131309756573002923255047867388682606755374708516361463482639046032749342547178922128189571135371644839183595487472004720883456088751245900212231531417799532887958077272353658010118640098050221582467693333339730173852317454961684874374208680027526697927886870908485169791545729669108455867755956963628234257696238863096242202996254246693761448729860992482404381756601384766319543603023668419412396676600192788933997715010224151382597004245920724642105895819513889438102560111867082934276819422776364498694782123670887668581254259555195094794402068422419493018222708664704149304571487414572821917668626348018486422011023168799423150720780624956038948859087178184190128670912096738189526086092051020313550839414020077604959384744633400550679466310412051383714358168914844135924885731740427965248666338140859211236900117448984034043658381380871535007976067936097481328645945637753037814044939076184719554347140983421484239947811179268695224146967339959240121841086591398965813654195917600959650467116491053196122355947557256242900629944894089626422083952804661615518648956062634094609876575329627602692736783385501567981917636680990768110746192656927554073794264075534644721563715975806922792836453942282699004645234190856117967125238690334993512331786174176101870600255739771161669164136778520911571814356123088377842559085552524745096979409775833188752776243809880831025242173078536891804689085930037464492414389770137860554647793655853647348810523852637667728973627815648511577703697348132078080699964691283630273243716568717416027986014999627532152012980053342705863434342159808584017891413319773715610494284738801562578518782682755457932163336023390754847979845912016136461434501647034181686966256576531035423382523730863912862940671753572462139996051496585622017413892867348434999242845827247732605418164399417924376294302098315575890248975733093037454589113516291112495491079156260264352589389710843795461497256366123401335418862410231108440528717418147693961315193779232305323773502600386761079586200042558336991866483390097692266620130775977746306574385523963817619571292374103296063015896129496542091481451197360489557048197109238996723942502314229178694739117538892888061149749768360203287617632994339241744472607226032644959258950781382871752654775205567349126506832040208328651625819669320057094047285162896296660723560327754902619143254022742517316629666523663471219193638598008182162095495208660198781245790867475493568885564693401301452906452655593397817387314999574003750463639980074001510978153850536458933829915020129587352653353221888631910590224424893)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [665273642082166178446395106822226910851260595835717981003548828220748994253846137820746608854732007119989,319699861201541503939400867872447011959,2204199260156790518853560423771020397856996293001651652532324584830313983278865790445870488720,44645758364796729863468360619416058283663624160882850875713254559925253119770781767578975507050394242564973763735,3169280043742926342063968492697,24989711405600417246976269611572380,6686856682335079507896354508159535910949128147187002248253572974681249,344805736732530969027433681690315528468736960296045813680521875003551832656833377763851392776782022046670960814300334,337644439134734347909319231982154947759,43242770778445114142980012639427760,36348465030176330114072247071153329,25962752021863399894898354881600690,4753995644657599039016400854198,354244615769562942805932459465755434167,180786690887057399443330880924664700088,5376637732640971327893625589613166388143297731814713234119354286340225332747114677082749719713236257947274719892252761275,329669071219445976476470443409854176445,37159692092101738279995128829877438,4714380351523042100796253969599,36672854840491326939714692990803136,69452820890602340696685845453714290564043066304128161555430417591317798308184477748208237932571630785,329668746621658110020739245842059762882,39593719901079664444592429204675780,2765985240045063563446242651354296838134981,679751948998392187650485346576271373491218308984919718929222626456247823427558293773568904302187387437289218804653254,279013757227825661935056150584065241817085732685046247693316240159850022302141646628822216,303082807343622610384487175481714810057,36997413005813602061590875504647371,36997412991305459100454209546624206,24015403004543193477223899436588240,137397746360513290502439316204223499218227381804241,116933333969616434252208668891460359412122296523986,2341268975356205881830385299460412090522841,329668097535028352202810854116779629787,36997412993723310739679069849525469,303082807244587407241656753489784872158,30506011848043777960028193713593569,329669071140206931710863664183571389666,25962742186043669650285107191520484,189560776364848486392369931420715670828997373094097509789938889006946098355729624066929805855711262825098900247589668447995403493,24528077284116666372149050842159775170169207486754772742169267103089161478288229637352,1317147670172590514522578870100547730389442325921799401,21905774902142890748511584419683562,32454083870705731396463146419363052,329668746621656897552262067939249233138,265863855375867962913309200400767261939,25962742118342052648240021454494965,116933333969617100732574493059120497116948065426678,42090544034732784305106650596962344800065071524843755474837937998416304669734198707337920108467803031175530913018,4660955911744264918537110233965853574464557682602398251421079926585473710823103632464206450524155495653154047,38944762012252443301271327436414208,38944762012252443229207136328719617,30173958752148354106092735193123306984005138538855429136947476876782157108496767753475,246190423624779743552800922205772489132769182920941192900720412174568703644522298894032134,20445897042735962354718315838479623,30506001937269170889530869017255176,24989711411647997950219589423766795,25151990495518135063633940775214348,19472895988577214853231109479111950,16227710442316818661999646230486288,40288013329350044785937,42090544034732784305106650596962344783781367223638403182173988655831084755209127824441650847420924675860853792018,81210161378823094959616764308066928341758253009616171973451233758260189209308863619343337871149997333,42090544034732784305106650596962344783781367223638404990298080444404135413035959182508754427515857227765310922013,30506011848043777617684252483951907,30506011848043777960028189687061798,42090544034732784305106650596962344783781367223638403182173985661944980682854500452110648287707657855231470968104,1708164923426307445814865035019926654369919075949203750060043598924135792589090707108531061532069294583172161849674751419614928936237,38182514108393149888356804687558843934445412767662221204025760404549230272032763420452816914122608715836757744942,42090544034732784305106650596962344783781367223638403182173985661944980682854499884193271028115158910683039505711,42090544034732784305106650596962344783781367223638403182173979672711047806244088240350869054618501011563215953202,14605058252898962407063339382906164,341258444480216759092136119858822810896186641009974581,11330145295695090796410666288185233365271649590,23139743208599668749068595144130330911742843395275574925529649534770890784076123123259493496245185168097108186237923991067960,42269215117471162128203851665415481,20446451664059604868956127637314878,37930559479656249826624,36348544258338844324355649970380097,37930559479656249564483,4753999269073784573876480515396,38944762041267400769710189517479237,180786690887019920234345788377034661191,4991680133381109779898933353800,2232717765525731053199384736035124359557302683225028509231567763766772592205815335661273718089,108163253709872121097180694791625973284947055877451,48253119771931322695088647682937565143615158231973834522909917171245497164755897053839909657813243890968977055063,232140616978426982589832539,555406625929409567760572181243700776639837,47371563053654512606563,350926495292236060458169623517155630437,213350911039757357404988684168257969514,1742442458415276322546730273846432054680946,212690516020836410021160769756261555571,30505942510100884899528681235127670,6154885262410789754812506545413178521960051613177848864121,19554471368832030211571950102781308,36348613544294532688310568200707455,14274088619338024991769347297057752874228424066,388068877769407265973050756,37930559327922571189640,304683694895006758135668107,38182514108393149888356804687558843934445412767662221203805042130529694247811706979925289238855404393898530938253,388071239078751689385287055,26123706418203303812497,42090544034732784305106650596962344783781367223638403182173988655100333936544340979337700888999235069562222386580,47375868976515513851286,25151990502771690035364911351897497,48253119771931322695210874318519535499826731931525299805302532802936704223473061184842797231568822540146720218527,253903155390880391863800549596955647394,159525615574431453457948290685794262436,167500091311284057983052200723436314028,344805736732530969027433681690315528468736960296045798868369290542653281753949513550789161573232420083613176065793454,6848242816533027575343837897979105034150660520515766715980057996565935,290170532924128617082428848,5796875657428084449430638319462654316847371365659859237245461354257841,447606166977493778865904774844036875926437226553291232565182700978,10073614883858944654247643798291147696212008949084319189668506600996784702905622910388685388150575061660704181,344805736732530969027433681690315528468736960296045798868369315038634865191416772065611622510276016744112289879268790,167497332031996843532411393868174728638,1529978646076055321957495859084146369469889,22473563514292927888719887586139586,8438462922218652144573797151907268,25963197755236404044468907309571526,1486468365370321746775119793369729260953032,2052698223926763349978175140136191564815817,14318020388176185384215104365935133688061861322,36348613582981044467807019185249741,4753999269073694484289868013006,4753961791635416667837070056911,4753999269073784573876213423568,4575698425240308019120022461905,25962752089563983933305315077922258,1377628530141741922458847816483072544087507,1481069051069654847481852208435033685630420,395289557171661395518166201818624533656495376236329667223830625927741663676564178859725921415853320211454453195316693,153389435190727166670982262063910411490856229736188401480191615139087416004964826244680268193078549975,1236408551337506252139392806014765963926009131385213044604342079883043739924926271204927165719899910807000,4549891071638355204385110300131858758770990555,561516770464088815065612418207475738692851682447003711970606929416817510076633242994306423929325816289421949717814748,69453588510943372952316738626737195389508414288057494512591226294227601478061180551617513958869671389,435153012067549139104085664401087724727286453723085283173555684017449423969758,2060145019191591904061881327071,2060145019929749903983484870112,5278679097571677947133996211681,1617136797513395282441248437478981676146146,1747809876437242430098969665973495267433955,4415972265571236923769334239126186433024466404,16588309258475886579070536687986335752584359990259944749248464954193331359020329885788345454403045,37769240918124391897429691020615221862999030679240787165776647452713131494,11196324490950294882225766679309226676273094120,4415972265572616196957905085072841903035227625,25962742186043669632255315518954987,329669071140206929201836254181430140396,204715715834671364975213941032007900653,220665883629064880959728941110247464431,910066066968730706679114304947423165629213724210617452757539233264,2535573241235889011043306937842,406204989758220090248192918148184952322033042737441444420360812544138051427827,329669071140206931710287196826682007028,194748884720298308927348689736665649560902680288757,149835219630706187280565630843058827896500936871410382709120670410301386880239427833688187170283691515,25962742186043669560208717403037180,26936109643867417779956117622103550,181245383063859461870383145727350550402850509528575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 109027287121922571496390620447528442082141820505286412774026317436259438469196430924377556935318729026564778342839325831036566499265174001701454645404173290885028629171092325765981948192559714104395156467074411977391653523509170291573213934637212831843044962762055945501639369559881736754643494150633359812469702504749950324799334926142651366629233570982562252461273951408761892324773958008780869118854407226109527342686049731780999342059177864710736180561668246577727787373258439116113129707674183317450940162448282355943404583611441910539915862248946306415937640346221778867973212939125776090239418059358917412568943901499944134813940114760158944140324646378766280266008239013162000079715751455342050372769432575197815541843738722457141392819175912161036549511302116706729055303968112601224936557733079017338130737620697389278162007406366578887293430481828471332297777975475346721060807084398432455420247287866131184230836819121155440225684483242544044627941064277478003744003473763002381769603948475881690467640099935896002171007856357326712849589651276627154464583686574880939220396080105137341665993430481113205351431810218223649915024152402980399844759939642773785516120614963828842770482182767154520276460170503393992939486072847226227888771955021240470117627264438318709895095043556589049306394649417424302739918690514025693649781515358088907477274290809644346033644013588729509580203239573430112778627061844284132712946906933550616424716074444410716084351807498683837752681023047434539330096986195810790569644696249676628999791474630632191747218467400507881676781732368491727544676674120566289785596290428049331988152524904752541116387458639397646475674326154088693051963206811823329367377179817369604059821141302588013532389539387683186245803602282183633795854107973769801801569792401081458842059733656959681811247261942995230835134273734883822848125142253522347204680997868678813776529919559203560148182872093871632594417147447629092349400232154088306155984374717145682846157102734315992749012911652780084409372910641176884889004221051976105299842825961848598492469696926054043035159522403232477471016559367483852435844994753155748873394345256147490686039547014675084545348642105159962310486135243654523577520788854371676917563100101048386677197137900796629371356417002171367926797784875959856434612176254108974308241545189117671818456785866492299718376671914839561291811731159398964058223832652484295614874052150228839392827198864904702648259552530815756301556597542942762125178360215939474772742784692431730344208903892162670067926480599219301818259476719052839931808103001827259850721233166531465919643790575722878033340159984672461998870635857908285564459315027777140855003274810780071696179335773921445386763962335638064887280030292211149907465399268221485791887648207987848390610800581477756584647053245500195444620863978738805716211308810887419583753729236102278159486208578333828586567654810050592098101815256380184632381481347510659367469398034986544301252553966824143269873099302368450278116107419313529407687685683390720919851926256518343663978628330153624656250551561820164094367821925012193688725202350972058013841720064319952635087724390701335609541561404614851104545124033809681034968098732074708685301928538930726983730241207846661703423785969778529376115757050212731999805466420527098503717949147646156924108811906747096208682948279531694435790605342565578011558194271694076483790273176474504858511926977628049748928610768146005261661934147890961948303307646290428658298821690565765237905226898076436292975432593710662323985005456747435926406518960799178732863000932947053458543035730221284762813896489954954900184632170503976824434922875802602)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [388070943804739122054143488,4922355490000410756402681748993,1113222589816750331615725467333150966422676286902549577667861391657532597991939529227613986205908653415943,395289557171661395519234232012184563254655432411373054508619683237981126397746717758605904272027025398478422845529611,66690969631197032296141588486259545276733544048763995127127568,364891909048585995331683781792820895249,8032388858218151860399957738626581,1229689316409996151061732108438707334069564721339096493263158156263861020884037994683999370228175019810326,30505942510100884899464909291298327,69975717734966130547201284281163740323370391134558339618460323323198524260353571093851689564046030479416637068330232278596884397314843710320968508481050,121319088017330268441941222807873188454673724579355,1069699889406013868998261841438,180781498580257865092398186884493483551,2955837852688968136061032252704930166794483957726102025236610306620008434125209533732314582363355090278952879061419485237361906916898,1486409877147907927196495103754901710282276,38944762046103104174287089580908069,36348613582981044413735236354481704,8478115325916780145529599806815760518679067674594400928345474478526085292288336584142193078410793,1484762178059196623938228891740864288086428216508784170,4753995642296361760984998616619,336186547877069676699747641668409112948875767330631482410760231886259711349070091387721019632627195161522455862943281,344805736732530969027433681690315528468736960296045798868369315038634865191416772065611622510274983636350176680058420,212690516010925636151960039780141014581,32291636445128713828308099138690614,1377623212093587260226386309649585661287992,30173958752145703781560861125553988554919219772381943120928064570340364167252816272954,1050917575134115278266189957350246544842300,30902459586729026926519215000057208329319292595543155941552877513819316526090719174206,24015393153007870083274670648598080,300354836639106187749340168661651130471997748820675220666103122122514477719106,159516446855584662521205879145995869767,290172598959535249886322248,159525615653653568981336785769120407115,20203657043462478056943389569621581,4660951429247210679720611653939088594888128459051019090009158370434518203212928008027862712189587676375129692,751369689429974868041538829730631135935138553143598692,353595012795028115630153512276848647782,3288099321908715335158465961587,337644439194155469795017474182196633204,26936109663210968817620531005496949,12947516120026046677077149256520357755266402762425876422276,1742442458415266419026415990804232861687478,40242806535669791162333526314458828,4314078590733205327659131019441986133993034400690284101137523502325471,8478221253777267206094258496668103962163375410857364990885160149065999628516949085417520714850053,25962742186043669524162322023096071,10073941888777985885395604349189030368217410315810543233358887298389848965606097436360548682930377261873995532,38182037011400897057713870039506195080690908351577728299226725968686277296205275974333592842076402788843160444690,27098339224645602340964829340573462,220665883638958728981813157163832844056,1306826525946359326549005199637655703035675,3288235946909166292905545309980,265864829109788672645582608886605029150,1481058415947535167675331137665250783141665,3307908780684068553995091124002,204715715527662235232439632857025093411,337644682622688420911063197948195544868,38944732330706457938608985564258092,159516446855584661340452117844467031853,760289800081319089916120112205655071759705444489092550627762249519,344805736732530969027433681690315528468736960296045813680521875003551832656795265473817642085030008154644589123313456,272548555347196378149957714660776342334886063563835826671962519758878941139661417563135794,159525615574431453457948257700445429555,278644593320595867425281739901218278747926050733860478624069801983688388484917,13448069278641023065798158479099237286615566193023550240360978671770596106183594422039327059994704510991462192834062779777309900001091407,20991059119949718768685899117389594864583380006773459603518247373200551361983785720517375066512281992563346984407436267462551,568963797815954788285184355259878010648747671164875949566593270065442698159084311631259398662002198028272,568963797815954788285184355261688256137199132684520402841318062750001635084588788512704913667929441148917,11988294964886315197280783907189974594567498890116961651502070369189347870087988292345432684800482415192072050078174530470607315139949112821459034111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 384068825916077935098324000032237480855583732433421531125039432716584868035522590101017385506603615992376941114754982410061591334220048725677378288312095009572577807128227873179097458516379287939257224611220791647924837361569377636781337803516167598400951177587097878260921270863621322443306242247431172762117252174711403955033847352772759695224860331482436062574624166311765772346185425763289968171697803141595206287953244018977321223131476180100703323942702593961614339883628436989216022746245299561619407046746178183946225411119589846508192931470184084940085639102629255587008438471996753162633071366301751767484011751172562767391965880573066509491201097697911457458808510972416363200357510380668408515980836386259312449666096378705631893201896846501535528803310261694274779676425676497735278468511069190743292289156972303161535421048267805317795050902111287215328936783358924601688229477119021845879073609142067676463145104143798886988145409720881006855402334922050512453270589527386793061285530328487068371487941412496930386436412042206803675854665549189788291530142793216855229643349971693841898679151032331812076210024090711132340708511300099479169943304693871183180115320465641504537387392460798327588292878888069111952204997618576477172850170918518765777756487892547523973921205000542674231798906972876187876047435520036797232469943438713943650144923174565084193991902146137077853064849336366758950541573346466165229700202046485075776324609995496067974040072105279936288124067371843328038104396440932830550304171849074136188445308199352457549818839831734194574263361198547766901359045206301222878822443228302436219816825990445506661773030854058703460813954714749127836044535811326596391568259366165737162620474307454106236020090558417981028944342648723216185959081688651179507224672865490746774981591734967349003474354212869389278147415869609318083262516779485974570384649881952220521830085473649009227909674881990572128172803801296194658240331897488950735516573079775803699983502139709043867405608004532741539274874227482173640455988850182585844319495348445195066493911118007189192131547311925307181588423464221593930275339478306173461334311079268093916614502631308702903783711153377939658558324941751149566531656069516150712541620648889135306022031016779042322685491854156253204613395607845021020641914233441076587755223568492594101218689504992464645429914382381739436734002572111525716522857290490509587284185484245276395807829756651220175469995748180568283242994650053744475178188523453590863137581580253740156370153244027749325967367054586428655121068267453691340521495416310999219612742524446327656366148588647379560457869446862158598757035388998867577725294087182475675496130348110750511921525306025766006741522483789585441668875617750144271246575805613195952063377749789024365371197176915987521122660456459583729112681009532962524440398648969029749055125654405213630899247440167027193229096478915952330663021523883579648475989733576294725880891068055242903369939728059430435813547609662351571832954905176664053656238192014)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [14987908427791193491983169240438849715256565856,204715715834702797046487874998929105056,165125096236772773007839459468350061464365807003054903571023005661147512590936405474124242,25513157709174282682218376104739414928141933905928956340707837,24015571418791378817272311907099134,8478221260242591014904267416108573200710849093464155883612871734705262683286416781291497185190399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 396965482537457155952254778354549683047988066623831878092613996512956235072193616186645882847927626833259234352503491565270326113205913980214385718081674436921841024354869648913226680332823170382778559742305149539993881521298548474008385320384577235384980096848318919788118813421462115828531597712133956868791996114621439893133780930913347270529831171762430732591025753973085764602762971489540605779648792678881414698231702423887895560039408447303516717850197489931322574435786961555111391907533870695494326337978698398903378162073626621083698538285259462632572860200966565388314163888425290847975883151316706203647421423959800778737683427650875708706353463511151727016061597969011721729909321476180711667903800456636084849300985667976236384247838868513879619904580948210729070000337089659872118242330750360892101587532879458450956871470922203399255839641676801793706688904990236013298305315874447484612059975625984647597022626696509061772128728620799415943637514463324093505982164832566649507388225625366197669214815424697087082644674532166587300156045414641997811966504161520220648089573934172927578476608718160022829856077110663852185099195079149242557956494478712377404938385148514692016032389494503629146568997432242045049340761500886254721089327738474451329933946197660696397484380666963858491980350978526420641258522301589584421595225592378643856062877724801477181243829219419968416422808565482665151299167360232582325105955359560602994304712080603156942552994546126947437352598060858531438796367617759671190851303182624175792962231504680188715842676544302527071067182169815222318920298396995399351762052667818370354096681594586320332723346913643882552202994203047234922910685172169487088678376416719153269267513938701554412153275476974222541741916476572399507637460556383434155021217629607877298634580487030057477324491293100836582597682783525046055183983240946121470621929277484709380906948128857565219715474211668835319143494160650157289218846407756618094771155930006925341086654559801276956370033315502083203763519686654197620980199836634746578252019473511510064036754646094676844786547548258682434455655988878081905438375491986872567585473590586935580829015850287171577704126130858904308137203488393677054983075581295011404116552289714452811088120303588848212698214275943420017571108252992673313107149886809637872164398591611657436679869636855212754224123485783831517475259240409020271852728306672929008536239081350852880828282589063542033124148379295917213739824446132549967250100456675640980281554791014589866086330165306916994663769804082919216164054422642248044013377686212996916959845917664126717318357474973939009126133781116242985670603114215571446802050355155090330710194273133658875522225912810350899671533868376670846802561810990657463097638812876)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4575714142751846661379248824832,36348613544294680118145767288316417,30506001937267399984085400833794564,568956688216293095269553263221804243283751557476582762130231558011002182027239022406801567627662975934981,4991683760158820860556136325639,4437086614293820216304707609098,1017796326450663813898155357799849828476367701811503629,26936753373896624423361113792881167,167499604147192101635728553459038298641,2700641055006952283004910642276899954893344,20771683393298551383186895161008674,10789522965062953703715492340403259032012401164581764342313,1372175370584955330545332924725007549473324,14274088619337862504664399796668290998189957684,10294117755913032795328515411484370062502411272669188351746626945964221970421840235032689923451613299521725076,40242836246230291163457577316524698,568964071288992017101561562877454804432946126419531289112851675563901759037847799108381867978293447336632,568964071288992017103079339662033150079638778565563317021436338941838443667532838278418308290794655687381,344805736732530969027433681690315528468736960296045798868369315038634865592830185639162908382560407727264453019935510,4660953671999422604105442011092916845599549466942836075522667156326816125213706854537776264310542931018752853,175401428183101427229613827673078337083423846736728,6041699087186768761048350843916464346482646396908511466044602813155820744399003804497665125023780971395053768756795254444617042696052471560156414427972302382079]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1358853483230163033438429791360573005264164267508030697677139017157529217471440990270178826510263722519607265637279304166911458905851874436213881217142761409746492819278874585924962027972934713226411169572938487564905881824814466267837327112462560604681463052310247582786068853618906514865775147749806289887930905758964182011275606408095804572602593406584262143761242615351551757592093471515009159522890433934713028343033477155014655518797900351776579296057658835351668227289531391795061433353358566810296923594072619536585643267855690271338601919723443096664901339297961393469421637228906227944541236693902156852910397185151779131342479045605519123290963752908231793025381218148569136320650671287020787122670992835384335202811465476299144017430263458933858800362012307101665780741091489985224984314525097256601869241247603480418019864669350694580921888679381096111620706369138395288535597851820454379222675738754218824948642785557439805857535716635342622380665378514771335865642454200874961253286681553538169299212502636776934889916559700915794387814163255035222150855459380626304463974639011156412370609857010292533408453561246086231666257234402390090075718530268894695255548384327103596328205552864613005559836531567130982880385046813556192469151571950340085420228264912026883220894547839720897445136634230230742139152266005055166090810509313115082767645837632278128312898343742430821890723915710655557156725543145222434145901903775478545868594123436406590660659113917659273580151573519673152176871150248874051296962692025323527496003412988560597904289783408118166638372326632126097290551595327151901679582020904618339053694204394761963230508999323198602965953141604058833394043162241942115568709010142770183390604902855327792844544185034327225892182535608363152214268778922765619302913199177670122515674426926713552680508158930524201180855588953651183164755233754536294533060735135680221451188393609342812242816152937475805493721061901223291126047367657714492439597394878597330264849771796240359468933772526396317715659448726568169021987895256012041621240990642952754836662788076561084771890035293078155099609491135602531412793069559867691546040314500067424258290496407106267731193265388961093373959676978753674079943578699346106062680200298876651209189455807628242659714151176559023836640180849853977413961448476311113189202392691842593049044385067755327548287136258664607763412862714670111368612908725146715527932133277530434267271513967802107498877473659532292447389080320506713879960499926023095295046342915123266642205957960827878885755209662695631006218298713128797121869036052748219750127292389917440948758338976650828828670194364301112649894889426787119463626278470836893966028131434713569749220424251696530589513133573178209246675051151063057914823489690887869394805971788673123181338396731794966219353099877821151126377682)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69453621983519533337592964218439307181756118947696690565533651802234101445049780164507319600970572828,37159692092102181001852897859118109,42188501488573532540896981462230046,22123651522614437766670309037149204927152137248,34014232647260450506971616765847073281657789413167633436292456676602258665,265862394982954168886102676221156926905,8478225339785099284374141139946204492772703404880186497493451177651603134148576272944142152213950,315254232103636854335303702953535316859302700973825684598422726824157483102919446221912254389671192591812783174165978,568964071289081647681777303361503971185716153219571518909363847825681540023532153270147145382221075031537,246086020503878795431383826214078975724110027550684667022132821245351401235967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 17220200791837605555799295701004475064878258292333032711074930460270883951281386266301676112597215245685493638170561909566185878707188522693275199127021698638919145870293770833639321725426179846189630849855689710459171181624351779973521550348670935464308771142747226859808923372988905467093484854875571224578705362333850662976913241833438100317164534984699158661245526739661236302088634234345946419571374853379996948782365650395753733821240301958159790408079024358357289170414085917137360563664945044120704208702572343924015034102694971838930102101760779251573173871533052634318274159710399708529135862365330530956922720816357675945429626379062092176913129031104962053608622873890725327686653394116606133486124802435551264248236658474161619775109492788175524808152739399131146439189232493503954544997430116385612302182388853628958207163286184016849817689583998222774180386177774973123897306667523937532861335448672975466106483889683004254206755760175588488621153260499871284100022113318337148586183069008579420008903365661033056030129884944978344244277411464274813297182001978369404224593883650308003065654278590831279937361493040449251957942111462774289010522054708573789890625042302068868820527257535997902285294432411898305870087206872838051763545070679469551711083890826852685168194549362099716604078752667313994081381009008210157195315223840331905698508257651138589904884897798739256423358115896709156579694062581949975658613250284923286069082538658130804988864751769812159904562703491674015450832077650471882271151592946662252555441312481740553801513961081464026326582652626309196090888279765677690763046408415427238807214377976062174682509462374148584867712901982620980159120545734990135567264770609992407339102420297175885163712140349307454376295371202596908160662600958219034909795277939920318110032810258114913522116558842545183730792341312789556177843159423469261976623743638691051392039207896607161960594988767771309443259366348945649785415763395218978616266394576567384749803331570568997721568991441538260255626943116798390555751581339250451497396061970528121052419303475034224862333473982440729312712697365907655276497066594693540152270401234490356275348312912783979085807570973587035599667399314641392751546513464899479604448034624627043530334524726348698574498729411171936972967480190402136772902636895362044158374700881190897865564943119038792610789589387513382244203507073863762147323253479569064437084054808931485404054884439313827513271716626611466147350706070355084936472527772490321191003024869318897751954508129875883862613669004772561619470903888496936329963445026036604750610855654858918876642826096125101647178131601107821442646928040775985363913539924605494668703414794659188741632447489345371155288182748597022276502589543112376660)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2700651024622568840187506703956555796489871,1383005125890874026729080467310815207747940216016905932,206045106109543777319896053578794772173,1034939616672985752487077775872339415278376921231995382391417798433192967951469787266792138446,2700651024622568861949056900735418999678671,354245508532341465924518042068999907024,36348613544294680118145767019423441,10128663332318874034540560081844708998913091627789557673492881201833102014802395713691418802243453214949222103,10294451477879617247411688166706806680642514890235765759473012332304629564299923520307988256039745147788961496,75760039471628701704136921485489838148373866903972758052906716505795914782974556592722848747435589402156435875552,1256566253082436952850677898407311678868678594486891933132421005331261917257863621089560211420325817198305,206045106109543777467506041562559915756,197402040834368852134777561208724891377,13247867792732644139793080597015071192726480629,2177973983284185192088931761632634967271245,12132972043740226352335666283631421527484016485,81210161378823094959616767022938113959755160773128382384801815915649490770334169286164330850885412838,9913349777688366083927641422561625954471800045564456916103665729582068089242507420183065113241575,365738052524365536109824747971727748877562212798407345389569885465296209301659843066989978582546298385693505950427135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 158369658953039644730134205496856540616831386111187917795097298796687587554729516743701339181350625391692498500456551817111602305534831687974425434217211834756296813667784779142317473787544460483459350438422644434453708813118125164275522264689091651326727232863473720807795026763259281129765462363875503111559469189935317376995661546803726755875265849617501976069426116776615597182514379603011701347570843299601629900426362574308864835617545424553780034501145070179398451917803830088927014624107180427142964691512000198446940862621566077963477699729914498218147569730530228057560134984995481584054351461368944125642629004525658891675938138587937308206344780430650032474484501748666927166043467803640132960704687229017352134958873447289781788827554372724141435034397073099255334948588459314705358731798801435499371653574576044484392241245202325935764949935091615123375805344886572290027725906283320180606583294723444660967840952465355327405309858025700207359761456749984088327702871308565711528237456515059065282602959722598033215262422398157272094767392343364558464409165203787582792456454510249464258115522092501909133310705273396294365961478052195121125583251243929289736078824580508425602006037060658100507623556268679924680415272846815270881144830315384626710069817816925836638332983370012195649242551303220965515225478234864226712277711194121525358257306111581281560849194672939867971737769855716855547872647151333532769604691891648049837774383201746262166385837168972555498559078887514746805538726501950365350132557408352466183540646092270495554826106592625674441403795467947932290554408831764468413202118201957435050352329708556589518232838525215616319186971888026509239039490978101889154399023489062998521211977601861643377685851840420550635366211416675841858297236567844491267514153060089005453805297950921208471708365233513377953697051998273710627432188855489037060168373898670142390133715797007036361679408900089131154466513476607202685777588313934123508448578728959481509474606838502073580728390225002681184760812943838729079205184028020789817043822603942494462356961111620276068044206253500913119540863335260552356522469692401385430206060525114643858023433377215040110083060062928021822742697252044251055287965689331510463810088583471275362026467135008194453002079845727487746532120690614218988071921600784911973756190488247480758424936510303478373707026438467376490730885564692669447324453437938548936760756545175641288977613096384115877105135536831564121049359311218227987070303520218801398403010105320986841395774547713825288000074317827563317827980271394075082658795492932476448198345873534392520445395439927170712821421757183676973266104490849355909553748352508835693714620123856319524954423070558295460597997892880970080023456711018419234251954847142742874910328165148588574550301624222216975929577966843323967657640730552)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [30506001937267399659755852475967519,43242859928264339102089824987949227,329668746621658106478640128922217883821,168166895938199379711508146237491521713,2482865657495113662605295542835860522412211,1113222589583057483375001592450931245068893282663874362898821702869579237502333320585184051850942961789126,70273907754914997984717948100211850317419425637378014132212290950371885825940131109833664842426329516,2674044787859239593324167932333,24989711405599531839307121832536495,84329412656439564325579153794870981483918985011841724156979079998920125491930077409222694822320917177626093791667,3288098111949878052395382516150,204715716399240931513455381263373740472,4660951425692861327158302497425253209135947201311099221967010298078736508772740869979672917034406511766514105,4660951425692861327158302497425253209135947201311099099301515783445332610768490733832527673596870102402312634,4660951425692861327158302497425253209135947201311099221967010298078736508772740869979673212344461071598332347,568963797081648111225378722830231104630852929847546291744019811777189515068778284294266732730733165652412,568963797081648111225378722830231104630852929847546276770204563457858062369555130060699016619312776587709,4660951425692861327158302497425253209135947201312907223441204708220863419437970256410160033959063690783336894,4660951425692861327158302497425253209135947201311099221967010298078731067578102393611733154293038673958119871,568963797081648111225378722830231104630852929847546291744019811777195497162676693674401855091512384268736,4660951425692861327158302497425253209135947201311099099301515783445370722393585878938016391585968109127838145,4660951425692861327158302497425253209135947201311099221967010298078731064254870134964257503040687603475130818,4660951425692861327158302497425253209135947201311099221967010298078785514750489468258075429903159487342160323,568963797081648111225378722830231104630852929847546291744019811777188850454780391834706931319919297538500,4660951425692861327158302497425253209135947201312907223441204708220863414785428832719226688887543904176548293,4660951425692861327158302497425253209135947201312907223438211552867609731590717105657672959400764781694659014,4660951425692861327158302497425253209135947201311099099301515783311528139577306994983312035759377829259749831,568963797081648111225378722830231104630852929847546276770204563403412883662204975904935603819957545183688,4660951425692861327158302497425253209135947201311099099301515783400731120371429487547037057210742016665823689,568963797081648111225378722830231104630852929847546291744019811777187521226784606918834027512861701548490,42090544034732784305106650596962344783781367223638403182296621224174617063792127222774400680649813272927725005259,4660951425692861327158302497425253209135947201311099221967010298078736507443431704925334595366519784408721868,4660951425692861327158302497425253209135947201311099221967010298078736508772740869979671588832804406854527437,19535299219716793197250956974973996302717735961761510683944068033431283872586666132063014123012180855154862613440710796081703750566259150,48102813046633797368503720924743047573863225017226818415347151220571904615384359762093394681306572034407072377295,5871925420731664717834926870696172799543837225200647223059971448642299758283115867975661567412276980963453392,3228125138763973165406474091032535414579917122282472214188227484048793949054801361448570934136432396482353025586470955473,4660951425692861327158302497425253209135947201311099197447081644224514775039188435574725979134580556828879314,4660951425692861327158302497425253209135947201312907223432225242161102353902368810475325000442008231659809235,48102813046633797368503720924743047573863114548843702051307286107277719619855285190456625605165745109367680772564,329669071219445976476398262669708634581,1236461592267718856693109676737132222954890067446353987015245159548889783200530935971000219452996279445976,8478221253777267287625459699209437149852637811152203992202567367006476324964369540904401189841369,42090544034732784305106650596962344783781367223638404990298080444769510822362703304909380137332710619718753561051,44045416305794837118104580830111059051669895019026130813973186382471992224325807410653539363428140348457179212385864040688093,8478221253777267495146594629212056135533762506410063847984868009959174689429758380086213216414174,1408686130622429187626863889636875724734753795944907648245458806135880781786015064769177552533116005207290803398864383831059424455136,8478221260740521350193210043284419843776531110587161968729298779114520189618054834908016064702945,69453588510943372952316738626737370635744371622793496102990954725026686238915395869827839732014492135,568963797081648111225378722830232540248017892333924347016657708255950283647843246285022487858159726733809,38944732301690910084259180899707379,4660955911744632037233842298566503702814997154018364202063515764036734104218644647156885238053576896531245567]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3952612983630842670796020627156087016460272333846312648834408750006549013804232289188091576458769955770067519555872412092641806513329359763224729680433447008270176803294839812092504756994015485350237171449044689343105227952215557118411343311827779837048068717839519341978283659700742082940293399923675582558598060033150338736266971901065090179865864667072991542798151738481380286305727452120446176068548177636768593164051539185799775382990371726192017697006464260204172736385761492001203957394662566081537640343814941519775521907242595619817423143455884094130210391420468174760298103159554212977670458425913221769828105872063806952778943354084879822140568750619281085149152397701572059723497083392738211226182566219434101684386110950397388171782618087478814753470829458274451704712549093470512132726376899028317793765330483858205147413092738953674652893704611754089999730316233440017300526563717691813376897154345202963362339045952706597883145927099362340016522645269271333646677377169261258793311730716401798612583252199747907218965496864588415064384610886608546520503734870731926490081367155891492874026388526937479804412251043468488302473146655259902679642285836757268413920569834197388805848634581528470742116331831411521612687484500614797261886925761283162354023364867541127480938934785365012274944354686502448382423670255673742033352522481498542611764118634390601791132468656124427881379297117137817955084945688055053224328956238642205715774163714253562283290315242198727939752384334589461492705534391698615320351158068237927396985508735390558222563595050849742104617340755444610862731439136764087900041366950214435770374053399258150230131107330810191397166401112620809520207868180276231769631849210065932094876801025876342390817198255661766887367258806178885265855063398231051570032567425985300557395826751077240647530178343537271335941821059181539545752927053602363276757741937575966616975167364407840567664966904428319985877479684115286138440338790040821757950549457079258838950744517486898683227583857262855781861112992674254650329735956955845678573193009521507023331319898718133366712905221649243620520694958816796646205798350353097606245379295322373823371803347447708860825297596797582288913973454845420933894886569987540677513898517532620274155933733672746337682944000051829514565533752273440111574051976851454910498013088698597570896574330542731999436032491994932835659079731627468803474928998943324540284935855710251938739665021632543252273909004726339516392227556380344253252004983992090853959904067145510373179778660438487554757216299082463296629518330823622490662028679145219005330111664024400139998898757126969287202728334679732618749278708215514442716867714318104884680181419676247836802243939015338026675317945701913226905041115917613472840954288363120255812028348334727327223701116773667972108179602808565629806109791266765605974115851453674331675654235773916974999355015948310067603670974284179158143773900076238712919701581611303257022364)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [38944762031595994302880543442184790,74556796699004270321168920005789641483466885201578479114493216995650467293055416011076595247540765128698770860631,30505942508891959097928450569906776,20991059103942352348966358447624381255131271421088392261348050924180161681562886607187651880578935223926466754061943051496026,1595382863628683746732840535666752228087485845148379747,11330123517623202208156931598945993977303738980,38944762046103104120243892710255205,8478221253777267206093351883146651688933639114110534192226956298819089748646044995477498081946216,329668746621658108987397322946716904041,8478221260242591014894315539345622941589112394690701181907168440638892603446259965884229342046826,21696115886713367581569410883856090192613504910596813965339247,980516218044207988565208050288,329669314529129430709013854405904575089,8578357880237797282440704732968606141966846417865003636592468018759729105044937354231927764265586,9321347339181299687691192171235089230290056540515761963215850043926768965761768867856605825995058888549968499,25962128096456822784548699386718838,9321347339181199526631240429395295958226376229160239049302468479593306413329120910671751914677539181430942328,568963797081648111225378722830231104630852929847546291744019811777189515068778284292643257111665023494784,69453588600582905108025832348902007609602496504442621972479966546089461896140068284265042315848034945,1829384642089908145705055905116493191730129795674012114834947454609355461178165127745068182160,60127351070435823495403791928075784677732787554972493214100762717152270254343350048486055418171646096348381555346,40242806535669791468534312994351763,7339764534965644241409744236902468975965661945788320120087572980062824696231515603292353172345821891966118548,5159836853800137316764074814101,334955235183432349224363921665279625113809662557962500647342599508232719425722477686319788587076641319126172864457366,492563259969010266074347863476289587035510005816601897927777349361602976022113551516213315833555574842893363851668119,492563259969010266074347863476289586998453822279289800307414188224300766421902773015765298842947624347232101095025304,492563259969010266074347863476289587035510005816628864456462729286221811657077301376288972908921577949693920856353433,334955235183432349224363921665279625113809662557962500647342599508232719425722477686319788581030683983422125865282202,334955235183432349224363921665279625113809662557962500647342599499251425418468087298078607960436448956255858638039707,492563259969010266074347965331072464691417821445332618944346562972785400708058237628411594933083838567905422460693148,334955235183432349224363921665279625113809662557962500647342599505239564072468788509838642049673693694870823016442525,492563259969010266074781841771815912929281174403163079534096950526305012867234594295949905203725543455978249802328734,60127351070435823495297863073366935886343438107824149638489268661068121487425834980681631201135902370060224801439,4753995645838190659735422773921,204715716399246984997026656185748171426,492563259969010266074314566089204484457547364009825458780017963097002854017292807469603980497292918899270839477316259,3723877189607818858133502339748,36348613544294680100126970463431333,34888101789465955160890588653890214,334955235183432349224363921665279625113809662557962500647342599508232719425722477686319788581031717073152246758353575,4753995642296253656997729053352,5659071313056726954894351014887298145907452722657525128366813998765857664250665885369382716948567861452168957338983705257,41038396957650107019012163289600721795517061441727475880219754868928187420540782640102663529373436893972102490794,394058244478024068042782481815495045725087539341122096458523862798925042609228681817290237423264661093167347137620651,9101171472045985807900775440701676990012221919867775991016253487992942657273973370006880164688752862442924716,37023169332942664421213704242633660783842178464352614128846702523902435526510129354777658926118411794608547038931088006294190,3479275619725248328994404160306048305324993201,69452720729527965731146638576880400791473578793528169205082917594205977086157426737152686662191524530,5376637732640971327893625589613166388143297731814713234127586228329100613320976772829941913768287309045016743873049897651,2384680080531835107086298458859130408046598628144715659661141117362217269602864518074098403688010358295271315117274267088821162191542,69453588510943374591651140293322503429409064877204980738558162744810026633196623573059074436750224055,4660951429520617020318488326625689550481393327388409041580823194981685834129373639068269223998055808401255096,460482531588212056852991817371738204570189262868694156557187030519180421081785,18423923124931845808815607785669460505522205839753530393667985149118893160804517870285355512605371,16588309255491947108741484095650160926074211627557191782845262249191955656028210512486199449463484,506851563561863459750542385569008290795428885751933686323007826621,337644682622688423273093164504631356094,492563259969010266074347863476289587035510005816601896282272792040396933867144368958862810850819709209313500503059136,303082807254484882779267769953964796609,38182514079275919992080814058907674289241679473140523821478017301272543431410007657514357575717322795886647028418,40888090232352581692427236531406204237525593573970031817302563416166938973690037659892412358841276397835618724549,1113223137363791149954608621802102184935708618980780048157907375813110602791191972623129788265796873595595,70273907754918977420541717077550247704732257418215703661653843692955818487761266081729404745585634001,10293790745251323542197185059773941002224751543456265191878971452823010879577823534840168210587505851782769372,18324071695940051605768130698261729675672385590606025138529849102500918938558679646969186182343397,4660951429520617020328435580548300457978862393835751272707955708895912491700906234640966741352784398112631526,395289557171661395518166201818624533656495376236329667223830625927741663676564180189035086464146127337587683409111840,69453588510943372952316738626737195389508414288057494512591291637083005975061898687842869206145149842,10714344916158707364825774562375207997447814241448201704833806332515400486410247626441675895843735,30506011848043778158188784126798744,87771913553172130732652745215529884097312139341228380352922302771526871027042685258582422687022427055,311059148824479106846003862107446717360,1377623212093755644252754270853579935329202,87771913553172130732652745214977703915092494265943671654957191865589126019348079883185965750898764759,93546855011641180130361959787209206225990757821425,2955883206665012991367842443407945673196905461133602555303659655802568363107769295710089952692647976851808690484517652823055605541887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4130931571170555282654884003535229387956497659662034736797283762587782437734463631774650532565299929645197721456890607987064817961636033046013783137586098998910785338469936494377171851142084808898928713317046928834468359557085744266781779294608915333775747569112446000234424116629967779283136339666359889468375862184778609140228045362868080090113096191861756715402907232140916840857131738710306356753669391817969318175086281985202726466735092447851379950861012729672750989915032532737714583428884179737136406789012297228035719972915297302892995066409802183733039871922684673851880262999812875310752592060311737367111502274970244063095257093104819572484523081622693833746410556809913687329269410296599303565325823394071442268174172079861889378686324692177227965569889414390540756337121997533764837035107814849639260676126108578625772569190478831632649202361501054674973596415879733814522027007712070340947424841661850054588353612958671258332899518070766756251494383709084447946451486756035871429537528988350481998591107568323632407686992790796091920402033801718986834996064294396658206266735130727620750387718567474975024818001718718867742804280383419263776164444004008308480485958214809039339884584674029703787110912481393830608980599587363144781960875425744835349210141430166160142578669020201538193838864185332468539893484504323621338991517026057620819418485984374980386177608823165644644831523523352040312623532778011724601308179608767984040960885357600162651349007520214610831073050398008295258577924874328277452091503500481701483904413344831283478554968045877307308782784749627263562871213136203519059152598889660813175108703912260366757591091470107593762174649080011382197029613343899315380603968583512519989275959266810539147011557819354449493126020175557327398338146110489988878291570120741223523439027793423303579109944042375589102100851456750102411913008271811398189877475219882757356377589290520615476144970501021467499441661056328761734576401448575614397292924916053339466949005369050733995721319966365748045354949058989142701249079779704222042014511942574361698511049930753791937534418584938375821535473166192263244644395501940793774263523282999776032778284178421332572120820247107909381379067033486762497694791395202134257488701999474106932311192614234350216362285643995476234965577668587168090390324273197618161662303128730084929019597534302869113269988701761479906468256447697823525081224957118321494294779172442438284691491242518884846529517018927823518888192488200309973478462328282288722563022270136901566690717395754266763599588284422015028944958690919204613881949194965118328117667517480723810926808120169557065631961608121978612570837346980687549848186275643436609643845687682340940740673730573758448220488331670649439874962826310246690508903875153035687770905165308275292377209077752120378024963040947252785128280976534093273229680754190630344268878126107353050391631512054758216438476117876334314651702046997555369933710696864132188653312488863659696708597572948612375882476469302914129955474539562547285732583960736963013216636199173320463638139390436318538077695900900586824933415339722990299871984501109)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8578357880238647214931388934122935469624060534750883871766428863168679111034633273871563919305836,1110982845708758872300775971889689737138785146049379564986641995449857259939319636238461093722233245903982,303082807254484882779267789745174097007,492563259969010266074314566089204484457547364009892853710172167732871395090102808874236558410141673429734008457112689,42269215117471162128214846781697139,4660955911744164781905674104127440127874282940227249380585510875740346958140383897814338752092134920721378420,38483182627592176467113230653382593995533996125146844990540851278229424533064721084726207410129361239241480318069,38483182627592176467113231648271900426635496569776274022535471342472026982641673405810637747665718299958882446454,4660955911744632037233840598501474310158123183640068493374591392650855666476725199228189729564293801915296887,4035080688742879906446992798482553451516218352865848906369988535711217276693988567063141494355843143439165529779941256312,38483182632078227770523155772264875711228068642907003763451167361683934110839456651449524924159974686355104050297,38483182627598191473486351597683223393499569947500537246502307927859115333136921569922600192651523676292851543162,4697654129344748103895658160189440969716751912533270761406069220978532992788434123025351441745730399197310075,4660951431707867745101499886725536976387066186624484834052650275402665659176832213355803115473245817628896380,4697654129344748103895657978019761828907641929061628511919592904017275431836461626858440408627789586678000765,38483182627592176467113230653261125312198486590472744857415415276516789222344888309539476100383949143429678738558,74556796699004270321144473087335902813941254809453238628048239488536827286125120186352545000686037898247318645887,679722789401933321092136961555466013005787028260488623741576228447469401141259830004530690786194404622891239077948545,37159860451947081091712515110775948,1307903432148279707620333808883692382500953886895532434672095499574633848438750930962118454604,2024940094664544324797544445269795034921168411567040007107176731668923803796537863589440105806,9101171472046152681887956761913034458627602913989666969948028767406496701899779084404561252381478645340941647,4035078225666132099681058331743360017731092511707445335765214674907558176198846958571034468404534068001762711086752181584,38182514128554680323519827988553443940544897286071888100404612699134443319239231870164331773728020139568049270097,38182550829014212899744405195212700468334786942542196186924621843708011615662591832197585157475738546524053941586,8807603649198956252712196337128461671617613329186340137733241833016243060353773589427830153490206537789058387,3631601682215052632540211461658006019943926239004339639950444120870567287005987788320019682572273996290782271028859088212,40242766921588976751982916153126229,4660951425692861327158302497425253209135947201311099099301515783846811365202874187931043545105658312434756951,312791155337428336575126028770571667784881245942823164714436326919534903420154544694221183768913394423095443492810074,402582038136814802204470621,291109219538546920044667935659835916128161438516084097258854004812813825244884341122792354343924568625391586495908654857897225566,8478221253777267257976352364148383843332218511729343165372318351098346157791135315652819671952735,8807603649198956252716673156993353387875404715328646113778805229034488494359687418571285810673801925367016800,69453588584277665357588833410553319451309156747952462634056385493104477918300361982012527956732259681,2466248599035781614866368933226,60127351070435823495403791928258006229920655006902828345473232286507665948969959738970664484343385038799325212029,8478221253777267206093351883146630296570851353519354414512230645588474788599534502026494777339328,69453588510943372952316738626737195389508414288057494512591226294227763816566172279245243130423913943,4660951425692861457533081984733553765783429506413894062593171392593734947481781990685839423643200741668138461,69453588510943372952316738626737195389508414288030551363639591958263724221924315204055748496614075870,568963797081648111225378722830231104630852929847766995047147994851895709689928145579090802679051712572910,178639515711163210910947967998416012948009644540747456384042612256084097639314091022881076528715670003847514034931119556095695816039365455359]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4431279715024475242873825797406304766067875816505656847775775832584158828213726236409872828512127474068379661624091101384278572150654493037403336126751542620893680947746130089281628495841553244904065243429845021874606625826760496888080027783691944963099415843823854621734874512391450600262093131123711641890166780000578632911051937826231497453337739400684272016953104866744631121089568512958554253268522446045297306238070476147213128113946072403631527224446173941810736041499007306263816775730971183196269454001754408558707269927517137815426461734243631350164971475289152042906702537109104559013457515460059466869289621347010322215892788512199605256439099760196342489705887138513873936473102377625672112555175945721435332626172510662203781525757958589091137535433825292576647846316062601018944508052674786130453141528249760336542228932253577854395728216546861514678510977277474539593017501320680564839933557242680091606476424751000149171746180625297423693461606158513429511283207621452179399734356725485911242749045935601401778565243045102938250649699925044577805485952775822065232578858292384316322074018636149048294093192685973343381558734032985723774256825655014711337680413367639986226198673362615758019299423650947626052131076102014775703924144277595722525911156967903795908897276189966626095912330327873668867318404349056534993609078916679228530756626804617130960432196573772842460840654871884557758237145073164306936772698845564244367857769552216861476008228951401366565531207436755491048793506148145430204501063119110507164158956205232554404495618579008551230650844564564763150217137302035755987813681964064989123662807957084155620565863826959423562506421788302977578458542738922611594265617154858138863107032551183585059285743682000522665319215894013373797482218486296014846513353833106544401295778543157109465563650068015675437258011140537903634252920059109568978502620755030423865924705414784168422388566756908574665349855167185837262667446800372950780572989901513619010650904987282900084353323263217758860125505034844918133481908985094426635262991331789172461524639603616935984131655665626391884601929943228743498977399361696061421813522741900584607922581111119408270435090684248526394105172960492848786717606702314573478305485924790985821917301611689955154361045651482799274727278701567458704468445108381870239415428473088918785882578800198301344243704525840522222501624044713591458892893475349353314510827051605824577535424309665003851260631542014534080137052939838940781643247975889074782658372983672682974926764098854424548834942615027761971522370503517334046538565345920338854791619591131836243064390126032841057320026744798484065431556552094586567597677355763999998221129584965037455442340990156756637310121081679977060893956657764186944421737351942067749699679654157578713179579271898488024263467536220864396278824796175131172512945284787068395630316070846591142521004418014723083344228254393212260272361839228617905)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [312791155392479034898135253736719256823365028111626519242390706391458900553628368706487203438733433722768930845601372,38944762041267400769707977877270109,492563259969010266074314488678853444328621889415888429306618846262663511778027785081497196215634622839283351159942750,536917572205605335600376451815233169203301959310185261961332624144404798484212201155427427840563601970420641383427700,51023856409678112476033097291862573918800588038508649341770454536844521081,38182514079275919992080814058907674289241679473140523821478017301273167928506128027216061376085414150174517866106,568963797081648116696602315880032619941003882799371800265254095220637720453947977006433049852797249498747,4660951425692861327158302497425253209246415584427463261817149777015461705726952039977464969332800335112154748,8578357880237797282466034252489269059715752570835654116435370827905337978428568700733658761375357,8578357880239132882154445366390665335100766414477544473476191898048992064137067999942865221430910,69453588584285622650877124085470131337831177574350673910850881845565457373351231567164323599629790847,8478221253777267495152022383395055332194242396332346093665490040490376590869107954336584144367232,8478221253777267495118550238532740108276225899516091956713831987199175717410463723206979646238337,76360514105272211220663076940061283386328685043452534019721247227679749421408488528357674428114848788251697852034,568963797548903444863096689914214903781247295618484589345771005729346056795249390857410522011678443417219,1034939117892732846715962257828283960773926606459588556574527983836258277567467297577988370052,8478221261734560724128199588391720748490831723843242090324292856495452712526545698078726383840901,1034939118864082119644003352760225791751657094115242875280665477656262972357246703432114482822,8478221258751106987748299366595958384820071280253672215112467150632586043769808165340057237040775,8478221258750742737331007042395160985712541870458676763830144874472351328942982120786581260447368,9321347339181299708061551934631824948952831080159303375014426163304396425253380334090095821263971032462634633,568963797081648111225378722830231104644337839895930573952288791139582727587602894843033995319483117448842,1137859782614892520340727591473490099039739946726661504444679192185094285913845225565069672416283679895179,79967838809709166604508193661980772361296375372431786458994501464228241367978393207307662680797109819416110018189,10055266896298089159941573762260367161472726820250050861658017692314110144902226614542175060611801714188725902,9706655106667064285248219407641262164555693887090013261934246172848812018511975557302098454500912817481297552,9780047062378746573619765676290928946661183966743398257893849015709193550546807071160339048200436839451045521,72151925796941501508868749539086198708578745878892676956573295168549637223375558454385908225075760284652342980243,38182514079275919992080814058907674289241679473140524424643823077012657056891667206880384058662492660978918993556,4697654129344748103895658160144968664382784754563191515541420421640735091521200677370600301651511162473393813,568963797081648111225378722830231104630852929847546276770204563457862715397717031354174688656396166213270,1191613656427102783389511610001039093156104912943121583119254904283774771298700248884359201598075981377175,38182514079275919992080814058907674289241679473140524424643823077012657056891667206880384058662492660978918993560,38182514079275919992080814058907674289241679473143817442578149372262478668509409026437506532400054739029308059289,76360514105272211387537064121382383568011891227008047663557049158417204960491844390523134339192934908037102153370,1034939117892732817767939948499235104881180354287611593257031817426117267703071295599705960091,568963797081648111225378722830231104630852929847766995047147325802312511146017914249637401051270058454684,74556833401701907201503267245123595739738109950074686473646299940557131870318088930929877728164370042656290614941,568963797081648111225378722830231104630852929847546276770204563457864044463453539440834229071878436269726,76360514105272211220663076940061275975634973855216026911178206671653646812129469927361575902829472281811400896159,9780047062378746573619765676290928946661183966743398257893849015709193550546807071160339048326546426452618912,4660951425692861327158302497425253209246415584427463261817149777015461701739186922984302743939683365265976993,1034939118864082119644003352760225791751657094115242875280665477656262972357246703432114482850,4660951425692861327158302497425253209135947201311099099301515783846822254238453388776688551872393476409765539,4660951425692861327158302497425253209246415584427463261817149777015461701074410685623265738968027229967199908,568963797081648111225378722830231104644337839895930573952288791139582727019606293048442398514592878800549,9761699073450826001526879109128512251134811446830052008912936175892759153054322099045912882092400748687109798,9101171472046152706334875215651703984257995039230153414925535881046503632195603808454808107108709096793157287,74556796699002082770026141793166619464902944837139722337936273049446319428876907626054672505014463404825295040168,4660951425692861327158302497425253209135947201312907223426230892972544095961288045072738557209452730558557865,38182514079275919992080814058907674289241679473140523821478017301273034102256200746539258042183351480842176278186,2562385144524212933223432427688523102433016530894579066045721507671021533196371515325375110949699039135338869904266866347,9706655106667064285248219407641262164555693887090013261934246172848812018511975557302098454627022404482870956,568963797081648111225378722830231104630852929847766995047147325802312510415841260160683874686165762289325,312791155741131144582427245365996581674563678445082523227579116406984949726710273041478919066804934586772141474164398,5568289090780637766386785989062376583836166813935619966474721585385637867238211118426306265617982983213210103864533036719,9101171472046419716934094449642198581317815893566729908623236477894564893699898315555745036052588510293634736,9101171472046152681887956761861149650993620835738819811339919743996123757705740703345828819681605170162151089,45615444409196395885640610020393878011618537334457317940850329435973835981876705395696261435711974913543324834403785451351730,8807603649199423508030416548943967501733460150986354996130456009500145341139994628437414592680682053116735155,9321347339181266333264115670359912670760354525357752906472372157886601049598051139217203501119831841601334964,76360514105272211220663076940061001766395955230515177277248284857676390290541636400789372238689491460625015090869,4660951425692861327158302497425253209135947201311099099301515783846773248260704790498285596353855721689951926,9101171472046152681887956761913024507082366432837228633222768020510821118075165419590232002199750639821631159,69453588510943372952316738626737195389508414288030551363550361750226814254096085212379586536105160376,568963797081648111225378722830231104644337839895930573952288791139582727181865569877655761906170889088697,4660951425692861327158302497425253209246415584427463482535426719777806154193796863629102985868171304744627898,23078538182517876637507542939698057295969034939801803526557953725844920888812509035302997493820292221372604172469846222722792579133451963,689573290951022980002493758734893055057777833565326377609227186761758521629732286896628541096739100492080151598837436,4660951425692861327158302497425253209135947201312907223426230892972544091308746690718539326844679625413603005,4660951425692861327158302497425253209135947201312907223426230892972544093966797014288047894400175828096888510,9321351819491236688675296607299590706853736317167536406176526988547834280796574211120071490750295567010737855,2562385144524212933223432427688523102433016530894579066045721105813868916620036434251883606134299937404966259761745080000,4660951425692861327158302497425253209135947201312907223426230892972544091308178753533028851506212577120202433,4660951425692861327158302497425253209246415584427463261832123592263781037178839956839194386508996313044070082,568963797081648111225378722830231104630852929847546291744019811777195496594759316414071450355223383617219,38182514079275919992080814058907674290146636467629779040928756467824894256575703147574874415504685101067234553540,2562385144524212933223432427688523102433016530894579106502100571315303928709583157319795558060549241886632387403504004805,8807603649199690506409906662748731041713860764043331592439086747712044395452578382494288885008473565159337670,9321347339181466582048733255680132680916822088204613176779741192212383066390008470731962644859521185190358727,9780047062378746573619765676290928946661183966743398257893849015709193550546807071160340081362228952696991432,4660951425692861327158302497425253209135947201312907223426230892972544089978950757748112978602405516839857865,568963797081648111225378722830231104630852929847766995047147325802312511551755239215015634464582286814922,9321351819491236721267872228703242942243734494931487468852470052534532966560612787897617264965943743767228107,38182514079275919992080814058907674289241679473140523821502552198260702578490732705332038658192188773053143035596,4660951425692861327158302497425253209135947201311099221967010298078785508104268320070118245682071273652465357,208512755167798028472991454872653957760156401046612561023576940518998855903867801340867165633409367718335597940922098011150069454,656327848222774820299514842482075975115148648903163236586835436206166641250846921070264642830945386223909664807038671,2562385144524212933223432427688523102433016530894579133465338247580586139115063727564973459626569128860183455362250288848,38182514079275919992080814058907674289241679473140523821478017301273167928505463250948983730851875897513961696977,72151925796941501508868752523511336287827645852448491670336256669818984942062574402796766309599327883443203845842,8807603649198956252713688731796511205922340704447659611290443439466224930295138924562311327459337163941981907,72151889094237849622230541573050382236427341886594447967567280225757549681495905529698746219591545987359171522260,656327848222774820299514842482075975115148648903163236587840115762829664221378790142514499502973933941926588976312021,38182514110634261729032023363297181892177416668802602359053968471911599136517260954617844919525164917519441571543,41070684623763436455905740302817785701501852625207649057167733004127708347238607582539534946185622855496411647170857889017560,4660951431707867745101500372400168011217800008461714955889711191136798782525683130158799881363391042411409113,72151925796941502243122447249533220985846789902425624885576443601736281749268017216681600290661741836600690716379,98213256993959615033114370637136844970398373777972450923856768066952073710976959892222378925249649148910594825940727979965105652024684339434145410297564,82372746414469571830025917066088499246095851594462202263152079468988002502475217903480082514239303496255611711197,16054312493029424786658324539065740251049410959137338431294020885772399550177220947944077585919716,9101171472046419716934094449686662743806043840164603306574981568194875323468852545781566507749457393505906626,9101175952356189843931017564650987060292025893966617646975329677231802073506571725169653885730449595669000131,4660951425692861327158302497425253209135947201311099221967010298078736508772740869979671588706681627055599556,2562385144524212933223432427688523102433016530894800097194804835619433833167561506832312059512615006404787886935597232070,1633829188361797481423285119029192888269188829882082234773877971471334856400884803951462035447,329669314529127008577261581697711353848,568963797081648111225378722830231104630852929847766995047147325802312511146087240101353659901238875107321,4660951425692861327158302497425253209135947201311099221978990957973851155032865551197530617001525523456831482,4660951431708335000429666502508965324442087959463787833622786050986712425581537396592497857988041022030065659,568963797815901824353210435391300568911396958362370573376509528749750969281709256151985623874313486708732,74648409204474059186417731852271975722973477680584393747577847550555746662968574710780249599627079678,2703691271601398297290711609343]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 224053903536457478450265167165893119537550173828906628828333215544088916418026255495654135132181577619685237272834837655150602444693766157068305438585510239181229777700541487200521292527214201668363334293539987128930112027010968028440883360286064268132774490604497570377569443332320576044661411446342273555585402128919479375190277942377873003694552546826399183103059500228847669268816469461942719455528114317490440190348256447956169903715853235884501442715907835304183416164565405984258043627628676167456844504837161765478488299133038514581110411582157084196311523903731084779826732668667607657613737030282638057026317832371680599418391031092162908751958840042628453451574621068634026197487235319303314522262004892841607415406525218849769111843711777966753261783079115279427288231369819627464451859233041963719719969907910058307486955730816660953605005153325405554534344358695769364746146964423547933774465471515527199198690449279664332094552071371098509709514353703308322526358495513923004220860222552316293244464242166791639782950384792427227808994030878218191243781069914666621314031525834409050916156186548404412099204412271616272784429149566273031144722617051939398624441248462868042288156082796487316182213172651788826548953601731287712236349283855447277550795941695844494897180492428423448649732295697430179159638831064075082789989516992453927407203916621392642156365449111930272634166655751933652921325134793308930885579496484653455643251636579912930434963275077117277747766038525632359007474076245113355947849606269644960171145123958018127963127600286542572223082386806092171141450673619334277052430507978095344439616433020809034618533249555487342233495237751920589714184655284600844441953812729273983989983552813506772161760381307051873633178682186064402275342985601407348384091805146517249566002531491626717883522028127183594684020188950957832789276020329301965448374215228235217616327665535322299752344980740862168624945002546562033371157481951970639592896759608546253215710254522069442806822155052151634604765854431555889685616768989910176799238395250866919304837698430407500840663583244154305737620138448521158076967579522365783893119316426960410897357612579556041460278943885701107728346933962299903950730415686383749114041388350508687974467452197406739410587606055155795721972479009600403212588707008979956091185825706103635060281897621377885411716037962455583369721668426009917675614218927587388721334255147473362801039587123838891729729090460973939243550298915614845484737354966321806188521883998271031447265106143733516556340323951570523052744209116620361483891673540433196248903304153153427172164796001324566425287867640153697347695885295346616555119035831086083020703519339252636293189483444974135517651379146809223653420842998546926994589647435933824617973395729245859347446330026725857213391437904315229590888471448546346281185565449206609487391174366970006263778569339876687512931878697613947171869960628449663985353549829582911773638925887198941505493522556087992719409974530612187948824270166550213313401626007717961582161692326364988577134611636334068645133796953648767855868268160456351708645488717197431303067893233227986058894271751216051514995220252309252698127757973108980190085465047096980843464850937827753584870715207847958869347190574726410716850864865357044923513658444459002718696506328)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [82973973315665688609880000189876207468452555108387782186490657670313882328144058295439787034991525719497695670665,4660951425692861327158302497425253209135947201312907223438211552867609732255168834364943598568138804897624458,41070684623763436455905740302817785703988468822089730045240165282474646254930073000250993781843026166250407061322984199401868,1112347978420169043338563022796392079040012921103602554611026016436613243661470607168512307597,568963797081648111225378722830231104630852929847546276770204563457858062369555130059075667112031733002639,20991059103942352348966358447624434220056191926630942477197318228740911670183314283574362408108613645145858121711392401764767,20991059123643656849678516182248378864633091635909369124602750041557723930885111882585553377452117994619612938337720773751279,2373976629551431589141508342992676754960880,69453588510943374409385120323028808615927375731823494115638531414373024802753560682660659019796034039,4660951429520783902469728989365356525106083425492073214266786915986840144862338821326974470197427703294046712,23079791431250631148546871504292629790042288860205692745830926145594984393106887388219764107610133544724818853038811000431559041582477821,4398428751508318909234729610842617727736344334549971531268537956665762638973474474629847505944512895835078064127602700798,11988922972895460819471291985279557720441632700372031687872530480250304669333261537154280541585749154288884764530538657185168229094794559612302504447]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1277037728624102596193085592826588628863768892959024906670242589382614994806469049962629729935996044755785157383934833458362783638263339022004499847486882664938567717887470692304463676177149230768072858294271557248231653705037082471154944837486088722028117981328794845849345342799839805184015220284940364831795996031416103795279879729805800397146283383333227206817646189522528804835132034082125233420572232202965809462582087759131311425606743261758118643550921253512682149180095684363498383562548581112327255417700018601787990663994477642222908806152048796203861741837666887648157825302462081071696847374480181321098590350759674859742270018826662763026784323307848930761026218232526785090405211066143373848407886213042624396309036839067423417725093297948625646578706121800595077230832314260745097318533538952385701902174306007177318032924814174287331032247521233201204818287557485981999192900662443339498382408563832157311421976761214834841233226303896830748336036510961908217022976444116162655238878872403617935337324006050860468361831405533775950696188765609572666023204683800253715719129205264764056827783386692414882063746659156848292676351075952699220469888535517602986558179891630782316087921510072698643362094141157451519983269038610980150520377436425359691229500737394268341546736758290071113393890782952970206197050492995435780410246703317081897994562833212826662809792438801241871130431264039950757719860309836021053232927477910395582835018343132545659590111994158673264530088006376250175531628515699257038831096506741724962328109873006191320192103282809959823426357764741631596999069131692717205964785097830477379947859917273944202581497764220917702914978940834299550754166249557221782232929790797565636396835356149569671044694313866989661437413036753926285250802434461602021912513418665254382287616006635503401736611950369152547666580101771379450608221530982600954351794809840670161896537718666931562107963057181941725296027296697480560491910320773192016672260596992168843134042875482576682311338706310665629501563466676986785303510665582845012534267739779207838053155735457182943817004383614532029776368150322533900218268060165701909139845859409335800291761009464172204249194060756116256328997280567959436025323835117341151774288869550529931842867349021076591258144480462145681194875005477462837380559628809150919688930209859204619940596128650731303948983061288588065446038453153455925189177118303250863887112069667829128000499552041385634726423800013479367459042113732370166805084300184971459019484195019814406721419197164165836691989811766592557837737997570378052280813183888411489903830369151099945345766843889739768071378567785074653591141151327731302442083250161811917148904333222362362437747517132551972901694706994326784823857853648413822066408124757555292315300322827143360291895392469997574711428527512715082027592268712256448155055600766417135819384976454)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [38182514079275919992080814058907770631878759006203969782105572144084367996187489298525420554858372269834946851358,38182514079275920859862224494414472013264935783814578423681808531453878398418873534987647494129332810513972834847,4660951425692861433088650268756776915314302919504523994113845927719211409373895815361059521567298730846171680,38182514079275920859862224494414434957081398471716958060520671229244278187640373086970656886178837149251216192033,38182514079275920859862224494414472013264935810781107109061733150289513362168733610644722860132439611070977520162,38182514079275919992080814058907770631878759006203969782105572144084367996187489298525414508901036565787947676195,312791155337428336575126028770571667777467838243967171146150642119217153887323511417628884049725475657733479950561829,315254232085235109619092227847397876053051570187167572083291116455367292674200454320629855627781820566823572523299366,38182514079275920859862224494414434957081729755533375681253277154683129507260017521843232096135630719450739749415,38182514079275920859964079277292127921080564514535594992895419713878564343104985733266747022393057822572581859880,38182514079275919992080814058907770631878759006203969782105569150929014742498312817378883151910748014485098836521,38182514079275921293840520020740365784433522344996184743282973233490723519461653271577017664097945895399923495466,38182514110632894630514238538352941354151172588899772919429176978569797573480935799182455880325217320628784312875,4660951425692861327159795559907985525964855771160948382619789843570444491858828010936842485823572442689417772,2562385144524212933223432427688523102433016530894579066029266462097809469121067730172544066991838416702328156710395556398,568963797415404255117371935790765416653980449820524127288694024671492748364217468293802393419694991323695,568963797081648111225378722830231104630852929847546276771300912731415197580429905158016262454167270961712,38182514079275919992080814058907770631878759006203969782105572144084367996187489298525414509934126295908840747569,4660951425692861327158302497425264969711762573999508030042183734244264494933876076340194959222815455694664242,38182514079275920826564837409311894050623129074770360818500179799872946387676231558230224080227919651158578278963,38182514079275920826487427058271765125148535070345957265178709591989634312652438818868029573177329200501281108533,4660951425692861433088650450978329103181754849839655366583415283114906035983586299970125693306241181789827638,171950055944647096766930906089115435512884079480801172396996291388495876553970422435364215671343525937545275887425232192816465142397169414711,94535325958626838677186649694488419711719920158346511869207051469440196723425804646014365807876935708410854775368824915710537395055091626558,2824648595312893698272736720407064809215893178745207184329680826219265118803761326889684022829248203145378918638112846498,8478221253777267383958144570682227614248947232888610121537906666793582106272639794301173202268836,3683344574236374331654406451434580410816135785817874397181527850467541459404960421,135891429498398393068929319986891128652437417284914776060526808357643832405813121507082434703416996716,1113222590450879636022368854256989109348379273510119613260056308347459165056075420990711769416539723379566,4660951425692861327158302497425264969711762573999508030042183003270400264542706432920176527058621216254440400,4660951425692861327158302497425264969711762573999508250760459946077373441283386253212493892922466801046107093,135891429498398393068847801450558762112283917920870025307054301299254345658535880816896558524216226796,135891429498398393068847801450558694707476518061852046216637118236029709278175648439072518114650469361,9119519460974340231988976422356639341877176697240469726686554038150442992939599158713612650894617204507128831]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 95681506204360610633873835331822617427637882312073802581702587812375763002703770624542172606505562681641478497260616382236724652172815222667011857241193073707165963290370092482251230781530276584294897448324526323571763396957898472670787893498871712496864715262008493586822366828982370390622715761118886684012868605384620858006636596255510805147566959917835154360218045572231828821041445861525229693165906301766424437976180339048232444370947059976079472913026847219933451139620025946686171286220861838393423433107357179939095320327022482441354931557525243345714665826856658812791410807730664331619582196733822819992059682499302281376632448205839742454804995966676414347979403531578369507956233160224324742253839117365894645749238576882813604043753054045807203437287412911920005381891060091954084184817612182399414482025675807811465712230978129832209105214589287073484852468483532213780476043476802281053506804930429949240094464703808429232169165058892360308874534410360133248562145532139033781998219662394550644560520551092348190464626670796589072920402449356481322669288530275787984227679417912278536594152811929441051463095579344044996017525744717085156443294929341950131447984235374980635726503291913897680094932925970010983193550557197410768148620101787814837055128696875011134752110387192627203778692638579288225466843274930777843595561539105468698490139416924749295877532662464996151733513140119252953305271480196749652677903912501688731391380552296731400121245285112857006630025660043245679023246900007011228889203235709010783347685945490415976016815379827059036795533441602497808303563488697344108469781307583916151877387869694066460138591110213520965628271398106069462168285670392512341515577400633728467122810283301332764749467210233903644873370034625479222396462880333885051100888062286550807618058137862822315884001803408382977243389959475793555446205896427858942619020778901937578280795877707508132685159197844239551501086259068310084132807337136321076495959482381504695729796596613465339041167976039078794540313881668979640597251391053815511609047881462683064635466232646130402953299044381410187413269166110463514517362601180077470929511854968117559292779688260993875217588008481815014175100266042249825602856821994819438459257115585682548036596075627615604486217958840834448287911973326681997277027543272069065683793420612811949926908672665535764316700640020952966820678269580864058754402285986113587313365382735451022124259301798151685700285930184053588782523370527191858190603522684117654656870984499539491818839789878811774281063135749305472345554978282445199456077435545791129539066857093498724390783369958515214212935395915218442192765276888704323877372195796420356886573178801268725029096086851633067486527236682852921247545540516812178367978204553797630777606839204668394576201783528918478721092798896740153158936259680167679749028587972642516642758816530070854016598235899167560723814070908)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38182514079275920859862223997091198547294535406523490955028162684423966379284685695492177569038706191280547935320,4697654129345215359223824290313052431922275764154909484247263870685803070397618112909407119550587726289024090,4660951425692861327158302497425264969711762573999508030042184099619673826330296462213111069325489842189087920,1408686130622429187626863889636875724734753795944907648243649554741547714223824668929685929998861730392846939357047054925188344951989,38483182627596004523142909570385689818711870479468227940287549842404041556606114987011275469258436505114813510841,2950329067299714808619905683383113714414129204600915448542414402854195337160461851957895944163440757198695023849391243881515969524922,2562385144524212933223432427688523102433016530895352236902547678963331768989713708481990236340091939676195180662579377340,4660951431708335020801022855180806233766360729476894752355376098484951200731938301230744489681082373697025214,4660951431708335000429665834709116595756584023854811734441384113118124226535268734802524978761810183578563776,38483182627596004523163280927406213384112582442359833291217066144252173237645698930640012932960224135955861320897,38483182627596004589929172087745329347647158325665611897839994215046899788495838298679214414003348017822893716674,38483182627596004523163280927406205973418871254123326182674025588226070628366680329643914407674847629515564364995,38483182627596004523163280927406161509256272598235179660255474887041973885529672157670133860018268160244771304644,4660951431708335037097310665812230761757224759257917803122743184993217938948673663029369360411337768963257541,38483182627596004589929172087745277472791180008010062138038710322864181523542708091706524737005712472740815025352,4697654129345215367372964784874226206832443398524228947746529876692959576141658922090435639692313373446354121,20991059121182384259643196942668164162499578955129927493330897221926519074406657731245630104438599363638689944301453187331275,38483182627596004389643719826846712427254695691124940321885726378849545614426604250909393588692910561494556587212,4697654129345215379595180642881142724443117528980497914055340238688577079958501618216723438272333610546738381,568963797815958862357137083517600237046016546990409632483963207254921380790597133911417311609786044888270,4660951429520783902469728685904867889278004594016362204028449127876135638777196743011500288365695779551163599,568963797548948263137903093023003177225162210413915934783366359193659876496090032974488367730372544410832,69453588567983864284600727741375190448979420993395676247401371816491833959807329545857059516116481234,568963797548923816219449302468669912850958719080312349167229308813785386632984923995200940626445913404627,568963797548923816219449354343526001596555817489134232015505823511145756057701168398383458771915572884692,568963797548923816219449354353477546833036969927470957276252719186729580671365982727633640499921092195541,4660951431708335020801022855188216927587976907532652315994888218383992886989757040883995959940189201574769878,573444107586085859280252092306079211256016946878147984577162544492101187464006747820266989470871420253400,38483182627596004523142909571903451767430438771535027762870741810048089544333991686216401453893516859889865045210,69453588567983864284600727741375190448979420993395676247401371816491833959807329545857059516116481243,568963797081648111225500273031198210406985430328420778850745462255078459603867551298417378187170443015388,8807608129509460633406830142030168893924670339003842730262402676630012665354332636397459781471074913169290462,591068576128544786375659087864693001441304869065876249312789814148926351434111647838798467625660127539380402736182495,568963797081648120178411346371762399035672728970065645247582829029087118478012852903883490299431761327338,1088960072584519207802452800224665694024943,568963797081648111225378722830232540248017892333924320073508756621614319608436772523435043827062774281464,38182514079275920859862223997091228192784582507595689836194527361639162709341214177620433132035890494299325969681,774433390571090737790565627514676408012276123254845644512494925526537891878802594119644204870293025020929699751823191233858504362049185649898774,19807763923187315122210241348305591249687688445757545811595035964023290039906451098691091769450103476310530986894813348836165000492070208,69453588600573953168168383082455437883991770976836981444049954870951788563854583670224637882339013995,38182514128554680323519831470483898648731833027785939454722084501074334582147238713720410661649097806907973940636,38182514079275920826487426560827015566056079536939527172299594580011185664927937058414279385461292726084234753437,69453588600573953168168383081571771707141842473868688267261762715286247150718962153460998881304229312,69453588510943374045134703030704607841566135547495496342119943889343187365987483177042106768867571153,69453588510943374045134703030704607818528268202413699120187243644255355747924031025953656501168092670,568963797081648120177743487227532147249383573114173023192573899933739875666355977584354709286765436450303]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 92968213039130471922206321591105022534338875828549057183095294462415004332628362250923812996862476857813336382112912267906079866767844372345886345573951734377003628564970109377722245452984308859068240004698061082054357934287827604361931706135105608973467818421811190048887407272191471911313262173843383930391677829145320091926145083412872485619608603606792746331989174748860375147220086866502599863132552330439296507221321983180518100326194836707559107116092841069347426583184260181687151843204222216800939259974857012943117617121556270725079580223202876513847950497159490210191052331137388475174429859198022763508050003363212877039977007543126973023173134734077310078615236674302014881766225175004506938607197847497053882757121095418889750659595506860236051112686926311440293833349631902170261970676309093119113670287483878419597890604967203966456610571005518006103735172193248143457518574017915703435289323906877307137041845254495294388960678784932474085677609388146354127861131480216913032075131672474901925795317027496686588358794106439618049935508472727890010115153418063908114543636337494813862107534751035135907629626416068989173506607199686130695578131064100734723107374559501016723736332204166565578846770251518800285636893444330498647566891497022814018583669354833925147373056546617666772670899654274990723392572215773965779293633672653200373485723737271007096836310685376688049295481643658935500315077369337349896365253086777164509283433814736967978313445242607267550332031361010839871734798518879813888825103452412063177236504027590668414139474795527991921196674423338752311867650951092643898665258386922947912615795528547113612138133888374334624777499469592264408993255623840040824852308573026254082346546290007820546575538915832980957460269600942361335289526081392754327908380118498928245994201216827123038482878594202677777711833598894557417674126536806784030483723635517571575292243405515019500648405349270332137654539696669662982235349282062202662939268827397155893171093294995450896722093693572984322037784462129978381587082334910859936682742204468186495783982219295052937228454559176382203793613524272255323832813199132732137780214417685653457300199469659453447268843460968030132889826782141668941108384851593557922867004334852511703333191216379852189710203892504876641638172349857634827470099407506924516355724213682148275192594579655305618884292891046183094966056320089788366757440250942602815070742597776876438794517306651534681101206519410836638932999810330693157842166837848402349730645296293279874467018446221211266990564584921094785848065814242844742545683265303332968689572324879323305874869562511454722152731268338298113880753650272445309962714396725177867675046081984438579574391392290966103714291695326158067165028538482784900157518869934834629335913629160328479693966569972328911308721599831694333647271976659022010876552408926109867880859516852617942405163596745381755577227338586034569794710925093300934941166223870850967620034674720682542973)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [315254232085266469053853721749620492702762542231386979635056587002755885270982545445404792471816018861017564643964427,2582562669242502894328731743898765702053351263441396585675401914727139127449889316248589015382027355834335048852729607903,1034939117892732829528074011664161202587608519232477234604764635030237052960482171403383191328,299840463885652532904376097,8478221253777267287619126325235153021837887705660270787617278759960838188108245793701986281043769,8478221253777267280208432614046916514729344665104244685007999741359842089582960417195545984087867,46359112196560707214516922875623451027018209385169440936653044769882086172209344888212679324925627538900978179642569263265599,38182514079275919992080814058907770631878759006203969782105572144084367996187489298525416928081039539931128641346,9321351819491236721267872228703242942243653615091486016933086051489271907668591876464349643248500432936482628,4438554769117596910423393430738968986249936862905904250708048029101726929505482477124999199044902285966633857130780800838,4660951425692861327158302497425253209135947201311099221967010298078736508772740869979671588706701418264901449,379773847114225313501139165746296424635594396869163521221084647069846655369931893321936377709148889821639063907418354570827511626,69453588510943374591510328969190909037664796841610188835296867373422447433468896585950614852349310796,4697654129345215395891468453416220090459088644508442927206147804429861438151277492817465862947200680759244622,4660951429520917422030829609663662684966479871523208084252235232637980798648599622893195676719888404079294289,8478221253777267206099686250770218378090420962903222910355002211839430952915418712170023406909359,69453588567984361607837137528017534555792157611466684115613785066126839916020595013881739308540475312,38182514079275919992080814058907674290146636467629780848930215688419788015147608538874902164551914643734371874737,26936040320434881524086893888026554,11630828274862068111351998576405840597730359228336181821641887600469760676986945641164077092161549165834235374948558779772730894303999934,15577732467927930598208705726166981,38182514126314935581342023777996001659071827243378905238803963012443586213858188709658767450912928768941818492908,38182514110632894630481651433833706532542730292907932638060130315230818441426125151888137088048573634661897582590,4842031312568401126366238689549316828020628000017786399746724246750540472487944971447752763631691688550423307281861031935]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 43118678295929011409834356877633782318514687984481246800113581054374718497685068755525107198938362975784963999901396100277601182085656119830019710330175502135746815268307530183170496523424828298063280125772660837095262314074754552657196436518474059162903181788688152426516795907857242762784380624489905840550619809735532247021641382218613935836118217853507694874665625230826857146906881583315334092209667285385653817940537795774024860605032369296166299997156229533750447017793905871594979718884832224627513460212412968291659672127263806982857927959961043086156720956253268409277172485754265315350157495845736689408212625574169275991228689054167579989657357825352451687212829545266591792426185216745962807016929370567861740568277613586683790439777171855088585638783785010684668567613152377703273380925813713141588346496288377608045078157229755118928516733582533596876870711992928629786909046775294686279649912861877126979724378097850959128947157126255468764136832200579459820470062699160895046793529558885358572573677946295470938567867737222906890993081083778408835342186938925351779088929175118699158772243523931892146366600305616594151158246254527444017655171124194306403384117346904314081404876544274855963919120796871140247567791995758028878286153862782711335283847938298006854076965647159197643165634793944859719724245467956884603083844563243512182538371432947676265336195839966439876302289103991087056122730653572000027943645867363412183530666234080246427528984211099477695709557981396747344697980374890415519970114348240769473630732335828597133971423639081526421767573393092287108160019620343809625469115593850250454252873179042385319029244109868534348853442137974367278300929884325649825553115238887004849349094022711582197345544275540228426407661061062626763796447571764359863739979830272260718617969301246097663780125272050961436223903892146934570653435204618373384672313756257155549613545582445202089872263649861297237224543906314712037610647373116009245078140266773716300373240539715615740643467400550825732920603607538293027035695334721345605756797022692334583039238410476139280909978489333232796090840633881616692878377177627325542198353011675278593437617018861397545411969827475551161590324295770464536261849647310644163010856868800987594641763082638482103076666627095793270642454962506120612980584999627210440750219727517926928650900513954178378129491575176696886306371324755509300091996368909052418831564099250437122069317342895302143887402624705241055586798543082416468418738838097393268469828039916673276412392763964633769283327740023577680211888755133986552504598252163168149462153678102554346600324064973815715719419945678745083477862993192763678688274149255240801816908609433880168748203582810790964409130152357301027605472829404291146762310328044466602618949419140778807724064313768368319180644330321110323360247863536618996762827010256583333)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [69453588567983864284600727741596288976534643133104085181086026572149182213441999305294889757547018411,568963797548940114993997755078658103442408572901271728909791695448657331934292615449289314383547810822335,38483182627596004389643719826482321200449257935140618680432633220081515197365707170110190344299249401414155352306,131550044910990470870158491205492859315199674890490,72151925796941501508868752523511388163588249867270574206884188882382077487119376364969772893155225803587103865090,8478221260739914251304102181501005189735933234791157332704516158079237738095648066390372401658332,4660951425692861429024028004066393316726456166138597290397841028705417821716802532905788181530508474565376477,69453588567981377546868480557476056875699586077703642765334645370468441885545802762351193339998616030,568963797081648111225378722830231104630852929847546291744019811777189515068778284292643257120460311214559,46299132343063493449484603308764265108300772998764518689446698766820377436174771275821865807243953854745497680352,4660951425692861327158302497425253209135947201311099099301515783846735134641361934190243288648458146731375073,4660951425692861433088650390269925316502024217073694031700129070165412211932471060534081330703107208111045091,536890516939992131396158883460116060989409436021325285048154101280799983642202918758069751609363941161579797746399716,36997412994932088985228958893357541,8807603649199690506409907209168844663729444422628017222202715467001863541196398252828533528820624689954142694,46359112196560707214494525428201656685143440133281355668686778192740062171721289586441884988165547300277790471089677861501417,297881407410818624973420717635359645294982682249097324590279333597837079645574751923061369632745428946432282395654687743069501930,178648874879951905140500652355941930988913265501774559249533229236194702180968348478185111660761331902361437978652908648757627054123334613483,239227898315033685962073028634086549854654469728268544061523017281153586176429482200644077,5986529308893076876916995329946966663430569227436853323590540570279903761434036867037786508894834712429830251932912689919025019969031604871444443323844371003886,312791155594304672813139312128019634163259407572511570518199998053163816495520402170472548661932432853459465574398448,4660951425692861327159298236708631922860012478304838393726048754481885768411667310846430747098438717159881201,4660951425692861327158302497425253209246415584427463261817149777015461701738456746330213790413318260969814515,69453588600580916179345470781095369453481282963049859645423754900657753624326081233239286584814189044,69453588510943372952316738626737384125592339651736366263404231798329349335639854604364991276389612021,69453588510943372952316738626737384125591937917225301515835346307806264044989224053616545578180786678,8478221253777267406190225704246937138386816020704368754308699630463553165269974112349058695805431,68544527687098608882681550776260427663922700387654437392975343461133846317137066318025776884567659481518548564472,68544527687098608882681550776260412842535278011181423175889262349081641098579029116033579833996906468637954652665,69453588535388801925590810114071709698663791853533040803745561432726515240623762857471257409767979514,68544527687098608882681550776260427676588454242104293840517620839413405904902156647096659166915316770980482890235,4734189810298395324030925650428,8478221264718500142614058212239010220674156214057390223511489313794246081082250551405781276801533,69453588567981377546883301944677334821158581024076345883855209172848295624108183573666375979161991678,8478221253777267465505629035853443172653083640826720186107959279065590929141733398810575671245311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 39773217599412263843511253130003229003580559369146172372826339943152266696865680070753168121893544428681084596792515613874745662133337585904326399694992397650142061210119308319150079536654744294086517208886114395603393293901092182472008405299952948045915537090818948960363891463315469337305801160008829560681890145188981436403082542693217101030180703671438173192640592169250325407398603054076177220595358463031103914606494780628095292558226675322962785805173883268021428651045471229384849480253179261127779144197034215522094763369865511933784961906267759202194547883223570391787559132255525390630562223199039815981788117165311254460662580873319401057371792632237403611875409490706684608002645182214953638999252500766400100307872809863018163304414692447438603951279900581578951659428385904187473056140506843008676938210897941744538926455088701490637834429864926665512305702061548762931425804526581952164730067813246742421493138898295572485103545479194708649959143603400370983420480896701090053195423269661508540077126969856604141200184780652523808342148221689918628750428515696814653972556478531544733116887675092770192285963712285454641422951290468513358398625792608434859002212645041763555031587470303027619255143244340298982415336568680330661408897092298179369263334693698098500511956901993567983427883233550044675106195923799437558179319404478887585287112024648031668612540093692001483518049427583599556693150487745391782322512908072552363091801983718266596835449181453296831721090897199070112934641170301900127041490896339398117311648201255151360780181955246568688194954088091564027310423126197305519374156499180567994318838170822285930159915700398258378997183084017625072103197349204056568759668078853825414108976190001538545724734947991222362469776922785860182743491378022067106554063801839415700103735607690559232890192873616670174223371672520944959081146837993382270372749431655760150809771793603455301453568760409388700726036529055459101291368648497710542974485916307491427813718110860717475156711489595368918560229715338060404837093752344781284667416613703968355461616454130731214802501701380776378560838659136795024932608777029672540298830507703259593853833491192611333973810534080757056916414413881175734935882090357417818463119158218747937750524062355082444519380336542466989197810211175907459416891496594263462637376939387576318750664478321975175847144712734153496749150252675380175337751659296975887776016953469896508086377184077081029004727095943212009552398251828415999966253666641012273629963115738051709087943048829769651232029125692074539143578773480380194759412160294478209788205531704934378170920077422852644547755198579863199472399721380278521116158163186580026546705985784941289521942534019274799228146774393156237146812071268347740184656486945149494775194490725081328971913692591653134892883936328253918920709131957750374817090826200769575055318651829406410352783393989624971520995533936453494367672584594743361688)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [69453588600576937472037386723850059463029739219859124331066948678159509834272660348581668492484393473,69453588600576937350620580959741992530563370043389192665916521237400789756034384739900150667158862338,8807608129509460633406829898944585636461298693899173686656174135793357114140964160744027955283111132876880390,8807603649198956252715678449619444752979261191679517918169890071949029327418791976023212485574639045885147656,4697654129345215379595180642740333211550660869613186130080385399794097096994929307362975630093557247552633355,68544527687098608882681550774681823897219302866523082360851111888226520015630394659137746236146314567855879862797,568963797081648111225500273031198210245206003467286500697605748976527878920353124216927197333037487602191,8807603649199690506409906662563455555867249707630790169785894361606002923344524903117664968620601105388255760,72151925796941501508868752523511336265211009329166773674146481411039043314908540783347562471110963945378571991569,69453588600580915815080193201449719903762792957780074651413527956127045325269468777543559615430638100,8807608129509460633406829777720466051911031054352454475879990882851580424508898557980901548365972207619389975,69453588567981377546683206882095372269734400895776942836139854957735915344466233482475548093792238105,5986529308893076876916995329946966663430569227434899115972366317014964651991602428869615295143928727722217805178180757326622413886130219512943851055587006724636,21807723984369129045471271039543692747670076253331364245513984335422407025812324063087032277943135310185915637726072576480074613242575390,42090544034732784305106650596962344789209563158845362153878158153852170147646538042791718145836427233120753924660,4660951429520617020318487962293730200121109420407371088094995018618094352602721558707140905685264476131146513,568963797081648111225378722830232650675959440982944919029603311290250668246803427338514564224091288615717,568963797081648111225378722830232650675959440982944945972751504791808015681350494822596321535521663859524,4660951425692861327159298236708631922860079878171506270325535422019701320139658535454691144455611368513584048,2582562669242246017992494298056228370958216182405373139188591496842568422867264814827222701076627666543705742740186840055,6975398735673955427765669138751464257256754674175647556068764535958966182363721288102504292717863157304200421016891617861844366978300430215397010879941420628991]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1482014801338426035289146841456546085984924581207398473277300874820839922102561311724940826808541765137100115413020363227484096491914155888479402476546603385248955362068441616674754281530129300389378385490003309326798284809670634444008673549005368236422863809688069513252182513611749583762114452621817097694125427103403039375709202890642312295289959892794888315469122514247539728986649936324234269769769244358166171637009292890054763441714032163390939457996653843036303011336511904953739000740921792787300786852963158639546408705183209690185377313430807211442491657137322552648695199371150529709467041298694689015254824807073171479536557885091821242390988843109402678219262777316160694972407405868474370692711884329661061979935326088398945747721150894581712764496212884474718092670049736692716395374857730470032916244635249650922899305746923714115283976661744875381609427340722277603681124244513375738280231035025078234864328175955046208669554902969716337851123643263104916374309343420129264762767190948051661101638386701281988913012606008183850138713127322580437373231104830742695588884053522413757274007067779909548947739648544139924767660281106402688196879028935560727380648469630722148108266053587915485255615740879270683252469265823836331479050682276548856688584184186633845844327813220326725439228227060959836057735721871536926158584973515777507606470309381533129483814561100131101804122020778095078596602077174565800659482636968725086442716914596215896997269914329870350612235528699180151285369725225063447104261353394618562644365239883050632441897632185232445690980819549919958074777192623471597071747814844139755524430043765107402953942714795507195983359488522835701141162906987376668470736404434047035815627897043947531597038796915863599442157304704078177301289260272186831031297754752522329636333626554855924430546265428331907565323436493795567198659764827936774559680842830870450919209364173760297963559957564964334724775503389217935723008009755761236941355489181880808141946809512722629232353526925030236566974663625613558911148717475475616252667018493548020441944049622444268396208520309457310252511905442823599336107096979435064587932519699582259429768799446969723476033931985501196413894403581860302149784826025066872183086680920023379882451120996959701829568396537707584692220820172716236905432415973642312901941215871253322529696506757188995312061513095192504147924844924815374082332930690829460915969592962163399868519696924482181407620664479561962358288923069850941984038306039514060887829364641712140129813952115228582970824883584774024375637213307269536620144181003403051716216496499997247372669387448416933539462118166486555355764929104856977130995087989965225738708894970890102199486722592142190398461943150712349600190293395385313320127313397832974326214806805188370409144945639088404873758432749581355104526226742382810301672940401131626093698)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [126335341539640235991676924871603105911178162001361763693331089121053990688765592377343312]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 337 s22 15360 (Replay.Compact.unpack 337 15360 448470256258998996525471077281932020504050881559586838206287119064097353562241722547586165228579057691939019612216409856628086877558781692280900319958602666410188154100889280820189770942541114201730214045162662409094616726711606698982561038744092040128351757551812612374218598104519938662310014862088001354054603957851001111619102574611816654042701323779954528357673588401916753232187580189783229788102965615924323963467869171759393516815909698869937025045269193161680987536947789437800562362817990963264560306338825634651260631748336449694830956734913392395296526221141405069503842311959310398779095141413507159908820620900942446690905799655672179333243176628968910966336039711484361729442934719822177467729912981262749481686519376370439502141696842461403762697772872516194164275377569598612602811699131813876084351254752250170426035656533610689615131112447301354560283898752375003696834296284067505175282910707500953764629718563405439381039433065452326006872519962171777971078418635511635185979462795418150977945429072424590556157367682807226632176428028889527384835912465235910428287864424348368587018772264106596487245622012750183271600805477356636592627328099205465081726407100263916991904290463750897639289586904756931296424510490642783213848618456677146141677624727205788019281999721842939251722166436534245471366812172675700931202987706460546362024297528822412102022011282560551339379986390666017551876519821842936752953080784468694530412142224437171865858077012010056773455506671136261469205774762581115380684451875034681166960657279215944689457160217320518014936740849711419117849257020699189789199870214352227357955667817225367229654088883631878423777336345114391204357208263404997921230906650414198780362001272404784206736347356398119229252957830229943773253556051370492238871995854701840363793969313035162915062421293085)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391879435199882443980350575653200916096536922371580493832 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15696
  rw [show get s23 15696 = 32566525367594646634391879435199882443980350575653200916096536922371580493832 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391879435199882443980350575653200916096536922371580493832)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391879435199882443980350575653200916096536922371580493832 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391879435199882443980350575653200916096536922371580493832 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=46 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b36,b38,b49,b56,b61,b62,b63,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have b23 : total t p u 23 = false := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b36 b38 b49 b56 b61 b62 b63 b65 b76 b77 b86 b91 b112 b113 b125 b127
