import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 72020360470531)) (.fork (leaf 72020360486915) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21442020302851) (leaf 22541666164743))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40134925950981) (.fork (leaf 653673446876986924340606976004) (leaf 4227337))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 663578176264681548157429039108) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 43433863536647) (leaf 14844950634499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 64327134912533) (leaf 688339998553290462583100424198)) (.fork (leaf 4210967) (leaf 4325655)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4243739)) (.fork (leaf 4292891) (leaf 15944730714125))) (.fork (.fork (leaf 17044242358287) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56627600613383) (.fork (leaf 22542605918217) (leaf 92911484330021))))) (.fork (.fork (.fork (leaf 31338833174537) (leaf 92911484329993)) (.fork (leaf 92915779313701) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4309289)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 59926403964965) (leaf 742816011366238556284191539212)))) (.fork (.fork (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364)) (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 747768376060085868192602570766)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4358451) (leaf 4374835))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 32439015923739)) (.fork (leaf 67623924949019) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 35738356244527))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106107234672701) (.fork (leaf 106107234672697) (leaf 106111529656383)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106107234656313) (leaf 106107234656289)) (.fork (leaf 106111529656381) (leaf 106107234623537))) (.fork (.fork (leaf 106107234623521) (leaf 106111529656377)) (.fork (leaf 106107234557985) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 48933972287557) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 44535523123271)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4243787)) (.fork (leaf 4292939) (leaf 52232238784527))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 4211023)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342099) (leaf 51132995625029)) (.fork (leaf 64327135158341) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709))))) (.fork (.fork (.fork (leaf 4243797) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 48934106603593)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 67626072629275) (leaf 68725718605909)) (.fork (leaf 68725718556701) (leaf 69825364418639)))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 4366867)) (.fork (leaf 124802288099427) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 64328745918563)) (.fork (leaf 64328209031205) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 59930565173291)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 901291679798411096616602468428) (.fork (leaf 4309357) (leaf 4358509)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 64329148555315) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 68727597867093)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 69827109511255) (leaf 69826975260759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295481)) (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 137997233119339))) (.fork (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (leaf 69827243728991))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4260223) (leaf 70927023841345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 74225961426947) (leaf 89619258433539))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109412615250051) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600))) (.fork (.fork (leaf 119310501748873) (leaf 4424073)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 112709673787525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 114912723607693)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 96217938927759) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (.fork (leaf 4489615) (leaf 4538767)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4522389))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4522391)) (.fork (leaf 84122774184073) (leaf 119307280507017))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (.fork (leaf 121506572230805) (leaf 88521357615247)) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 94] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 1039938548413040041170150916132))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4506021) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 128104447402025) (leaf 128105521160233)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128104447156265) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 1049843277800734667185996464264) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4555177)) (.fork (leaf 131403384971407) (leaf 131403384938639))) (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 4407727) (leaf 106114751783081)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (.fork (leaf 132504104607889) (leaf 133603213631667)) (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)))) (.fork (.fork (.fork (leaf 4473267) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719529)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 103916399648923)) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 139101174472891))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4424125) (leaf 4440509))) (.fork (.fork (leaf 4522429) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 106115691421761))) (.fork (.fork (leaf 106115557105729) (leaf 106115556974657)) (.fork (leaf 141300197728321) (leaf 106115288670273)))) (.fork (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 106114751668289) (leaf 141300197630017))) (.fork (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 112713432342661) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 119311441666247) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4587975)) (.fork (leaf 128107668906057) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 130306960629957)) (.fork (leaf 121509793800333) (leaf 130305886822541)))) (.fork (.fork (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077))) (.fork (.fork (leaf 132507057660109) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 122609439662223) (leaf 131405532684431)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131406606491791) (leaf 132507191877839)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 123709085573321) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 134705007206549) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 122610379350171) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890977997))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 123709890863197) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 123710025195727) (leaf 140202833862875)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 133606032564323) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 134706081079523) (leaf 130307497681061)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 131407277777123)) (.fork (leaf 128108608643271) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 131407546245347)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 132507057873101) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 132507057627245))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058063) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4506095)) (.fork (leaf 132507192107241) (leaf 132507192074449))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (leaf 135805995344051))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4522485)) (.fork (leaf 140204444672243) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1242968575345848894931856703606)) (.fork (leaf 1242968575382764907675556429942) (leaf 4522487))) (.fork (.fork (leaf 136905775554745) (leaf 136905775456473)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 140204713140467) (leaf 140204713140443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 139105067180221) (leaf 139104664527069)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204310388959) (leaf 140203773386943)))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4555263))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1253401)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1548349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 11 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 22 (by decide)),⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1744981)))) (.fork (.fork (.fork (leaf 1761367) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 41 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 94019585925161) (.fork (leaf 110512260587561) (leaf 111611772231721))))) (.fork (.fork (.fork (leaf 138000051691561) (leaf 138002199175241)) (.fork (leaf 138002333392971) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 19 20 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 35 (by decide)),(uniqueC h sub rfl (by decide) 19 36 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),(uniqueC h sub rfl (by decide) 35 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 36 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 1 21 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 1138755)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 14362435670) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 21 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 0 35 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 15033171987)) (.fork (leaf 15033589856) (leaf 16643981331))) (.fork (.fork (leaf 16644202616) (leaf 16912449555)) (.fork (leaf 16912638076) (leaf 17046683667)))) (.fork (.fork (.fork (leaf 17046855806) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11544059948))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13422362659)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 0 47 0 (by decide))⟩,⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 8 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 62 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 21 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14362632278)) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 17046683683))))) (.fork (.fork (.fork (leaf 17046986878) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 117659019165736)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 62 0 (by decide)),(jointC h 19 0 21 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 13087637548)))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 117659287601196)) (.fork (leaf 123156845821996) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (.fork (leaf 13087653934) (leaf 109962840309806)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),(jointC h 19 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 21 0 22 0 (by decide)),(jointC h 21 0 25 0 (by decide))⟩,⟨(jointC h 21 0 26 0 (by decide)),(jointC h 21 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 21 0 35 0 (by decide)),(jointC h 21 0 42 0 (by decide))⟩,⟨(jointC h 21 0 47 0 (by decide)),(jointC h 21 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 21 0 61 0 (by decide)),(jointC h 21 0 62 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 100067638165556) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 123157516910646)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 14362001475)) (.fork (leaf 14362894422) (leaf 15033172035)))) (.fork (.fork (.fork (leaf 15033983072) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 16912449603))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 117661166649416) (leaf 123158724870216)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 26 0 62 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩,⟨(jointC h 32 1 62 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 139651399532616) (leaf 123159664394326))) (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3121163)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 35 0 62 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 47 0 62 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121291) (leaf 3285131)) (.fork (leaf 3350667) (leaf 3481739))) (.fork (.fork (leaf 3596427) (leaf 3743883)) (.fork (leaf 3940491) (leaf 4071563)))) (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20737818640) (leaf 25301221392))) (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 26911834128) (.fork (leaf 27448705040) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 7 1 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 2465811))) (.fork (.fork (leaf 3088403) (leaf 3088531)) (.fork (leaf 3121171) (.fork (leaf 3121299) (leaf 3137683))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3596435))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 0 61 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3121187) (leaf 3121315))) (.fork (.fork (leaf 3137571) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3481763)))) (.fork (.fork (.fork (leaf 3596451) (leaf 3743907)) (.fork (leaf 3940515) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 22885498920) (.fork (leaf 25301418024) (leaf 25569853480)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 62 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 19 0 41 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704071208) (leaf 26912030760)) (.fork (leaf 27448901672) (leaf 29462167592))) (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 22885531692) (leaf 25301450796))))) (.fork (.fork (.fork (leaf 25569886252) (leaf 25704103980)) (.fork (leaf 26912063532) (leaf 27448934444))) (.fork (.fork (leaf 27851587628) (leaf 28522676268)) (.fork (leaf 29462200364) (.fork (leaf 30133289004) (leaf 30670159916)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 62 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 11 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 21 0 41 0 (by decide)),(endpointC h 21 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 21 0 61 0 (by decide)),(endpointC h 21 0 62 0 (by decide))⟩,⟨(endpointC h 21 0 7 1 (by decide)),(endpointC h 21 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 21 0 14 1 (by decide)),(endpointC h 21 0 19 1 (by decide))⟩,⟨(endpointC h 21 0 26 1 (by decide)),⟨(endpointC h 21 0 31 1 (by decide)),(endpointC h 21 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280772652) (leaf 33354514476)) (.fork (leaf 33891385388) (leaf 34294038572))) (.fork (.fork (leaf 19932758062) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 27448950830)))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 19932807220))) (.fork (.fork (leaf 25301516340) (leaf 25569951796)) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 30670225460)))))) :=
  ⟨⟨⟨⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩,⟨(endpointC h 21 0 59 1 (by decide)),(endpointC h 21 0 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 19932823606) (leaf 25301532726))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2465987) (.fork (leaf 2482371) (leaf 2695235)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩,⟨(endpointC h 32 1 21 0 (by decide)),⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3088451) (leaf 3088579))) (.fork (.fork (leaf 3121219) (leaf 3121347)) (.fork (leaf 3137603) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3350595) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3596483))) (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩,⟨(endpointC h 32 0 62 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 19932971080) (leaf 20201406536))) (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 25704333384))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 29462429768) (leaf 30133518408))) (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 19933085782) (leaf 25301794902)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩,⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570230358) (leaf 25704448086)) (.fork (leaf 26912407638) (leaf 27449278550))) (.fork (.fork (leaf 29462544470) (leaf 30938939478)) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 19933167712)) (.fork (leaf 20201603168) (leaf 20335820896))) (.fork (.fork (leaf 20738474080) (leaf 25301876832)) (.fork (leaf 25570312288) (.fork (leaf 26912489568) (leaf 27449360480)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 62 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 26 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩,⟨(endpointC h 47 0 21 0 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩,⟨(endpointC h 47 0 61 0 (by decide)),⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523102304) (leaf 29462626400)) (.fork (leaf 30670585952) (leaf 33354940512))) (.fork (.fork (leaf 33891811424) (leaf 19933364344)) (.fork (leaf 20201799800) (.fork (leaf 20336017528) (leaf 20738670712))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 22483501176)) (.fork (leaf 23020372088) (leaf 23959896184))) (.fork (.fork (leaf 25570508920) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 28925952120)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩,⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 21 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩,⟨(endpointC h 59 0 42 0 (by decide)),(endpointC h 59 0 49 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462823032) (leaf 30133911672)) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 25302106236))))) (.fork (.fork (.fork (leaf 25570541692) (leaf 25704759420)) (.fork (leaf 26912718972) (leaf 27449589884))) (.fork (.fork (leaf 28523331708) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 26 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 61 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33892040828) (leaf 19933413502)) (.fork (leaf 20201848958) (leaf 20336066686))) (.fork (.fork (leaf 20738719870) (leaf 21544026238)) (.fork (leaf 22080897150) (.fork (leaf 25302122622) (leaf 25570558078))))) (.fork (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 28523348094) (leaf 29462872190))) (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 33892057214)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 62 0 19 0 (by decide))⟩,⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩,⟨(endpointC h 62 0 35 0 (by decide)),⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩,⟨(endpointC h 62 0 19 1 (by decide)),(endpointC h 62 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 72020360470531)) (.fork (leaf 72020360486915) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21442020302851) (leaf 22541666164743))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40134925950981) (.fork (leaf 653673446876986924340606976004) (leaf 4227337))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 663578176264681548157429039108) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 43433863536647) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 64327134912533) (leaf 688339998553290462583100424198)) (.fork (leaf 4210967) (leaf 4325655)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4243739)) (.fork (leaf 4292891) (leaf 15944730714125))) (.fork (.fork (leaf 17044242358287) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56627600613383) (.fork (leaf 22542605918217) (leaf 92911484330021))))) (.fork (.fork (.fork (leaf 31338833174537) (leaf 92911484329993)) (.fork (leaf 92915779313701) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4309289)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 59926403964965) (leaf 742816011366238556284191539212)))) (.fork (.fork (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364)) (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4358451) (leaf 4374835))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 32439015923739)) (.fork (leaf 67623924949019) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 35738356244527))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106107234672701) (.fork (leaf 106107234672697) (leaf 106111529656383)))))) (.fork (.fork (.fork (.fork (leaf 106107234656313) (leaf 106107234656289)) (.fork (leaf 106111529656381) (leaf 106107234623537))) (.fork (.fork (leaf 106107234623521) (leaf 106111529656377)) (.fork (leaf 106107234557985) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 48933972287557) (leaf 47834058006599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 44535523123271)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4243787)) (.fork (leaf 4292939) (leaf 52232238784527))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 4211023)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)))))) (.fork (.fork (.fork (.fork (leaf 4342099) (leaf 51132995625029)) (.fork (leaf 64327135158341) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709))))) (.fork (.fork (.fork (leaf 4243797) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 48934106603593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 67626072629275) (leaf 68725718605909)) (.fork (leaf 68725718556701) (leaf 69825364418639)))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 4366867)) (.fork (leaf 124802288099427) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 64328745918563)) (.fork (leaf 64328209031205) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 59930565173291)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 901291679798411096616602468428) (.fork (leaf 4309357) (leaf 4358509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 64329148555315) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 68727597867093)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 69827109511255) (leaf 69826975260759)))))) (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295481)) (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 137997233119339))) (.fork (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (leaf 69827243728991))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4260223) (leaf 70927023841345)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 74225961426947) (leaf 89619258433539))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109412615250051) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600))) (.fork (.fork (leaf 119310501748873) (leaf 4424073)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 112709673787525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 114912723607693)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 96217938927759) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (.fork (leaf 4489615) (leaf 4538767)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4522389))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4522391)) (.fork (leaf 84122774184073) (leaf 119307280507017))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (.fork (leaf 121506572230805) (leaf 88521357615247)) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 1039938548413040041170150916132))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4506021) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 128104447402025) (leaf 128105521160233)))))) (.fork (.fork (.fork (.fork (leaf 128104447156265) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 1049843277800734667185996464264) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4555177)) (.fork (leaf 131403384971407) (leaf 131403384938639))) (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 4407727) (leaf 106114751783081))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (.fork (leaf 132504104607889) (leaf 133603213631667)) (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)))) (.fork (.fork (.fork (leaf 4473267) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 103916399648923)) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 139101174472891))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4424125) (leaf 4440509))) (.fork (.fork (leaf 4522429) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 106115691421761))) (.fork (.fork (leaf 106115557105729) (leaf 106115556974657)) (.fork (leaf 141300197728321) (leaf 106115288670273)))) (.fork (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 106114751668289) (leaf 141300197630017))) (.fork (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 112713432342661) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 119311441666247) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4587975)) (.fork (leaf 128107668906057) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 130306960629957)) (.fork (leaf 121509793800333) (leaf 130305886822541)))) (.fork (.fork (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077))) (.fork (.fork (leaf 132507057660109) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 122609439662223) (leaf 131405532684431)))))) (.fork (.fork (.fork (.fork (leaf 131406606491791) (leaf 132507191877839)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 123709085573321) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 134705007206549) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 122610379350171) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890977997))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 123709890863197) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 123710025195727) (leaf 140202833862875))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 133606032564323) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 134706081079523) (leaf 130307497681061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 131407277777123)) (.fork (leaf 128108608643271) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)))))) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 131407546245347)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 132507057873101) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 132507057627245))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058063) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4506095)) (.fork (leaf 132507192107241) (leaf 132507192074449))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (leaf 135805995344051))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4522485)) (.fork (leaf 140204444672243) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1242968575345848894931856703606)) (.fork (leaf 1242968575382764907675556429942) (leaf 4522487))) (.fork (.fork (leaf 136905775554745) (leaf 136905775456473)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 140204713140467) (leaf 140204713140443)))))) (.fork (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 139105067180221) (leaf 139104664527069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204310388959) (leaf 140203773386943)))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4555263))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1253401)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1744981)))) (.fork (.fork (.fork (leaf 1761367) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 94019585925161) (.fork (leaf 110512260587561) (leaf 111611772231721))))) (.fork (.fork (.fork (leaf 138000051691561) (leaf 138002199175241)) (.fork (leaf 138002333392971) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 1138755)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 14362435670) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 15033171987)) (.fork (leaf 15033589856) (leaf 16643981331))) (.fork (.fork (leaf 16644202616) (leaf 16912449555)) (.fork (leaf 16912638076) (leaf 17046683667)))) (.fork (.fork (.fork (leaf 17046855806) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11544059948))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14362632278)) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 17046683683))))) (.fork (.fork (.fork (leaf 17046986878) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 117659019165736)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 13087637548)))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 117659287601196)) (.fork (leaf 123156845821996) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (.fork (leaf 13087653934) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 100067638165556) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 123157516910646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 14362001475)) (.fork (leaf 14362894422) (leaf 15033172035)))) (.fork (.fork (.fork (leaf 15033983072) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 16912449603))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 117661166649416) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 139651399532616) (leaf 123159664394326))) (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3121163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3121291) (leaf 3285131)) (.fork (leaf 3350667) (leaf 3481739))) (.fork (.fork (leaf 3596427) (leaf 3743883)) (.fork (leaf 3940491) (leaf 4071563)))) (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20737818640) (leaf 25301221392))) (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 26911834128) (.fork (leaf 27448705040) (leaf 28522446864)))))) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 2465811))) (.fork (.fork (leaf 3088403) (leaf 3088531)) (.fork (leaf 3121171) (.fork (leaf 3121299) (leaf 3137683))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3596435))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3121187) (leaf 3121315))) (.fork (.fork (leaf 3137571) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3481763)))) (.fork (.fork (.fork (leaf 3596451) (leaf 3743907)) (.fork (leaf 3940515) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 22885498920) (.fork (leaf 25301418024) (leaf 25569853480)))))) (.fork (.fork (.fork (.fork (leaf 25704071208) (leaf 26912030760)) (.fork (leaf 27448901672) (leaf 29462167592))) (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 22885531692) (leaf 25301450796))))) (.fork (.fork (.fork (leaf 25569886252) (leaf 25704103980)) (.fork (leaf 26912063532) (leaf 27448934444))) (.fork (.fork (leaf 27851587628) (leaf 28522676268)) (.fork (leaf 29462200364) (.fork (leaf 30133289004) (leaf 30670159916))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32280772652) (leaf 33354514476)) (.fork (leaf 33891385388) (leaf 34294038572))) (.fork (.fork (leaf 19932758062) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 27448950830)))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 19932807220))) (.fork (.fork (leaf 25301516340) (leaf 25569951796)) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 30670225460)))))) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 19932823606) (leaf 25301532726))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2465987) (.fork (leaf 2482371) (leaf 2695235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3088451) (leaf 3088579))) (.fork (.fork (leaf 3121219) (leaf 3121347)) (.fork (leaf 3137603) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3350595) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3596483))) (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071619)))))) (.fork (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 19932971080) (leaf 20201406536))) (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 25704333384))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 29462429768) (leaf 30133518408))) (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 19933085782) (leaf 25301794902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25570230358) (leaf 25704448086)) (.fork (leaf 26912407638) (leaf 27449278550))) (.fork (.fork (leaf 29462544470) (leaf 30938939478)) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 19933167712)) (.fork (leaf 20201603168) (leaf 20335820896))) (.fork (.fork (leaf 20738474080) (leaf 25301876832)) (.fork (leaf 25570312288) (.fork (leaf 26912489568) (leaf 27449360480)))))) (.fork (.fork (.fork (.fork (leaf 28523102304) (leaf 29462626400)) (.fork (leaf 30670585952) (leaf 33354940512))) (.fork (.fork (leaf 33891811424) (leaf 19933364344)) (.fork (leaf 20201799800) (.fork (leaf 20336017528) (leaf 20738670712))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 22483501176)) (.fork (leaf 23020372088) (leaf 23959896184))) (.fork (.fork (leaf 25570508920) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 28925952120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462823032) (leaf 30133911672)) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 25302106236))))) (.fork (.fork (.fork (leaf 25570541692) (leaf 25704759420)) (.fork (leaf 26912718972) (leaf 27449589884))) (.fork (.fork (leaf 28523331708) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916)))))) (.fork (.fork (.fork (.fork (leaf 33892040828) (leaf 19933413502)) (.fork (leaf 20201848958) (leaf 20336066686))) (.fork (.fork (leaf 20738719870) (leaf 21544026238)) (.fork (leaf 22080897150) (.fork (leaf 25302122622) (leaf 25570558078))))) (.fork (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 28523348094) (leaf 29462872190))) (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 33892057214))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [299846663685100533998850050,2795589178279578608743152335584827031729545696354209435654,4040896236944540014442923462668,285803329859308732636102202275495612436,40648345780556591932503439260586119,147385979022,319035490701483669138864181300555681936,249914985269416724659593102111327424679,334985658515652789990457702792176603317,24340595129364760496257937382445238,10397347780615468719630871670534841109873695134828451991735,265862476033365626952860601650311073986,43162096766047774152942870219264195,329669314667782341296265542130132848836,36997412993723310739679069849522374,35569520371000612753608,319035409274727554664651217962120777935,334986226591506927531424742891830644944,37930847710031327006930,138792112339,139865002196,281815159094115033863545688605492252886,265863855316467392913848121517423464668,265862475864980392987137256747411443938,45110475893359959425771834543509735,140940972264,484807885930895959371387113,18956766014729753182909083600838352734675013876,139867361525,265862476033365630199739766799394672888,43650142401897039155247632450916601,146314006778,3347527697054309484932488564988,28485105885198946078974,265862476152228425857607645678338052352,18418250380649432011517205115310339,145240330500,18418567331989838239479334831395079,200727544564406592507241439458740343049,18824324424095979590810715439763724,265859879558094800544794316312158933269,319035490404370804974719485047160705303,42918232394773811676058716882440475,2613538739826554216375616409903186559635740,184774861394688238846486656378275467550,5513722163490229207146866072659611732147690786983949933279429642621223,370019630803456496115644676328356542236807165277757370951979715903042775159100,45168411963311957861145470041415122031825737451102116540283705743980040517,319035490404374431752070216153469817166,265863855316467392913848121516618158415,265862475864986437616253342092771201361,329668097554835395487816211103621845331,494487705428296436656476506,138793685347,319034273459790959834868912087643459942,3216468158432494309525731917782912649039009340134964901336372691964988829132722535,28291976046104722629825180722663832338401465766219007863960524817107327962338276610408,2994147346986028353537152774546727530101487867787740574602660274225310464496767339,3008968734408431786498037060331442645996631112833165753105869012662988232111886700,15239595306857258062442133891477323806632227547399082781099816112300091151310730760557,1022711928255837969904792417423616080522181537687293068215649603126904390633793565578996945262,8511596058176360618822963381917422629668139337602841945488892330285197773177893838547711088595311,47929110503680919252719458500450030155278845169400299310176685034795897200,10029417158916787571281164329257021894716413613627085459835,319035490404372014638426850633068843389,334986226591490000208748882253810766206,40242836246227191659959081829175680,145237709185,145237971330,133428187524,147386044805,146312434054,56226991077920275009935,11182284813075556605964545660575170697285347266140484145553,56226414581983599497626,291121621600902208966333579933303640476,34076795542902018856058981271605662,1633483645677554510311172474085611565093282,1768356118457221339223348469872607671643247975795984175937198667051412025957464569391697564071,281815159094116242641683191685897785769,196739374185465904240951760203689398699,24826828186438632118836909507678637,196739374185455023465907422772567740846,196739374185465904240987789000708428208,249914984615784381850354494976449843636,196739374185455022727911539234283033014,33103031866897103370584529874162104,148457951673,30507200271690417996945696361288123,40242836246230734011422724123496892,281815159004983351034890149853662548413,319035409274733600474593113404538360254,4009412385418722377097138013330357500153949505541649353198584209887776611434697152,32845106261350173807541216056257360412839143339578790646991566994099554241264546943425,303082807254484882484119864774075093442,148459786691,319035490681676628510171989515533554116,4098340709952981215182440529817029813385260853764861306380887634405853894998168006,26612502229794678671862617197515208,4016823079129910613604246556370913526256558784560250349297109495264283051731653065,147387617738,149533528523,148461097420,149534314957,303082807254484881893733980223261905359,265862475864986438796935045798383063504,27586176718507063225292477729247698,45516262685145530513867681840501204,329669233399483760924209078747272843733,2482854357028740152466532808236059095994838,1365027925357724397160820945371926855920017106687758810,147384472027,271180036964461581656358234543937556957,44542310883356645489690779599475167,150605435360,265862476152238097264218605906458841570,265862476152207871757418897952702206435,11285489357459730314209831646181023540432605673,329669314667782341296265610300122206698,30505982130226771147785024806064620,41701287818554711450621881805279725,42025806372213138177405037825855982,42350324925871564904188193846432239,42999362033188418357754505887584752,42026044085716671852905351184978417,41701763274584853882418668126671346,42026281828243280609201824147247603,42675318935560134062768136188400116,43486615319706200879726026239840757,4046465853974663559632680728533137630666995900634654333691210636770308812919476726,4105751403664169451689549072857585839487870132783462302479412919782360335295123959,4135394178508922397717983245019809943898307248857866286873514061288386096482947576,4016823079130085871358133313206366145398559479405719264105182414005216482822918649,3987180304285332925329699141044142040988122363331315279711081272499190721635095034,4061287241397215290400784571449702302014215153517325240696334126264255124604654075,4090930016241968236429218743611926406424652269591729225090435267770280885792477692,43974759936350452711068436839404029,43812500659521239347676858829115902,44786056320496519528026326890844671]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2031579383618505846724668347962768651105155649685094973570949668700844231452647251872549266651268606828601108453779028444207126745071294201318916252535872080109934949612598628130775279254701321669080702141238767268212652791972357973835384625422513226464173056662719847887057874454765142119053683904496059460461953243422729369506852600336725375883652053441429829984566695182215449688435215819631389317906777963946753480361752739515197197000471252457605408579548946335493943392821622669603315209374068366866220674780124466681970878983012122254799060131828214019264350093028604174475963616320277553857523572063595221885579835320622381498434009876872275731286119713418855928086263547216398821666639918231545208507206598154312653920146513148354489642670922333912501447190799196300362297058966926573549112765259615118069952515638301795773512900435129175240304976917654343942923537592209257092765767647033193394250041901866711634751768086407137702962818409324781196427582564247783392310596102708879096219750631629953664606127730638488215162312735928574499315335699292990375371279229970280911760314888744415818153979486933416469855157019656031859776489442558462714688711970056539576800871315025510195204872482448717566457045768028072976583883163850563637204835785732456637840173466137486943738076796124440784573972220366890305751195315935581522477573765984861421829449030900280591761471976492325879213739314531277505212368093049101847938141601628584101489879890030084345505663294410504536570563977698012870222252884405548155506076997408858953917724479352764462128323715306399222693340868416913950152811660402500874328683059459343539647374337774848486556596395237014100226925532158355816766880456512497310547883194874258014464323172301780595964072003299230643434734990190030014900250640544841217544215944027334663409237954812959322086641113493949476458989252674849076643251191521135251965423526436668840758577467872683252236778632078866108778845529562236223717655193327683194419672693913339981698590795073995356773475040774203739954497723279850657474492800714035862472417981650303739634615480456094877948949646488269000933918510904793605705655572281147613866878306007658701728149947330918684669387708107222049044463807186568137295753810842156892846801131968208929857937307196223791241794452964672496169157917033482411466270179263657487536442744933014685765147341422177022344247316884514495625986507274199072977592924277968241096179815948176963543729462384331414996277663306063256646579411989002003141985518573846237572090237666521393200620151347406498008169719770490239633956849758602588089941197086003908820556386094341588839551078789309663575364134659016436349609606891666822165353389762596585401603264461547577198470259877035011627558363423654805505245074265114721463262012014764281612603325047082809868750757656695616041392416763436456539005891419377186369939526832882089091746532773654247178644653557668759214148216813058235589660414481533171282759708675538452432184146230182696930881237936625605022894605911313566536408684122806128522998354132216276885423234978236304788061796335450241219351118470305797857737460855954005212086699576763446067260914881931563082068979880699630612306815909338929104503965175861436723818861560801741193258451690412044023709598926659111469798716960681886411689063260169193489018274421316614481455656069584320491303740895336008495018280678888749799170810069376437437527685775166250169043757954124532779483537354)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [45434994447018386152554990564086274,138791064067,138790277636,138792374789,41944676733798531495709248820711942,41945152189828673927506035142103559,139863691784,139864740361,139864936970,139865723403,139866051084,42269433000960491897992718200410638,145236660752,145238495761,145239282194,145239020051,145236922900,145237840405,145238888982,145239806487,43893531317140859200334999466349081,146311123482,146313744923,146310599196,4039055160263475323125572185492581604564386621616053337592685351393802372622520861,4039055160263650580879458942328034223706387316461522252400758270134735803713786398,44218148851594272756155803854836255,140938744352,42593713841115384949275560861864481,142012092962,142012224035,142014321188,42918707850803954107855503203832357,143087211046,43242750948432238402841872903016999,144159904296,147384996393,4068697935108228269154006357654805708974823737690457321986786492899828133810344491,44542568424457712653901311507501612,148458607149,148461031982,148459917871,148460835376,149531628082,149531693619,4127983484797734161210874701979253917795697969839265290774988775911879656185991732,4157626259642487107239308874141478022206135085913669275169089917417905417373815349,168822341306323534442644873271630107190,132933184885340708902957803887639138871,164842770223450787612399675505003074104,147559723867023382816627316339329929785,45110614493072497105388736814780986,170161305522405198498319906632558711355,170157411299761297377598508760310223420,170161630040958856925046689788579418685,170156843362579415745898348038470373950,2297891165050670612877856215616,2248321579669011972827378881089,2248360270018182584582919164482,47929110503680919792193811499406913501637553017049232342404098505834172995,392635273246154090518277821994984454228394694840693957682662682124632425435716,30506655569610208934435771281084998,365496502317630414250140719549161075451841780735808175610676303006019343815239,16876707997218406375844691342529096,14280401111625964032904256090018377,22554574302002168114535991966011978,34076795542902018856058973218509387,4991683760158820860556136419916,4991683760158820886948710453837,4991683760158784831759117455950,4991683760158820886944415486543,4040897443361007893925282976336,4040897439819106924385876054609,4040897443361007893925283369554,4734189810298395324043813130835,4654922961124831598195174478420,3763492480381300689683561189973,4040897443360881786538109964886,4040897443361007893924746105431,4040858754192879256252285456984,3783299521305050712456902414937,5051104882929962842485103202906,4258801487528998338447463879259,40891804018024022215632043527377500,2990996125904086208419263091294,2990996125904086208418188563039,34888101789465364865018655418028640,4892646137688395506226247963234,3387146614605033934805225116260,3387146614605051960198850876005,3387117599499919468166973690470,3367337155829644687171580990056,3367337155829698736964179202665,3367337155829698736967937299050,3367337155829698736967938871916,3030615042274309120559030014573,3387146614605051960202073674350,198068764460375793728817864608751653487,3605031317730906067128516219504,3307908780684068547398021354097,3882421773157893877671758271090,2654235326722504952678078091895,4833217761362263787724288037496,219339008541363719832000028015075627641,3723878398533908730527935631994,3723878398533908756916214698619,3723878398533872701730916668030,5031297842006212819711761977983,4952064842608042356492755145344,2990996123838032846769093022337,2990996125904086208419262304898,34401264537855839076643503055573635,40891873363221060489675871935042180,32453915531416555043027916178330245,24501794601365354023634349066752646,319035409274728764623614601508596748937,30506001937267399695828636403503754,215863783991360026760662655013746053667388668920370111645681948435526985028263614806168203,33103031856013376667035917302731404,3367308141019678125712683471501,15239595306859687625437558955286843220680117541529552657510291267459936142639457047183,2314058351407430648802388578612823298937488,38944762012252295511121753501864593,32453885830527166342785339377586834,166629385419644090801189083922766481670329281548947,666212469398547336693089140055525735967082066698223412261686559543471616988660414897628495284897874865186349492212377,32291636424574613711617968346075802,199398154735203475227950520508493468318,1365027924599411942807367939304759144180458467222622880,364891908741540593091378091121184084641,30506011840787713996911622384947875,291120890849837898483458291631384105636,1269246953295293873207206911175704464070579233743966886,30506011845625926573037897893188263,27747534802792970719015794819928745,33103031893493618976058963810030251,303082807254484881893734019809438601900,16876708003264511321536722106847919,8378060201783972566357544387029934158494566576214107321420375328377777319295719032935034849530544,41378651200962255605637966211027633,329669071140206929202052464347744572083,18824324472458768444223765541556918,329669233399483758415451884722773824183,463035414252748766247490234,30506011845625926320801134388351678,281815159430835933474880638422035305152,40891873363221060489675871934517953,37930847710032938406597,449626692154106441746137954046129125234618072317174913311094615652058363794121,11330123519617044201834305408301704567724249804,16815698448429446380224534760488753492738020052,16815698448429446380224534760488786478623724250,38483127579149731377223936786086287721021192878920771331030578234772159070420062117608242004167653013931314320096,271180037271510610378740736123195364065,2941483366530176263968804377319,338973910638282798364108107758744343272,3134950527498510469258329934544746420046054581346731813572600535460016656393900782,34238985495088146722386423364817647,124842764590739396401384757682996195882263958359381222893601979006259699636277047587443443,33103031893493619390405524838421236,4991683760158568623784039518965,271180037271510610378740736123195658998,19960139378827648578792758921859833,147921341859509357746309286074198913483868218630623663359466869479213973432697649010838505726624338685,2052698894058695823760063298294706249765630,32291804823107943934244923040174847,7224068506856297216,217632032430478203976815361,3971621163802630309371117048580,36835133924361464179372770690437893,291120891374731729285781130300509328134,33103358710874244301639474783458055,40891873363220617767842298336121609,24016036887874255834744861137048333,167497332467755364138630339294851765007,142242000547817781380734565951855661841,370019630803451557392432901852656188585494957859547025533967526646618087166739,2177964679743216948405753035524182314062612,413441664267445130676272021230914154030471202109162237048764120649585510781718,303084186705935610504063659309661426455,291120891097433160043116039172976743193,149091008780065036875210723805539438836380535886618,40242836246230734011422724123431707,26566338151190611399453,264537061606031335744268153004509729568,204715715834678618530095582416776860449,1520705618576899636024408867811401691915327575013593891,307093723763662277548086054,34076706411219190308679180481565479,10397706959259821905587907771238521048732123307904255398696,40242836246230734011422724123431722,119644637841643720801884393238174110513,35537307324328882912408855878767410,196741565438495168950199081530099503924,55635704398676391727929,35537218124944732582975341588058939,69180182227384993208304590467888120840903105095919178108338563318094095386143360945123559859398841151,6484280243507652239754878615792318435506152446033165628734484590039873,2177955374092244187550528059554800274510658,2957093878429992793087724901571401793583431884900307907207993686423862089266959171,319035247015451934377179498607323124548,30506011848043777960028201499235141,24340595100350540825506837190480710,21743495796511498496151558281073479,2912629716162863374045073643328065636967776210788701930616841974164823447485223752,40891863459698679883064842097791818,421583295541980131588533026868534023088251813544602167450493361555439873626956,124842764635203558668514176725245474397289896744401041728575463626114859429339719391712077,33103358710874244175527688758629199,4090931826597952045761904499164275708025491346587864882146470473536491073356632913,34076706411221699210003795077600083,33512928344877845629743970701804012767246950002646910601316582713080190090717291025237,265862476033328148629048984453708780375,4009416005247266497926502631772483352070950977188863968930872532313684104716161881,2613538739339776394350457057030856751715163,124842764635203558668514176725245474397289896744401043722741995664187724077917864218792798,124842764650024946090890653032078858382318494196850291726366829711825366160825391286784864,3763624253738522689211404784481,218009618266480426269533672886963016546,68633069173014303263601003618549220626387489392366921822265640499259651013769801066378742921424474980,319035247015451933934385583244255957861,30992789678530975436446945351537510,3783414369405650202001242264423,380176407275923842260080016913644009504578146004177771,30506011845625926573002721305826156,30992779767755925355850484384502638,319035490404372015228848794768568750959,1796857725436021511875542372921538752123760,30992779767755925229732102632084340,1484698237228753481228531742877358389854549648007533431,319035490404372015081094682800634729336,3211666669366701461346791100682493295813825403,30830530399284353119650688324735868,40891873363218994148061856455693182,24989711368122979023220606944547713,30506011840787713942842038577435522,30830530399284353119650682955797380,249910522426246831590897836140957569925,24826887607559927467199165157151623,2482857681396932593296603055000183994848136,329669071140206928759258548984677405577,204715715834702797636837746147764376458,7553036037768321999805704986837635766402400680425246036876,4179574539400897930092743857037,329669071140206931710809658372243592078,319035490562834385624435375843436401551,361883632149295103080253900277266952656081740958551834948114273668943493731221,40891873363220765341790485939491734,353595011656118440685056017081438376856,2613538739664294948008883855871606810219417,11240909647793338245559957897831933917141210010,329669314529129430118718006656287380379,319035409274728763590578918982352376733,3763604910925408855148904453022,3763633938869511260075741549471,319035490404374433523083748017005663136,38944752108731390824156412240728993,329669314647975301553089130066223829923,204715715923878002532761015540516000679,4991682551232749009157282829224,2943992392770128611808206880666444929203016618,329668097535028354859142040314178966444,61874618340943343427809297718954421303524523795779770032165805,21824526406976074435153575544984494,204715715280070600155092707460337734576,204715715923878002532761015536757380019,30506011840789780032247877854729141,281815159004974887520666802760361186231,184166245466987527707668448957139101836551691113400,4090933635849346378827457992466902779480548043248596105824258657322314080112546746,204715715834672573900997430096401896379,1022712426975604820747715270247823596216769421923370255383819906208845461069158494569452213181,41216362200273177183299364752069566,30506011840789780032221487159350207,204715715527663444158223212092111229888,34059274318991254476865879748022059732048587700647242415971953423548544678530423395267,30506655569609765996367835937412038,2991065041759606170366186558407,319035490701483669729015869874115711944,329669233399483758267625693162247820233,2991152077334816495581725660106,11330128965464792009358452805232378657444533196,265865153628345960063431576791345009613,265865153628366514163547994210236142544,16876708003264511321536723452793811,168829319118902086851254227110924686297,46935259028090341994530424368282679152713205622011379633158513540741141468,6807799603513459917290882796836554003589798179103652498507727913030622,397158401718447540493646312910296947540480643646582431799875624346270817784800,38944762012252738395109109116441570,5422347146567455715,3387146614605033941402294883301,2613538738690739287034784303171655326241767,53119223754814687172630808217778703216915034674520659355207115703299281898,218009618266494932641373158293383517164,435152680999460020077861925042618693302516322478552341254984359346867961271281,460617562613519507898078196,1365003079071577317457758001240426142844150403746632694,319035490404372015081022607610384225272,1860302161371346200780693386413408354167820455348433233532007623438475232590631931,319034273459790959834868912085764412412,291120891097436787706018624986838406142,319035409433195970132075746549423936511]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 72883767034096729904607795307279463305984054908667599681060696860739523246840395415206424639091893718425564575219939781645232089090414619211127999660522682309599421124529223887432185695079389697962151280871009969067574529659080957112718085509927596018147806871771550352746029978781299832080385163511708742397856641932850550786654278630853593628960009173821828239539904502328055639918982526718449866462009973101866212054207833001784362546298789834676667267240755683814024496112022308963201209323145073700732221947830183745664620914344202428041714427176282455688703920193528657927304298261904317556266263421822402865166788781359607507296481808424323402703857346421227409850157223568363834284454701785509658180899605044788440794976237403041642115414214627806106722177990473228318295619017311829000893962457427016908258077077470880991812323576203100346616641519691739405796597197943166059180321010074489028561272355180634635083939930261141946100316994192646118814139651078163274128874935779959262993772731039582193317537607440091161688912932840657968198227293804167918145963450937486464305973418133847427543057775048061461136102167144299700592214175691700297604358796355135178487166121991167108168158395795039481014391711439264455079401378278496637969607146571508511862228545161786930817502026527505959715116007284242505933606104433425922876355499633898247046880733658845023813101597324433844707553365005352050420833984655609166827394979410851457793471413046409696150402689453574825795240388462224283508915438986958010338357175365564878870178686842219887852665814226187046536912251450803535027615925721523455270244372941405215287242469080676788543625015142252204462410471226747087567589574362691095729181990780638238400473923638633583633542171232532387875117159606315449845872117741934963798417190704849204332274024571737189433204355879757376878514080059698133279772586351856105666978196647752198678566564443545317720447626812981252557476272569845358585962894619398760029123720091910412879481600885981965864677390009927935986004811935148426840636349038341132919965878583770200793521038910832245746094177533992976198190360353234265004854168089301090019408687970522754493983257507767950249233110160109486171619265592344485655654085715887573975584770176903080235229728486234044241932377240319756381115403226372221387798899718669366805609845076896332562423950691501700459862222545765473797091379946487667623800721563737493322876263820714215075451330962668953743498551420179179750387004471040811522656719427233147481256742759317463335260197666597451923125092279998924477186134504952479712343742210693413197636377498848772595962423825413039881205884884273749085717488394266507982326874816814965870962060136228022591449527830839055754642466449786796428614387321630921026137846230599503766352968740890850306750300938112266767737575178317441623050308204889451739096271108307107176375539852905470532394118809311981777385565924620499600690738406018027081018629228089319278889630550251805400460904386867333010781002973790593433308844426118262067539911757477321147660544224563064846750912560106029207520621042220541729692885809686841273898461738892180456655661460253372210880319309744466120102922037150925924614387597391304151750795022311971623043108564985831314490887011778550481285309206207705108096889687292808169331356998260682770086612219905484932771535307253092014269036601854474375448108947553034797039231610676354455166003598148985673794519095271249920043372319670013020938028357088068131255655494463714311066141275019239258430769925925677325980448902223650261181018022509501223485516034138042181183746855290980789257224200576766998629593212085863355600365455607388797111957867374647978329891423398045737236592541782212642860497226424697126357444999616079006839374479266626890126648655046024579411479298367204218853723353919493193726304224093835257068980720585530534288668787392549282102801578419224281877550069057806833515917531956368126459045321223938927281829549840274436815605951052037549872263918851678623938074945141790734022306570077488870696482367541120335576436488959869782702903539205988173909542289522863062333366356315326353943312384353283804142090523016418975385635146486046940989628038)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [319035490404367178935094348918694089730,319035247015451933934385583242376909827,319035490642062546810263893361898296324,30505982130226771093715440998061062,2047258364033811319661387221237602329236488,8378056122241039219466540834350047232726077579048623861596243277689886845151197722805124283962378,252563705030931376126954260425126843403,111558165020048885746214592779797964687090170557458506813740984535125884201835404506504997489748939791,111558165020048885746214599112288394120711884395009139041415662376746186043367284299059243822408733713,24989711416489013981043327020700692,204715715884220399208252957141313917973,1039013190695423196285777897651200038272747169681848814110908169412003073855182931010889913366,69726994941181777095029592910595370095671671645865505699057683208586162959850166197342544789107315736,42920094367816433475779484060849178,41378651200962255659681165497799711,4199315081582879372452476130336,4040869635853421361221945824297,30505982130228837183121280275846187,319035490642062547843209503895595258924,41216362200273177273371357299479597,816266682991838818778332534402065935880997815339758458670002770992,38944762012252443229196128323900465,38944752108731390950257203954586674,319035490681676628067450105356346201141,227087665886425103300249626845996447086187869986838733744737884290047961207922,30830530399283615249887734573470839,319035490404374432932787937660447495288,329669071140206928759114396404884706427,33103031893494947555998623135732860,40242806535669791108290323269817472,291121621571191647875658270575586645121,369545018587740310148280724233217184900,40891873363220765341737707232859270,40242826342710419710403518674769031,33103031866892675971851859368383625,9318698385400591329472852792251466199440595878303808656525,6791441433288086670,5729401736827434325504202193355768776644312402202029599263583503062159,5850721496830151678933203030433699039844657857353356439770046247146640,51462804631589371384680780735146515858517595182163376392954389207877096596,2060145019191591904061881324695,1743213026321420719620910224536,2753243933349874037418138637465,34076795542902018856058975634429082,2060145019929749903983484867739,2297891170954439494140212548764,359067793765890657222759581,4159752987235241874657971901599,6484280243507652239754878615792318436885356299081479217562897677489312,4991675295168948024369145943201,4258801487971846296999347590306,198068764460375793728817864613315056805,21743495796512383939867094728938662,219339008541363719832000028019639030951,2990941723799463673539741553832,18824324433768419273541642602255529,3783298311493228867758369248426,24989711405600417246976269611570347,24989711416489013981043330779321517,38944613459446695785718040371401902,32454242386275208689749951162651823,38944613459448024149449728915936432,1860302161481895462089545770909038479086928410831244181269775888200489027237516465,282477826099539874121385304745142916274,5397723248485628998554175280307,5467047890685610293948526236852,5348205646914213787558210311349,33103031893494947573977835125314742,3387150244481545789673023673527,2052697564505547653836002778307406487196856,2052697564505547653836002778340392372901049,20446451717255293473953898838627514,15239595286955492724778412803100121567659174604416653185194725494296849769157514433723,15239595294192498302110675418954938767372863061138951626694341058941096171079919670462,40891804032532165248837301326058688,30506011840789780032221489575269569,319034273459798214422840296787445552322,204715715834702798374707509096146441412,3723878398533854649948206535877,33103121008252814646752820758975686,319035409274733599146247396112355824839,20121338889511505961515810343228617,149091008780065037605456717042326952270141921432780,7553036037768321999809028056827098056084660198075946898638,522114313531029691444140985294767984757996711282538827565934220047344577994964852690036161883644382308326246060397776,6699959816844857358112214736488475480895249601413490208583313472034001,5513722163490229207146866072659611731255215246821705019414754621068498,6160760883501844562218874434748082867422506712962678758961241267049683,5918121363497488804066871298964906191359772413159813606631308774806740,3030625928657217708396455761109,24826798475877689269710310049158358,27422946905149826026989548906583255,2654235326575021078678824129752,38944692687610538143571344817657049,3723874771756449886634237400282,219342984062014344711117714778482644187,38944732301691795347797735627560156,40242806535670676552005861328295134,43868905198128947791579461660182680799,922003661706373649543180477512186629155524927595582688,12359528821989312799237985920685984221209316862271096362209,392635273286594014938377663497334255131553955460261295244193386341742677791970,319035490404370806155329021205692814564,271180442929595319999638632265054622949,1022711927466591678969533960287044296780404059337202770826720941280653248773757211999723001064,5239266913862054833789530641641,4734152332860045432391905285354,170160738040838447601477592896631084267,319032975355870601331167012330057798893,30505982130226771129770626296583416,10750184339803433020231973856791067047581062398,1225160094983707085903699117861883165938947,3723877189607530627757351015702,265865153390682024259572017104729675035,32453885800301659398955601280636195,421297581372109035452750818854424090787868489334276822305210766634,27747594227541633876099684167783735,265862476152228424824644020745326302522,27747594231168411334943571691902267,2613538738366220733375176948666413886739773,36835223056044292726752563427382590,5910000292994787047278970316038871810459435558745267508584,38944762012251852753136214227260777,41216391921714895419089750548452715,32845106261350173807541216056257360412839143339583443026155970215832814472760498263404,1860302161481895473610287211968336885800588332457739249741506258075507835354682736,168166896007514349324178712708909503863,38944732301690909904082197569082746,291120890879548459426307418228157781396,353584951580955029456525739244800513468,1312287666388173724640473214044360005785032,329669314667782341887047811617607128541,227088549795292484678222146709408497656509827592008661013562296825563545343454,40242836246231619887547615263856096,319035409274728763442752692241749251553,265862232476082076342284162620258260450,1269244030291959327686967436775906578484686077534148068,2858428380248850978979040341165996125558245,124842764746382058064988412022547730517703732736008594496010627548335754024683426361644543]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 133875812442726069416967772432202746653284769204167499373411211282249147529008712846951218863940109270320898232693584208025416150543061728863433720276060110750924377325170400083925635383193436944931995804938127686830790676833590865975743499519615899254304547117867278585878921956950031354665122164049250255238871952957492206916325244584407408460957814977741209301556063062046755251853124099835701836359200931012883769372499859008757283504056658060764158717900665949366957120414009873287079941213675943573608559842690272769849541643616106866397462445898508482106926602863300535012225946926535358490721110277139787182681910378189294697023701583575312690332235891578448643871979887908798208409549379418879786475921541400360089478317235503788255901797879323408703344281272034910316933413597326808229034688025638065397809388961153094675641543233503355423189504331615008692165151951454472413110082189372198097311993714577601697426942382716324860331872050424036703882574758477758074279702224931616450331121306128326691664258553283474444260042933386139277408600149276482843730095524715024358089719207979690165306814343308883424870769610099352909781165490435025334658212672436364222839493418386799492386016293151292559802604314053934632207032927485338039604009572437017087421154843629643509971530806854247751782809973962442940438377504059404192735131434948694624256641060078470190988025231915918936170393398159127526934885250834107402805473999076636018246352390971042945038131098262074990712985470525640311717056489694609134173889299391259807358554928730120939308312653705722546784441174450403295627469261960202308327589947017479901791111754146882710963430475159602349301099803840222606929026342580134276117564840403492149014716348125487563977752914375405839253629862256810820691895678728637281693061683641037169233327815852327111473771380656193829928525681086415214000029331303225977205921298829070910137853383688123558494354280197416081161735870685118767842239282077627821413839942039709393616109709552952902968066536522216454827180318503793857174181101407949412772312147951496541747373988083041558163578199683390890409289113754108785900963522035005916497239609020835442560464626915463265833759186948779569234247489759086556549276953929697249444436213852809858914179482375947516141152922337820902232081870007364063733251817253351106271788848135360479412043768247927455421659731227833246584556277856184659938436473076530848670869803119526535621784784661235411663221759915452463726685074719056897659346959364154119919591290575410879928428408513008022199601427899625105897318972419377818577196137601296475575338451925016002748361632888427903757314715641673970691903019995959383652967593115723706157607209999902508227710291415560237986174719420483866795799134333834176423906845147989531211894741717465471950297307377206240882947735882576376143461354239021360695932059162455907680212650891302490910311382723351527951839388180327089148444753773662990939008278745120049624501415091231987836140983362958203207353191017871606900485628359788156179401153004820299370664003754694491854743444729851211791626710883768270501887519016873693930951042252827279013610227353910674564720811253673558132853334746293090634841581508491674325124973434747434593505793215576815316390247385502827063222917398904191724758860646640541796148356286157084347557365551540956757053333674341123038692682207705902089745632658633642347438090405934057852415133687549566475895991550527827957274845075799842213098537173330866041158612562359313858078517598697751650290429968216090726886861152885343916324699245830)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2613538072778617655087867055298523621791404,1484780446785067220994414897568717773987419507168155358,319035247173919140771102373584718272225,30506011845625926320801136804271842,124842764635203558668514191536393673558630760853256282017716638213353899566458843392841444,111558165020053362201792030019763460167254961666676593439189041627576041467096756305622611345631024873,249910522485671580254054933223639652074,43812263020971992112173861098854123,33103031893494947555978831926138607,249914904139783146198695514640759166705,2384860347001734430674677651759696778565362,227087666183004265305015960552621795759681308395330927070888850166809337796339,37930847710032937621237,20446788388587765793299765674252023,697775893697233187846645892158094915777045250389696183663744161528,372869224510927031456471472890807588602,30992789678530975148183583850993403,167496845293787693657111243157498009343,496681584174026444219022663087663615239408785486089176693039402157472040556289,2384868323911419868935779125418876475217666,233349987609780717616764675,329669314667782341296265579513528194820,204715715923834481203200828100095645445,36835302284206806991090156971333382,1383067729964322290150238304213987380172561,22123727749190213382068843521576820494615123733,11240887863074984912197657628619219585390286616,24502408643805422017898334552266522,53119223754814687148071965620570672630977560462912803164972315538135193374,319035490691574103013900472982969194272,37930847710032400750372,192414199794651404897193453512841759053194889807091740076767096356712070862326892035997135674974529469739850635778226287995798506129083340591,3390072630955189865107300346912896542901901105,2814902813908429049165974065099229397882680,82030280235483694897738559200782154290190366504007927870441629635010007360343415709783304904569362237,900985438742169208795271192782920624634443411546511169,204715715923878002532706954744747431746,319035490404372014933574755810274187075,138255371325052250088146331120909686597,37045439875956803999559,8378056120747733769725683871353089446512845512461504609096259513351566203010576374034674743351113,8037391314486356850940572110414381001048980926935819780618675212360222855286060810756604813555819241249904458,22123651519957847875628673539332197782985381707,96426042353473640226272527959391495109624083894238692582102860,26612502229795121375705987180402511,303473439558738934466877265,181247613132942776000294778835436436262415689062227,304675872088404222179710804,8378060201783972588588718465334481721979639542121474904216733125662393736046184764374106534254422,319035247015450725451359883978148419415,274551568421541406780880607574846573886629681978025143201288230256302933725803752827066202,92450728745524731138657881690561179820553283180383,1377612576890417142359527563342537069041504,1633469684808157361949505861260407424292705,1312283015550848863655619528704559545849699,305742967216069981009046641445880338277,181247613132942776000294778835436436262415689062247,41378641286560870842080990091745128,68633035761546737858992857011345810014289187541293025868437080534641912546697268241864085208198911849,88065822420111801475619513787135751167280002111343,1484743909288670091974783441077257136939065766070589303,14632392686129622195321713153068894435655147555131480789825548200404003125413562914725,1312278361630151975687619319361633420318694,37731410423488597046944446146093976593642359483038165913083052072457407583288812094449873888502244670964232198123,68633035761545741998263039711870742231093357856377601066690015181591285204076002169242370955824076786,96422462398992846541990006259723374148868655007155658126465016,131243588351897525577893693097787223905458428711963155855289919103819629924953419567252643933529905151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5479523563680518110229026949268659565781011823965921946607623982163946858000403660866768741949650011559123442324822536515228149678174805360056276903211877639359010227193389613858292533287619623143797007479796319760135917526900312465016875980919554052094229213709602028316445662568013985884436175704817260053252648499737157998535714950466671306198354672428018564311976936021591680555588478835407992205190595352731156846423977635027551464016405059383503157507567462338249071702576882996696662903286588113171232301837888630649974461137859656682002988881989320379025060454356627686913921337233382445811756346413518825183890960745686875918807198507996862960654075980203823712635625346678108836478917252520873537288253485496161559649413736750121136000745470036790335066567306151874123656329299355539861644277675864719968193020839964348219637610925068977595512582600691263296729724064382869392933781509304895909819515758475022998015747043120304839480207802732014622282113809611065958415459550927705218782646673173462446870548063605086468021613174445607527695092723120158112606253842995710376176583490128670962634263618026955425174980031230344152739801796005528781834938547212938618887150045778104982747822231672689604333896001854590838239150565180477788715654251936620417311855516870818538431292741088547691859000669586045945667487428415450605137238502963643591458220404915020947392169415626781170785557931379116233837128273001765448990529880315802674431447293800176806277309459460328725808769949399129522732982705921657717515237190137034866953802762702669213198084080288584518086094149581102568677763189879712962330714157760806767313962195056577007465515210004356441978933703410509879781483676504276292274206817314947734723295651921005585609941628653840646383721040080901887584988941302970075556069760538133452366025482070178512727884722515190184999954619138564331472493468358518102210728797108326240585213010413060253457790684472664770865991177049969743746537459381064675722953486390546413891448384157081365945075815931066958473632135368072542490016306016633795478290829943929853034463960817941895211798507008261158466607077911027203171874311828653582990443403163135763234898911528677320468478103488222393625241383802378793241232445278872592622045935777691961441132720298908574907946956197914280841359497922763043758047690721246419405961506257235121125607211156125508966137999188068363135933439398162131056731649381082639315726533227585647617262946373260768971400066328377997491452921312020926850854219254519358811484204357425806986143884289988859146542066689843213685753623130240954773061316065826374953671430106872389046502382498064162165000228273201560704340248663785016450827434416289149245775141223697087856668441051630153377003396319665128328408750171104086654260280471770609150173919828827060054642373901301453712481336568513370853549931718868239513280597076830183487451937577371213293497623230271962092923251855357625880369733595139179718879108713962039536203893835732709730936096187169077817398238005461231426976965652359865919432262433111294805697235658613669498792)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [38944752108731390896214008426141760,281815159430835933474880638420690147394,204715715923878001794891252592133412931,7356780824640326288834309685353599735211386168086915815492,6484280243507652239754878615792318435749531434784719436657896247793797,22123651519956306293636000206523788764974094491,274537909016069746845084800677707115891236373815561175576846296897434696141771049350666396,249910522485676416695203154688720541879,2613536078936475397094898540425503969056953,99641929076151468717825818643073461408021306004813782291519721,20365906453038414108337420548872428,119644150667697816297870712448964892927,22123716860152281094857942453746291701427345750,20446788380120857423046718361213274,16226957768729485148800407407008221,562241828791627247342780159636529720678791257766566151639194808358683305003927124388233676232195785726449,38944732301690467236267626215774706,11285489353472046257530441827488306965240617460,5909997299839879846613365721810971086833696123495664589308,8826332440939519672897563795718446062128190851546652762768668107666554002434920081403709025784585326653872639]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26540494184665421724981361154165322205076299619719286662429515145681531180424123981112986198951153393401852660088500765855131592543243055501924867204607043579176941627413701764464635661710674279999737212357853426127841601941857405643290504218585797936469161411996295004333767260587442989381073433162662357436749422435913433504470669068799836883939092720362155844871119336081844038264275089348438355760677105469833508830484897684243541741627864116675534591908476513217688206556045393944584791760286921983992617919247833535706852879353602562871837556661534452310677439173795411443440771630909193578198316296611647636068869550538051116601679774611199812457336287685209274074644149764410868636604879529883617261940545615756279034906830826258557560870949867349371156524792090707652932140137412996026118233581898210776447365692267731533427363533139205766338029402672309310447252870881019737476403423194843176269012131793622997771733008097375223857136202215375742557979059206814261675542520255415059262535677354304809966373487096183803212871006590642726254481461551436447474644107738705032090358022895069915329370187273079157550818158986451997758208010991747826507311674775183636256530374682303611666754573258534330979891816844545183860312086114372451532933707823329021787324025446884462795461699628633240837391563561483194902039125633350987205701488160425839953107403472184778480712137888524599813665453896398793231012242433690174682723307563964070517492600036305788519186381972996502433052667665642051179888809682767859577412991989309557787423529892819188346149845706483361420168993098070607871618092332304978319425091747323205714184590109721683748604099944572630545354771582674868199398826380863034177751403617501631231958778761169928036643799331855306344363763418429650343364599227281957799462581711070036476800122603269109987888010546569635068700488885562174642162078273322953079051534552126618707599780199373624901195149218053964330122516479962163518077122231834986828045084406634547056610558433020586181485045970513781969961137418719518467604378241285005649487594494286780331331075150621634178635673418264572862526939611368356972773455128253931966702234223809784118859228765286563365261721323449276365220864868776458201458075551626583230937061834406023219009929299548483748870647180248370365087503781144163336029202086144370895888332872973880147696469743494658971735440773972195686006614779838290814346869059546260758555280985183172720699256727749369049935860581475618293409088602754449037664475826907824281953215138073905107090591622709471592921928469602268442154619017100454084088444263625604406956816761092338036212889599964910302563958702204484230644582047606098029318009415479830411056543296724116982030772752047428361962182075037065758504614702667440931947135921286163838012702377985534065221026569113364985668760618733589643119734033095272820246407477213297782754912184545682061912661953898759592501641154663028413114176971214760)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [131516994798434204699144934673551679944210773454055842576354028866677661829090238774214000912932280843,35038498457975617999291719958871691767794452037352501908406875880887784820673658562875750845332721343274926964410552209119778,3142496010218084649639559316546913306181345379883523565292081215937663305955940906,5821769135075974494063732182728111974969772641774021307343483427007721326723868686268524561063691644100199927071675743605328079417172363051317408208638101789237,513830518704249067540421175,314022468287957680689703389702132471864164967016899647677921046107977226154946334000862686231707608646153963484944998,30173936534540127672769847099710286837492256328673923133450777388663523325447238064745,2504635087535698116875325618500884289165930,126334613105506422842386766626179992062433803538559134304950739500804702527267462589979254,69726994908582735603767591532035461402330190113116029799584373796001828298932456727390113777638382201,1312283015469719225241012865023169052809852,135891329333267850333815045759133698216076914151747776080196347764992833190788093127867292704253155979,16226957768730665866535124361910926,73347497294914107644569,754357367095950284027249280324477436824575819667675822,4763865307964085941245887322807,41524316852157224775210075703406149672061669167011074410524647480385804990,6686764528053851854386779404447907049485563766154091515448022566116038,270825949085142608029326023,329669314667782341148637583726712724170,154208622461646120771049337252826323660,24502408643805864739756103581506253,319035409433195969984249504415658023630,167500983667997696181555349524105075409,40323866849441164827051397409086179,72154200949808308869241389903394357294933016158768303680834400691569139253604585510762643021486539240964645985015,30114925302646049254640923901194218726403172774595447911114755832424338285859490405120,3723874771756197649870732565249,4040908328268771496990140013368,37731410450371823433769051093698018003153453317550495587470750276911138170825238923375694394874240960470018694046,2532112090638445651435160597345844200361226130607312499012634878525341680958250167413567459388545952827396735841058528246,11988807184074399905741919376640782000683096634266086892674271159272133523500654711097841293161996793704306319490982573772568639831394257628236880895]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 761102314936063695803491536687568641567725164264910649288248246005053529392474918476755509445207971069724426099072213477927862730427802533048286632531189785910260100655223023136206721325099648511191398216254748679492244288119367749342844387942197610382372026776281264157025982760749477025983558624566509056554142171456819116469074834823749276371934968575363411991725243347437032816430755746862872374719246933574855726579591648279029551235944787377897745195780294639661002944282461955661439643151304733506882915648687687506934602965097472590201810732254803070639877743394658956194176110530035863031006692241526550543560165910708072545341047894904136498549436513500066777039693984777961617623562817968105221945104442276148390109194776062093457722960520720851148102523447748408838909924877121362462298049073558381800016325460402830597987814609827470322564043777229696911743238194296272937324250670440130137129041530567693833599368008621155214381524380258895682320432691893502163348495070858915999190806320364551918362194723137877068523673750745021589479588354207809185708744281187816345951358873811486113012419356716817431314362035017015788167799177025183450193022008809545711294387395780669281298044977370252329072163115535356319045119143682782644368077306277995581171821972062249203479209812618062627021722299022834464205684863578464507473929294754551393377737746242082981237212882769442778589197596215451303724299700430186362667421089141015660847143767375943822325544796959252652333524287747419305589696938539565808421778266428863436050294419844358839659215340535848786201957169169871411771530668475234114064403814805327839923551072460716011497002695088065787508394299251276249605941640611483689777742057129181128058985812544861457964900575566583625848936997935580701710407931324416802389987312113310602081200488221604254132900204004580209148310627521297502068411195197255751131308983401986787836311526432650169299492220401733069920191973874924208121913027837687922235903966372761284813513044088313942499460636131678761282015645220275277353501573601231030617679102677090891475233633734790363926813974246143300439932973235931234827625941651549502243702195941211062838222928541998332308664097672531073076435159250042739592044606703097298283347812189829361846026854874317130111880651515078073510628707006107618596012166256045382776137545773573230342772839103817133123051095554176815475443298928883504262333349333578802213627203477595816996007638040201813955890780311761799554492155067085943983490631780181362482804528985771329307054875766881847109650857110554201170714036186320703378307969303889434052716176262687114988393926594118501370670801288090758520720104776597270217500334366791219693273818021053428768574774656815075200273390411714392356703986635216398013014194408201724386969340686377471778872142159860789335602243933957493158430377183415260015428878176492995297872333454505764794001498646223770795887449320)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4842033775795345597371700867283009405856242414529862348417611185340323301420324219485323060170173347581964556159858449568,4679299418448771248602914386835044211321569649506719226461974351091855045326686193868347147966007009886280866,329669314667782341738987463671104937265,40989747285788285796129838641658568010301747642455769279934300053259656142001595031921006597846026667837619633172491897544040,4605885061461010410232055067742464136781489877753219613621038719027816057520568391689934785946659719527636440,282480503645017114393978177490280521179,266529767695598123919132492766916386270,167497332071614554076768501463313849837,204715715884220399946068659301981494767,10750260579672056728760976734316887177308675571,2765983246040800711775504803677992992513524,4035076994353695345402766541584311012828624287432749126622387751584954612623360062624983901148021845323795410530377145846,11630822729522679869722279569920873426507510581624206223604853393290845167408728659406113348139531881827058047536937230331439766129090047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 8059926185617451444654222509641980532683852420293333152522022882752918036183073217121089919551934196303181915490033295448645453400421024832848252501754082274051844598860508727434946075229936069584200448494223866507056680569480622532554522124881359166604054641505864476860878431697637204071979564724778783620809976865663290526134940670491097876399493767237050612337605930321209860551910667877412993622294429598345264656920467056745974952819321601113429663901241745837031590276585961941149343268152579617882689308602659753165519238710941127101379261926550715891226773965847036951296194918629344077501669274628686245256322948938909120387451924266790987567490111510790269854925907279376748137499862092508976000470528412812471826434221805683887612177844365313655393062902737935280637647399730520558020793127533306583245375798556033833174501039874929326901908185940219490380864094646155751058370338470125063505761087260754927346947413547241506272491597642845898519162598410680346788837505563962250945309009957453996344372761935313128813624165036236631621076952025178152112871915588361311376596822737789489807415100758720487489672877355553674940363474716788447265128487712805813007761568236600552478552157249674521542853464647139432086115503633687227948657893622920164037963051142363978219617186108403283246982560848560970800105429655021683065256742431422315729326848220247383259056767927451174681681319475851370232221391674678195439420484077763367932025109254340696437973345267171161389074944783870886411185576762968981175537239221226252821305219294461034108755998362193586385609955382422210485075404391065244046478774677181653626519132933024948545239553900542202716751988137213019291601676039257700959181589285296175249638689778156112480237429656814321213603641771767267622424868061540036539072056862102531860397727853218857054496421163314801455706934682415592950064143922592653174746888975773869110821575678606407302528044552157229900520178861459220248337214140957979264208492537378692302948688433342868916635442323505922653457006001488604552113465184275706364718823017151031162901111163391622157003919011739855525722773732769974106060788548329089287141485894998311853790396163973824822877643441528307956811558079528013486665406613494661565590049037574010960639394934981428128853204496219329899853238795852485766247992909209039643743713324775572957263561914393280435741775860416212152715251681444077424657455114086445280736575038321742363655870248768797876462072272597922549996728613773830081428133960461097364699494946203623989323031647828130214012877941239994179335062085649748430279324523480366312788113284528411548211125389157426094147345670376468635687584015497930621063119200003141011017002849537210834475232407020493900964683168558613115859964321103948207198388230261821064987936296164228)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [282480503645017114393978131307567783425,2024938603241262587183616743929418778175224735499069463983401206917501920690289235748682210819,329669233399487385192874699813278981640,249915472631626238646421722429011303966,2542211320207780362105197610374943574210676109903811051879020183424857570379186808969379328624277995687431897791839542818,751327671079381300143742187551607743700505094623698717,4763885865754938757151812820789,10013461942808068224821601464939227818626753729624110272098168169340728489892509572498138966925112,8378056120747733769725683871353089446512845539401364290016793004600197678910937699583098152394553,38944732301689286518546119238098746,319034273459787331876746389884643581756,309095714281007814509030862311528164240707998477441009853009973850651068935598213561617346402950564012770445035577169,4009412385418722388615871100617353566020403239694676592649126037821449838538727250,40242826342710419728417925237317460,32027168942542960992086,38483182627598191940790573106008130821926200106106291389928670758875932627535795296747722116007481534074769317720,33103121026386701940972257842306905,18824324433768419273541641257099098,8378056121246392679939867315628154580726851850924138100147355413443771374793005794623429264744284,101243374644417911974773002724885033430912794861239999359164254,38483182627598191940790573106008130821927193957580228427448870825528069213284498064937238980033212383067954159459,319035490404367178197224513405765820262,27747594223915741879003328620470121,30830530399282434243916061309017965,164834413870684410684268088925835534193,319035247253147302252349043048648286067,26774781336636177137299595848687476,2466257062254640954353794097014,319035490642062548138483509866661945207,1508731545652992285063230703199064687654503797260033913,5904646328084367425209531063296135163417438693331332610547104939188134,2582558974853501806453730080275956927538090185245155714613169429553544974490392915114951796392869995834402299886958649288,2582558974853501817653001271391017787467759712403714401527211165998109270984241535804690571024512982524250449068823781353,2058402886288852200586948792212012159957274861094349629150840404127094496253352831397012853789355777324172316308296479532780194598122322688809953559893663747677413989366882401463508991]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 146106739129150987699242950177573910549281455725967065937907321606916927871991301216500795365053394645728934157058181995608880864678951437782067175138130070544551778624728712503030215238119013341903747294001707064732753958874769548938307013883866142860740214853228277562710799229667380511223163503540700312436310316453773415585189183042969909600272647993998678292125285932414885157439963549782560650299983163338647839184868042768869714963179346310360963832850246627312217902213819231499910746050293649899101025215756651263114180828772661186472858475528454229005122944625869392406174821357451866726968989653365305255361587450593553313430918588614891921454500462927097645218486741132399344583358096710845123369833516518029332415255613244579043975501319903050719111677453965998413276862503539010633841552435889892460067115356982476813762869452639004465094076962469274279735931276540046685289760813734496913986971208838158570081654790074463758883048999024098564189615086275349325583275000849245249885984081017401187131076468730087882758637591940356609036190757616426199659216543905897063145069860804649198310691296201273201107819378654160162833017713300379431019070775565559689956166871299413380390241562589989616459214482339325449596055807417354197664024734749776210018154712975720711543540162238464167528815090685281467937915837623504440287536161966799057151377572977815399173095493114839336067786461683147882551826429393387526550779251422315946683943454814307564137512084036392402863281879386155292099361908636074826279075687840861205198381439007965767451546004336268279102156791498928896300959490225830964475386709506117219890614748364730119521884798267056813422407381652255040393328586105803517697439272082230237723917129983960698006308629799670936958001012854220893543712448599645563826421933487212900548238253228192768602306693233954141157155674591525883186210508660676529756094189636016482331929076548902712782583939032979281610075677338796463050221171042671126024870526433232359199117395494330352001053777207712066519091795845441943638593132667623808972087104560461142074751808435556455639675303868839786740156513348430937001736404250098310981582420980291211476268386810405779328834433133644485809228232919226585072721520104640172826077515412494196935302790464254187223813247700545189956546922407419463723090886439523500989021626015254136466967883755303668112721480955786860069659956028877144859896626227544430291082058481082261414889692834989064483717824398891330169346428430124678569502426844286015774772283164773765247515583972007627041520464423258871196820565786854684321377695245565579659389959662446005019698463281638909721221220971014969581413800792928049633642334744327318788425738273118206529177178391779039055361808850086407849554127997800769549029238906956530263449230443726439254454376338296237611928387407426900209124864946562030731115229497378559049197573367933192825367242611410274763004136285172846326846496656772879150482106182481635352206127763822498400)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [291121621600939686994600926771278455221,68633035741165435041592805894504788137362843839277000938669472136293612751782489778365021980392006093,101248867491562818833801255341549728594685756393905909332320723,51428197183692208863819306884406932598799567487578505263194594,829430722539922469194208327230760610751239308658583664681648333283,68633035741165435041592802274124508767226396989148415184133016302675497723342319745929881318468985321,4605885061461677926551140115517718932470969213902745287258654621672290716731212817541846222856163829477384703]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1235372548191316124485478985204348236469521510217908875071115642736148279872800376896671393045898721971697456866518256610594385161168669071231202286392222302006035876623609881881855643509691046103136552774579729193060446706598954266087827741401207373174547027834646397723855474066761945872763004322548426856112829050400052866732136227657232106608687370307057339060326682953462460637232785235864596775925571059874644451242179292979424348784991347815265811968688226930978688617230281913718899581259138801700298982205865659542048954600148808063906685590219743527548210904796243565689842914150593853561762547558163264075508889607468875723688732187460414917257096353905712231966988282081354313825296216813480484953788058767867047608909959128558529844171544356750690510689839320246637322172761118956064037022881699025290796136406220623125583841914300034321920798503123993634051794422996850053163072881003485375142840223088663650628022731148684955553075620771111654096426313218180185149929997506302373839308264865264724107774374028933278037649379553550971567387521868239359171670393899740098251373374775400231431743373183068557479276999377079809508445098889172808702535660972436889682010368363864125753710650532153022935612092761929717607456300294078934295203608292894158949571807610489096950535647338640183278424404977974155446620767649654013789879240850624651460636386474175115364145078339594585323566291343701083630123968084740101594138568300790480787799236363542683950113166320959090126732904215300604301408839170472995490002139313525701451114668865744466435485513122275960456395580564530223031964454641632377179675706620554589746174741758750965692053785344592384983235517935643227021785476390548999277468873242509005666989232169070421816158467181121715312345107439688037800144493553270658962163224274800370927335771378757468073087364321748194216901787836255211395737445259705747372471810288392020121501451338199756797742298568196606957076326363708175458013351338739693653103716269025055448017123695688127916748217947653677958995895425604450699749773837751888432170835599450529602846968822137173929612426826429015433214989168648550917233555704271448587797544586677274818512902659980456110953410121329695468309082166357705626247428845897965140079591317466853959988405962510128182483081493615754272874431070051883157340647061134840720941387158293900810650410034175095561967067070574608816013882951263866530743330918250432124930623590550945854570776630359624722275924313605379074161740924175003947951483904760188315830910854354011116002490583324895612223867946912236902170025129218538478209802018224187640760232103212432909613048277243605380611676634717148412023231383781744222721318389885264058844213123218736901549561896573273781325356139069941650358412620184353007084747924858207796827624358166307168009328264316)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [68633035741165435041592805894504599414443356864856234821193939926410312473878222784722488886483329543,32845106261350173713179754605202288641261154387511475458197598152344075290251986936332,54886070819593071477655263121313591146805044369714914389331085694785495568,204715715527669489377617095596690416145,8378056122241039152759440599898469283992399124267046656625365686159953610048596692806784553526001,329669314608361218967845494937888498475,484801835092601605047034711,40891873363220027454017541120992210,68633035741175382234918178849186285323962110169374626289127384935526457681234000113727586776740111320,5909973347288564245190927719134712330424053143913667765213,568963797548903434916631932070279351242312397042995323822061880399261255718901929785767180181950622180322,24735365186453907402493567917016024069622439636957650922345145927703418449101511402271247626816968470268461350913461144540082914462833642105854763880961681425260606122574849023]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 75178795375782338635740405754237305338375625013451965497444798418072330640971950568975497343898532040580228520481435781824608918138816952354615213190451842703827302262734716570112767250290077260136840246337575097488215260729285711332710224668852438225160875495043986817519828673016479364291219766330240958664924770878287542039582124571014743430120269899842018806912830866722541305455914851155569140675355066630651055495439087023075047411463930509749554250834291543033622676004524998533635726803298039261161221459632028982082922827232260935444508826105983298231209071505213411023559740057331353955001302505646681055142179747869334907562023634716710833517057525099051362076566644185969205010008082713744594275146674598916337974675416516473309416152686768050298802807837055795661036201676643929649915403524732213920622050654087892249529625634569457420074104719097665986813151874985352697358581617372161040909126951496337067987151603506334802871727134128213675476886706675740666937148568323112294881990410592925940255753770779118286874872720900158232848073602912692166216186511498085829692510356044026177402390113909428419424937298160368778033067045143834300530839396045881433544233359106638633586885099948366306158549187848086855710940483317117971818071974162426816802489517577488569529464576475295921873847663150524715466049934932260961609982020646720566980401823476234636557422665027751928178263777430657043501861687179605465404144946726401082700145231823539812395118685494359160331487673297934931042683292098150042301613029490634718711401868416832857908243100310379303762143748110874526220799889864789384280244413935049771958214755350893349202915572831549284884750558346627281391616861797590913355427467452350282245150487100896864048151393312733428027660051488877663734699078652155957518533684614721588752771801736250077110768997937925640319674566779064130912666886060829498498300530263712537747966083615339208767328937609714589906805204590665460047485728552391568945365806663739852277805897131706275186100489756594099794349828647267514428636797904579302256552271595174873290242294880637950328552458118637371562828404712055250650431201052420171950116792315190086614281657652709680089827816997396526109293704839300678330878273213045398584717646420426592594953418134825166927195923942145499617010548971745137000232386688538813019973560113122000572233387582542138946125224050880312848890253357896364269563592594907158040382239276195982669545439437438357423385553345081519704898120799366991346262774608037106792271567659069402248569045224817032056702317525090683108575892815029107111482856801407972030299075722141753236889282356584758442086741171302142770531978453078458614673625319577168005295167169806848986614516264596119634305298123534398510182286462984463732759079948344852267782125502970682618672308183248167005610853150436668835247224658788672181409862862408918954983047040590448548)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8378056120747733769725684313294018483208098803020258211946097912218063062196460043254775354074253,329669314529129430119150407204417840270,68633169301484165696588243617175694554396982887465545726867429100845914296485751046172148934070969493,24989711368123716838933761386390684,10013461942808068224821601464939227818626753723635607313102126354776719795345055937111520274949281,3723874771755855343313703183522,38944692687610242995666165464835235,38944752108731538506195392974038180,38944692687609210050055631767872677,10013461942808068224821601464939227818626753723633780257622269242554932539104420862997463197688998,10013461942808068224821601464939227818626753723633779722344490792422040155269504248665868807316647,20609424062054540505995096306525352,1022711928984501857845036722943120798902593963202927298023758592058766723721583359782221980841,29202602088429913556206739058279777980158842131441801903660865781746253305765959050411,126832664879812401890353747271875004671966207236553810315948431537015371170626801923466412,12359480894965852105428767893878324622444580557197921887405,829430722539901510895041333311429446092980827607409831383094207662,30173936534542777943367015279002608766567535496364279841103813706570815334003453994159,13617940065924482690648441164521906758698115437826732597557252734821318699012564710765302216598704,6794696479046873177252178602487230022393698939759901338690308479100081,13634565030145194585845972088277159835375220777737631835316,329668097535019888836485723184371868853,10013461942808068224821601464939227818626753723633780257622269242554932531850718371368093589316790,30993730512961275047298244552402104,460610477334201814514508988,329669314529125803341727607507075474622,30993968197449407847873415552148672,24989711416489013981043330778801346,319035490404372013900430986895120409799,19554471383336483625744289860429000,35568799742263810335946,20447154955459376319734110539490508,291379607488893421475079373,1022711928802213594937217269452281426576275086969997082098132337169974052300649406002941240755,32454242386275208690027061110646198,54886070819593071673853606295501173868876898883918020809952539851089454520,24649471872274867046475732676353370660879052672288264581456003944804764406786161321401,33103031866897103244466148121748922,1643327066067708482916371968787727666116579592425973191,135891329333265363535411426543553580412014976077523092752031120681353129542915322944268598560990275042,135891329333265363535411426543553580412012163739780223977508640999470150740046527690582360334331389411,362782625226152207479342148611203968723053545280842131445069055013409364059628,33103121025177776121423600707839471,303084186705946492017031811689645090288,59181496882960028673521,36835302284205626273263096877393394,59179911510327344342515,319034273459795795980652983019463779829,44284988430926783139568133375212659934233560959677155857267404324722124287]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 237842688811579491238987992905811625054352097544869829589745336276060764260110079461983513539860804285665842293543724819775020393230659890228611677492812984864437620353034523493224782927969832786157144489043620964975828904969467761554097024624510291190954834698048282698513780667062128129589129639549731427824986237097405166477573751485692437667769388526190930371879184103403071792530675498992106143559690458222005157712198776310508390309801838542482331439335368279536238270086289341847640626611963493049209455052206534763364291394604515201379622671557909672407539121027453039173947164854479835579783887017192802463283279781390562506691366901058232572285670924525899238980419063458893794841121920135131968742211086861037712822415562199125785753615365584053587086767445505942341502406056859870313938220661625217195453338806860269047706690490024880750914973221447626309033131179074825980004615717685109725782656091505154185780990656081953581212494773548114988143534242173718289160879082317438571980231663530392820325609488202665197850944142700463823782545127436462740384749845175243815959394871330781575201924746264752371544940826937937537236404345936447017463413307500169688821471386674844829738795811262268581795464192628471421230157076765833902515425407828283544850917665752162218812372685052820228563989973527999572623921203060846099524643001533453462250774464173387607871312885581315915930922426254037725142426558708280165762871103114044284216044799848304372717726002172262070897168567168822994966437758014173922459901830346559730121063314031594649194948664640514506873834896037546619070635193346100113465889321988139122654616078558765595508321516192701876364106043005526709673203957003900804587851576845959803914243633765799759887726658648906161680760368439430002601319245685165969019463924274048129870377864517346757151917282494670623675997886663508194774224863964377102812780628494696029679909888493396466382869350493952859036745010986288689792634061510670976949530491237720414780858117655044632259871354748385575733395949858121880540372842608517955926802384305079370501540610296208769105565666812454599210980289416726689473975365838841378414547497230497614064129126069193171706218656332537184883762913534655908541309811923383884908875593660688703492163225301231356323308753943356799331668090488910639753155935718104384665187949572919324184294122221156612126926093564297105536687980068962021090212697518958324993879470009130023216122935547824441364539630901382544880723063910181418068006400566665381186772131427523445290458876239262544705159564224216873330429430812037684514013976147303324128107239697742314045386836643846322279091655907738690865585836282598834656776228786433976460439655233684339411199061443929380942082659814931487986228280418784262310847518361026183143814034122036313199994459168244127432651660744775191762479482597063366024347111649699767132908381814307927954748341336460971178156260488530897995592093164774287689004800963899620376917979851464726043712909397443915133597945824240949732703638599751428996480613338411698292)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1633827695785004205151519176634283721860857763425033265232120447552278496213031147036490180229,44284988430922765696353821291043662773911995502664307061222902643333736073,329668746621658106478532082114384897675,4991675296496933422904813266573,38944613459447729001544549563115150,3763488853013401885057635493519,17886591608646533166635421320141224239601034899,291384330431837043423717012,38944613459447138291297458869675685,40891873363221060489695663143823024,111558165020051372605282138048196411218566223640026678356641276983240437988419271933391424074452510385,204715715923878002532706965746575779587,8478221260739914103100179613629862236256059857173421446908863052499295351384163840165686836045661,364892720602487060701889076130604984159,303082807343626236719224161600209692513,75759195452936012136633664302240094136049662285724308606768800365465729286345013760242551703669295672546757289826,562244016709994659098740996133208325235216906176185704638950507945827592436760810212185999232162303420259,8578345653048706763212446256106559991628061631658889545500130627865961901030131365948013183870820,370019630803456496115644676328356542236807165440016647781193079294620785452904,72151834027873618438732141762164480288633621432157520487825057154038051489255073516654729422130944477043066251207,1075146109281087196450414385820608090152145338624988820681728699766527870242772033540790881469190411233224,562244016709994659099348169099399656800382651092051024173393234195416326801108352959236548649190707800009,392635273286594014938377663498430381359552132648914058868730598606484627204042,68633035790065240313418664492802864668734830655700096041384116682528609340971597833249260682375964624,13651318942406903322657129113351282271412776108367596692205355325582517607935789571799085924591569,6863499027326019538,38944692687610538269672136531519443,5031294213900444263132569708500,4040897444689587798396746573781,4040908328268771496990140409814,329668746621649643997866837304199882712,502413310414453101561575176123406894736829641163797213536349374914572452051975427860229187516706248335214147172149209,2532112090638078664774196451973544806077618654390992577122652117508325899632024455601453629726515773149098759098739042266,1664287923442523240705803540253514760372867783187769307,20365926223810825382148370875295710,8367578917661687786110712484430813625811982637942494364845859169203586713806859344426282797843739271208904671,591067824356340682250093717539857059240611604512191586605054009332544276268451501894157440517053604966360979366586344,319035490404372015081148708402098087913,13651314863361171913961151668604886872526951489733754675435893464656627058001356008170125837576173,111831571360652233581570907010333637856188982915194602397206242910685454134144797104509548200105977842,111831571360657704258588213189064165553229667872242471454570095510462989148207798666077562930364262389,111831571393251771849649219929285762714524158911586267121677467563793557729808578940781987829425219577,5457523894798957910294693851205207926646908056060190122640421129898926001974233301902967212886523191138720930678098208767]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 54539156221491792076477261551715447954153824793695055127179805907204680908573999548345704229158380233840102339434962971830253444589298971472393921577217694335605592991561386146494842253072744521749334842865535679604390340739205120383190914904692013715520165687403293797631118073933429877545654979051630874431157651939139588348375179512213083207180809494948746853446548959038853994455852910711491060201520784129454783035275769481874750908535177628029280094871367870155850137202302100366646464709615093979159612010305963111929570891436573314464075073412368657224553685316537905050773936135386499191484701973742981642241197661397944746871044566715474840962453615757579727021420210882636055931684269687530936412470726864760004175454162775033198051600884581541636443507889697751861040498639407971041609099327898479825977302425951420068328093209241047022943649701273871100237287155017065732516451415776242653558733470514886100108697756858296070904979342357800240596330870540262479281156781628771503742716413673754255464009355348281133604502863287952599914150181109699120685626384914701016656731264919968474401547750813618672639971802488141137578421878040059465401912379509223319275150432367979206659479100092461028415381815075296205985209797429031809657372803663782911316074963341052837737297564419178518172979144106225882515113768702023098397454563715417850625314686270665481386523937785367048535149624578322654230207447509845671448040709986052952463557538206951946186867373914186066263172650520221072412257084763195998505898021542675812362975258633582440214999469296587667247735134962699783491086830133175781771924555007551110419573120185293659209654975591151857515849100723302013040040136842667773599354223610355630868967136052814188882477500337334701350282505210172521198099253994049762076367453417699742713570326096111688718746241776545562493586436706653139406996434056641738431787333828979958363923017313650123549059704217830076293667124160808354047033135788798859066457251767161072308608462389928367741136115622757826481361886307910483066915109566144717502219466789852198004725313151994501806586780535290409078552282605126080594218014689108998273100877083339164332537827389864172585182890237321781590114715680705815934302890729216614042805898207495678660244803208255694863547557225639441838337967474847813525749932102167808144589708294836543095028222630170890282404081878253302840163470183321978794298935030035195522891665500398860272504774502483918899434787795110613230906887869973568959369792177734590438600574498774434862729160001726506508476805947439679946540902121686124513368629758341489577056139056217586400619369969057550317296706917676228333016352564943829934664404067920322097109968373374369051138073348661049830742684043428693537034673216661620970320571941313804707441042583675533094995958441385080200013473412333866988256774470747654158156374736444639949134382269178569007574562806630292223031718772345729641519704061670840025945174795293443930901643722741431931454773232128549708509990574217866846583860420192372621184829)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [319035247253147301809410924534427559957,4991675297235109483404413675561,8444846463303649883062757399470962984465392599011598747378440527377073168168841331571578053437482,9101164750077562348939823687024351552929337494276932796586986388660161883970102431076443020870993047151814699,32454083905771664201411451020650542,11770703290276166927514537257706551444929218107587197315121,35569520192866844158006,4605885061461377553374213980400636436156592614101071799641066070461777997166231887277097675155518783588771895,4605885061461377553374213980400636436156592614101072093880209916712438801968861100136460929953430242840389688,4605885061461377553374213980400636436156592614100670065130001322892892506643146596626467124407073085379946553,562241828791667990549408794979216621707794837560966843727154569857924451745401906773367331856821545707578,4605885061461377594120901932332551552893137742238490196605001660952426038190359642714226334878524227996198972,37731410423491605017414846575818722062965465362768520008634010439499465385992564697292766923573914929640295737405,4605885061461377594120901932325140859182138228650668005928965917083123561129040623244122146768587581879855167,20743062246510147070158259826773778708407308378950789227982700451464416388929711476831111366567568052945942904980039335520320,19262934328292326944910621791351948657004175119758209449652085360387825414573045697583502672403225793438686567775923391548664028577507394,562241828791708736242410682410336628309250439330528534605035009415692264427275595359733833318335181334595,4605885061461677971371900262981860525357459212323965150317920627787622311706920911452819601005039121657342020,562241828791672064620875722618680853704881892945669600554846023690972170836044943596616394174793934547013,562241828791708736242410682410336628309250439330822773748881260076497067056488454722988631229794432952390,169927165923406198796373229055397933628014910806006793624923914607043693209786125477019710216363059337277576383311663225079179335,40242836246227191659959081292310607,68633035741165435041674329858591202876979667930021684125081324162099380206072443506352911290533521506,319034273459798213832436400037683013763,4605885061461377553378193112689779987244481611710515078460833679051100231862914069049552701939378809087305861,148867974354808150485513298630636370190032462786824767595672438896527211546845233880603935067865162177398262074720254696019188098202561783961,2532112091089420920570271731847123305153586963353558751895535525117521438449571126992656929834097455361468240028437162184,8378056120747733769725683871528332395277715127606548996042429693999814544773609245293918839482570,3723874771756197647671709313228,4605885061461677967297828310312888352820567835504606201928458065248199840916459642363164237455871207039674574,4605885061461677926555119490677527480883032538325058250265428180971170205641411866534017554524103587307563215,562241828791708740220996573685915004862036783646088745524411086052162925396891871479914619956618680445136,562243469697056530585362085028020950926622030019751425752433868534990063898040989400556363930720324921553,68633035790065241406258856454995928771686798569839098754817078381509208320191797917724876135450388690,59826682553479822601564170291948479652991357091574027616966045732194726503788657839173068765693436135552055355604,11017902190490795492643027323592070645302667477,8807596927230666313321794830856570206240449710958153668747110746917575967972885107581263970319899087387863254,74560943348982016667474269625610564451694073762946844849105317744067576019235015581662837792661766069472922282199,2532112092442163050981679919453337617835418683090440064913821727792117469835926217657079655939380517859534718283087456472,8807596927230666313321794648642421474526374614018720683210801496509802858897265396188366867180834261292919002,591067824356340682250260620047034261625742122190980081324641535187105505990955003674905735014031372968735708985534683,6807799603513459917290882796836554004482273719265897412372402934589664,55769494351982263838645255045872633126790640832355830289013342951735765218,22123733193708083948709896741889625447117367524,72151834027873618438732141762164480288633621499560679771754343311780174687131357242920158472416636622321624393957,329668097554840232224130352129383639271,74559108556808458836798393599534606774851850830342349891959986413329504829520865049354202587731290050019889522922,9913337554478711536674095306352424755808079411105754711330835804731806425270750088560423154592043,831060154455578729872437929010321707204999586848591145318830582070,96425650034615178558724779578675883878055367795878155068614968,2236912686903356697161874297369227781740160229389288041099708011672045459454888712794623650128,9913337550499275564709334822462530063254751961124952879970720809235995767045979333967714336221521,1022711929105837140550457054408433816631885690186694667909772903340178187588733500665833924971,40990049832859297167978528792155859896479716500570897925442044453400564462537793657139889351957093408747617557685843181808028,50468953157647110849895362543643877579308189141728973414648524347857906137,30173936534542778091666471619070991294804240889399739754807865316368480099938883807711,303082807343626236719224181391418993120,9913337550499579269769863682808170671972218575609612328028570650967742537885235045629942185437667,81210128004032621342360432670308965988149457953871059900774136582581092873960502601883608408823802352,72152678057765577962385162512751155937779530418246048578684693755857946517241206780899224204325564751062965004797,371670788776814222616091358224791450629312129117228439007132362441195440556253120510245675074288067300501462291908010337173088767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 358042710545273512949485262875863326610564413156479578166853392475072265967623261026377994461039738570692130099968591821692933572568769745609354027670183165338880410514847239211740317877346612144753688727050355155832881975430995015398407252580371795648194487317275413583760543059190581169730915676964704762814491055704816169766291965368218995792762481192631517588994288747037807972132901929945458103930756575841497567525574058441121206917110701405719265063349808030929548292791349901784090572222299397135148944589389722869252059166390728398601733183667950886369772584857215143854495481012210034557564038994611405505572543193710691517357024697008823714371554843027485091121503236865188610468185116895967503695980993683012205127069418588583448419543153823186444145845278811146898211869642162032823644379541331710395149285055758680854043621451483827863007964483084309318400462587126983170034526466181984054928994778982818031115298124863841966159673232067415211641554034506425442376037667772575199506340617286112070706550543206927413071813191164948681348161785432911221803443602116088722680081012429175532409405200545699136819293920681429882248935168733872733674712300916188882489484103897488091462939365819541537585217875821766649562655226515904558871273637925985108071929436988487452948500733756176565227642054313766510855018728904527284937745503770420783439044135488159425308661007974237847335592620400322556512702247076514936429269597729595408902878793319457772569074325988916750522051432675232109871123099969491289474692142972994450438871609680627170634705542905701128423514809958626209080875773102744893218127166533538730381898425594681121358411256528872549053966645167068344688599628777609126712882564754575125738023227150332419629890208190937096045191082073298755189620268267789045960533040425970154601873416406113494990099458473847045314207085618155801088188698633414703947424108025839831740004135520528116449668567316705163335502028046796385373553405910998416606683105130589403318690906676464805912686448286692625174288843210893383760093959645280527429639316889712150310412387009601781206721259073420171033519424176176469165161751914757261756104052570551393811608136908489067037476092200911230009440188848862331638116124705167317042358774346169988514808679409475611969405947761615257927501386560385862464547428920430227294552650788620941248114683250501834917758712283364926328321353605549434468738420691537940962450315912112291902305610635935983773577475780555884525728568401579476864144226111903730762668009204025383459030757943567134958330531739659948432344274648305257128928644132858541315426800572260286605932888132907134369772818473500642143029473234973147963986572094881209220680170279105432541869617304656781151367075174181249188248330690622923831560421797913073805242475505418526199959003799354340688774288178790294985645715246311702132734673025865371287390537014480286423909435191013551902091821759029336984084547935334243611525059323690195863851773291350502500704136267931038281176417608020025985659736235835705547852359546600298497479515602983154540974685393176667709743390732707494402666540738693012978996515358014545704137223384796474774062714453493033)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4605885062828776460622802818145848802384698652604886346533088049985862336173901719573436756784488701499648546,32454242386275208690022663064136271,1089031860064990637840140337895418038528739,30506001937267399695855024682576717,4605885061461010381707085711289453206417296807766348243366881982133884514610932663385066874593322599129918286,30505982130226771129770626296097615,1021432973347373997327967832572120803932126786858214629179715169178524741191469319687860541550520288422769,40990312092612540369632168729150136608083719976767264446517269314950749065606772524816277382526549926666219242309093622393721,37731410423488597046944446146093976588214274043177561785447336058211966518167339719740227767799885004706349689737,341208007159021499085042187156996639271401241635346804418968002046120312824450820378968920886055654904639010444520191605640113034,39667151116019070273369360797972592868627267159342780652311255314165783603099882055707327257193158109087667886553079885179787,40988052623969214324616215151633046939101823057652259102370068047112796403243370958476540608282704506258070385984373568678796,55662153556351985288750160372471737362746112181333909978050156613601864590,2532112090638445658155761855570020019010226161346236197888245796916338776802350767499979096378022327349496143858985184146,37731410423488597046944446146883200666970495449221924809661497197640781943692760540719657860259429588049116375960,329669314529129430118718044039682730905,8378056120747733769735635637674616538348394339352303283856310797513931600459731549950283775847322,160190229641663062770522470176761588636,612000140148186448602474275784226278845543537308982035640139681405417416960450298942435309219741691846816450683710366,8378088720287216105043568449617986347264867855737141489590889669957262688521722400714021102791583,9247948663688478044022664099394542740885608098331235227693695404033447126493670472132256516237809507562007457,68633035741170409002613378293030012324658204437425009672986128828881807093781619058519798715791813538,8378056120747733769730207883491640379153990910775520335776323113534379703800423511711455805287332,1022711928802213594937769517027785320030262993218571199838408841292119000971796939541401676709,65838951565377554054579632148870938886185644359632563203914110533631223692293712994597699373405887641164544322470,68633302821044270152510939401016952371033501207811669333706417340088892793669781143323386087588604839,8378056120747733769725683871407012635276027671052887047953405448540559023885093999690177621109672,8378056120748340942694589963662450021050776885862556866568190711291097393907812118162665602395049,8378056120747733769735635637715084432328868724007929568995022262127552270081180845423072194440106,8036981393625501243717218924010926417995549872549799618832787661770785903548373592055001827744780933123910571,562241828791672069594836661658069035731387163000719591229941693628686040853091755855814485041276793236396,2532112090638445687275178201510471033741126508387630613338242196542637416138767952408964140985920100033360974027690191789,68633035741175382842091147754836653755499952479658538779968681022322244199491507397305105342923910062,68633035741175382842091147754836653755499952773897682626219341827124873412350870652103016802175527855,68633302821044269909514281754210640196657968329429157351480319521450039939480676744328227422554139568,1128899983360409914995890599290855708136738959065701553264401152961136348112365515785894676994499694144433,68633035741175382234977476159451566147139672400626727695951884968720687389501081274491664500170795954,75759195452936012136633668778149281118725388161721926563967168921583650137743337084390301009970404587487725988787,65838951576580106188531457426104659948520822445875758644608847145319699118333239974484304007644734695780691061685,2700651025596312709157696959761370859449270,25453186920367815385293733795217370910416617285202686969355736294454007838489182475544203162010696323506170729458922407701434,1377623212093745731061033737145706190220219,22898170628601982635059070707205568355433635569177436538232498849106098728665163386116542475028449768136548504406115440019786051920964546,40988052623969214324616215151633046939101823057652259102370066401608239082037328803507358050932199523522204752404510220069827,91605277188717517923827951332857501565724270106880457574722502,3141207361458162550290451130028362595904090899011226136165683137096657,309095714189263385184989502401637680831996224185466864360027015310923679699434426184599922105900333820598441207770069,8378056120747733769725683871353089449325183282270138812496474887579000547706191385821324811283414,8378056120747733769725683871353089449325183282270138812496474887579000547706191385821324811283415,1512192233668198682106222603119115737389169080139185853184653256001019739803989050921219174270736294352720591648794707815933819163179179267173342,1113262507776663966478831780739512355581356923543184903344630549241473741043870873943276048466198745164776,16855295421221669341529480234463275839420298430078909486196057850234814777940008083185804781923314,11403619071244651370923332872252047756587315701991115509992907218936444375780084196541497733914964690363795392790196864538616503311281149,60127296004072959210145876308164198483044605426591837016650323209003213650455827657339782689976090875820375550975]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3737097509931694821559708431787953047368969121970152689381415778584099903223320209097567873462860130655766706594211552277327293305777287348417314630468887235979917589822364243746619303943762230549440068847342740001287252747615730472706898039149156770583223558838892880268876719207293492876334269143913796397310428402193340419561422376424221576515272375263501856579323915727768923783597151201721142273790219660679046504972716966346637302637641347745142144080194502283235402640061350836722904009423620211195220030972734837186179012480525891455618734988812885278206744270914507219295192845102075125494779982079223113459868992679222428828285646379878845503657690054141210788812308279738083528334915120974041433317834922465905907368273682581004556292495377833247187238436602168969538364792027735240955697555580457180929893174561700481467007564499793100011591436096942524154243530153265502828651654019140762449452290038750551570289851324248219016346576987163303474879830459989861183258508754894847856857365308321409693654068815838669956066032437678034244063762201741763075755962729549241724493938836644399442057410290530333218809638906641937910330523475578661616029385380602276200806717113289347119561110256766722487061043050535501119044448353949514519511770347808219751934544859483279114132934396257078993071842934387282884089244243967307816821859951461301089134463593425511911334060832031290326502547692729061753218920391494312028705058490027249966834621529623281003561629875824362530269482061385572852731519878847770212358325520645514226034407764822223075988365815463782880597416176443003748980837470245881653453265608945865195165318619061818848313377934460405003049688421662692097356279732126977127736591728483149827814087340500902088589539868434478092063870424135759071854699513454638543759469379474447142135957555815603766220435486819530861785642364769840558262347405874055198023140830841427665016444087582040650672378349557308170633014600197257217608673248938944388432099080966488646063803367715860769033321202247663981924101781031253815510696091942324547014653615106288772105746753865566944198075856350180504221286746457939930456133439429818174995126623257026353511943392294924103433341368622194660466860564984194956625655026401924418360348078133044485186990829516181112418220191914718993991786867618481494014394326406268455057016174435448527543114041078563737948109664030529244007261041700202122558006174091156897563648915883766276730278880949075199728505889759621166635294268651130985096107498023543861289857966994104159284066650518071786703211527159389637649511256789274496549420576885722452422138529799891537705865003800570116149747255622249775008650403254406055577909612966252366075019394642544661469423775219702565635410136426157676621878258924801881485568462750809956720666145490145295923572203824878470672124136517078499684393293820896510988844018058996116546413901299511054144766041911683312302453983052272938200275284910968529430352525829376952946706289147341830997803625528916455239525782684683639238600124913293786766165709180067222216138822204989398888483118977221151269543982026301481446727069985740594797460735792)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5003424392574366982985377826127080925183328009967316784957283094506511337490944554330773790305274689914308714754356653065,41650379550029400671276389126094465941308565535523988253995706272301250233780030191764437405527944772467961314174554521840873,1022711928802213602175658517892436726168241205011936899925696624843092062916956743136618589599,2079954052906029385148098387512313467350432,169927165923398810469162782076476990178254148129190754402799446230398120977014207760145082021256495502124424298579846546973633963,562241828791708736242410682407621867565055609708903872380365241612468849006835785751761589919055534468533,3107078481490211839025113988673995472462965977197593624188932653131592753721824032659204487550133828552999325834124832183,2795186844311765458381234217188179730887862372872285387983377333841106394528598368671441937427929975844996560322161650707933098519994,8378056120747733769725683871353089449124316026737765028053729626036355221181990191983846532165051,20743142959058267254161683828225893942028410270118572652109803594787255289320805882708066757506368384337913687863388335615425,562243743103348228655487965536618469209266846200670030735926484017931292486026218245652008309818774367729,2532112091390016018699639410618026077672409285073162129585308273005903989829314800671740367779623324450575600369300254197,562243743103368609957091108593629057812564527857528727254329577621873872555362320976091045202716929404412,98211109237054907368635168188500156131058325771059792453071439041403177588585355611599483241738645229649535744985252848138651614660972438165583642603007]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 764686098101283962873086125891699763062421091357772309962200962984026622799354918816996133726465960602800677506803852001869042665770242997475879341440973889390753391165153144283304634374691867098836358144162138248191861800562849877016709141941417134098045825640650457682121283004420853306083278669528226568020778670392426958342506477995973045037953696470009193732598902259966759195675214635927761751347400174553749400410579982467934964049814120622773968826640409201451983193503765922637211693742089270907331152523967416182812413997549700145283057660444035163802446220304098827586189436894590993288201514083731568193334848082018597881690820785323348444703790709399238899328375848446913863879638742728143867487975380647831458023598350497869443455391853897161756289562988477220033464076866371917523027102780196542818448903700707553396909842676302104056941219560163235909659033412879935076827181329572926878995397251754954480355287523055900754295035909219585387046249892068332937467267918931595786315886943080994419450615674946768585171700054153644615469981832993999981245597196493605695984011889940991441644534479023570074737568730233385102024045075305637509826202065328610270182195580185348010908069839881057464511271697189959013722951710396889545714163464676344180845606376778653599538906082702946683355549656486436502810438019497727960353317528568418719601689285282457907414891594411376480225345752563547461103385974247053412103190626639934052327376151457764096890055092682926826867881120132556680042395077940911204000982561050395576400005259308928177148163166640490341080878150195602176760676468434839587658926083252250676382753825106552965825809911472379638744243622737551947067462775145183142136386597600310092934448338473594003516217942749236657765932257454810028236096630418285871669021668676374943069796807836392331391113862182162292554453282526808744743523137958635544749107296198910551517739712948747775466315045578662001878025039350025993894087779184545903155770453954731856635958204249239670636636656822076712893972026188151012677404923005025128530132001867047974058325928983016074402574481671115845539894120136915742930010135243998483111680052290196304494119753042370018200076969529394872269857296132603861848238197071683619137451129971841568862313061124130895035734653335877006538116883073272760757558549818028807137219431586309561768686058126043097776241750339525049456206802320473909057049581948224497201745595793970116275773791973767956823877821184741275515180778558820724356290764867690510516706089211291558447007203865079633463651702759849500554972000776293709050908593541715442446948057367101201855504356419079728059165645478278471770641140021390056985790166968016305943895100432812835261531522304853190809486408056765198986601871131541710394402772683458001588685420070294584649912760300499871082239888056324808683412906836036961749998691698457516120877354175232492401)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [124842764746363964225734529962436697580111704952392221935807170064693802835108677405486911]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 320 s15 11776 (Replay.Compact.unpack 320 11776 399811519545730262863093548376815780323032147781050379082792609823345783113969671618265005556266598792772327005743613620204246826056656694816668425083674865927470924184919940762897240157331902876678517835489407049421955238118380131391234177428655309426498636308536036422120859111944995219225161366556302032580778129623529861019659351238773361953615611597405632630794634795829917981222126675036269149893745582811339009938370411840023969810104518386066133134727869322124974812757779378838327620438440670102421941447882081452688139792926053976740457686532921344966046880860837155521313373331029802182475861354228479895877595368353060554145231731890630166722872943308229633927930421270969250236326810935564856353361391202164605211029184601196613019902627240862611492924855891793654745670514713055363877981345005367685470174494914917544295277295168175202430755095982738708189647874312670313309279006115550640806819419568070661131003665946736754683088852443663359462008521244534143862733593705609967051991287167500162163611022595420013013142336933591216417462569087952819638404425427221756428705250496790665274669871550011123081607558270056678967679126355885468763297804327689899418153190730691874054738834615906127384309388104343084225254633939368590325433539450626035017865781306564074851900602962707128829022802348100351517346033436063664561617156510255982848383674361262312639189424693115405223197997251640255422649217643686701097003756432080275637756452196061192790535621272524010632498442775346860931394297178610079382569103097166264810119621674492697350834594607707122342054218465045555561187927169946572514220478806681738703443869971206599459511384010984688319381303368822346016769123981402789711355580228177353262655566012767349246878067894378489534992132743096)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036698475312647424036474229944830739768798217082738861379143737918160904 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12095
  rw [show get s16 12095 = 3622036698475312647424036474229944830739768798217082738861379143737918160904 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036698475312647424036474229944830739768798217082738861379143737918160904)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = false)
    (b90 : f 90 = false)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036698475312647424036474229944830739768798217082738861379143737918160904 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036698475312647424036474229944830739768798217082738861379143737918160904 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=79 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=172 ∨ z.val=180 ∨ z.val=193 ∨ z.val=205 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b65,b76,b77,b86,b90,b96,b102,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b42 : total t p u 42 = true := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = false := by
    have eq : total t p u 86 = true ↔ (∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 21 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 21 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b90 : total t p u 90 = false := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b65 b76 b77 b86 b90 b96 b102 b113 b120 b125
