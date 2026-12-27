import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 40134926082057) (leaf 48933166587913))) (.fork (.fork (leaf 57729259741193) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 46732801155093) (leaf 47832447000599))) (.fork (.fork (leaf 31339772583959) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4260121) (leaf 53330676293657)))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 29140078370853)) (.fork (leaf 30239724216359) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 57728185999399)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95111044505637)))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95115071037477))) (.fork (.fork (leaf 95115071168557) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 35737416605737) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 66528439902263) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (.fork (leaf 4292929) (leaf 54430456635395)) (.fork (leaf 46734412161093) (leaf 802244386511778662864833232900))) (.fork (.fork (leaf 44535388905541) (leaf 4342085)) (.fork (leaf 47834058006599) (leaf 44535523123271))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 53332555735117) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953849358) (leaf 53332689952847)))) (.fork (.fork (.fork (leaf 4309327) (leaf 44535523156041)) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (.fork (leaf 53331750395977) (leaf 831958574674831012416107118608)) (.fork (leaf 4292945) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 69825498701911) (leaf 69825498701903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4276579))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 891386950115555052973120356392)))) (.fork (.fork (.fork (leaf 4276585) (leaf 68726792233005)) (.fork (leaf 4334095) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 69827109511283))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 70927023808631) (leaf 66528306077785)))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4276601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 137997233135739) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (leaf 4268551)))) (.fork (.fork (.fork (leaf 70927023825015) (leaf 69827243728991)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 108311090339971) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 970605443289509498214958530568) (.fork (leaf 128106594902153) (leaf 4424073))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 114908697043081) (leaf 114909770817673)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))) (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (leaf 4473237))) (.fork (.fork (leaf 4538773) (leaf 1005262323854377006304043515926)) (.fork (leaf 4473239) (leaf 120409073868827))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121506572230805) (leaf 105014166282395))) (.fork (.fork (leaf 122606352326811) (leaf 105014032031887)) (.fork (leaf 106113677910161) (leaf 123705863954577))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 123708011454609) (leaf 1030033818471898054197563752480)) (.fork (leaf 141302345244833) (leaf 4424097)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 4456871)) (.fork (leaf 101716168319113) (leaf 128105521160329)))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4473257))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 4506029) (leaf 4571565)) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 131403384938639)) (.fork (leaf 131404458745999) (leaf 131403384741935))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4571573))) (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 135802505322663) (leaf 106115691389111)))) (.fork (.fork (.fork (leaf 136905775063223) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (leaf 136902151184565))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 141303955857593))) (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 139100905906333))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895)))) (.fork (.fork (.fork (leaf 4555199) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (leaf 121510330736837))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4538821))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 128106595147913) (leaf 128107668906181))) (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107132035209) (leaf 128107668906121))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047))) (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 132507191877839) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 114912858316945)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4473299) (leaf 121510599237781)) (.fork (leaf 134704738771141) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 136905641107669))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)) (.fork (leaf 136905775325399) (leaf 4473303)))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (leaf 136904298930389))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766861) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4587999) (leaf 123710025212121))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141302345474209) (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 133605897822307) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 131407277777123) (leaf 131407143526567)) (.fork (leaf 127008828350631) (leaf 136905372803303))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (leaf 138004750229731))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943))) (.fork (.fork (leaf 4506095) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 4522485)) (.fork (leaf 136905775538359) (leaf 136905775440055))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 1242968575382764907675556167798) (leaf 4473335))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229371) (leaf 139105067229307))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 138005018271867) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1204243) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1318945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1908841)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 138000454344751)) (.fork (leaf 138000991215671) (leaf 138003138699351))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 11275427880) (leaf 12214951990))) (.fork (.fork (leaf 12886040640) (leaf 15033524320)) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 9663832080) (leaf 10939924496))) (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))))) :=
  ⟨⟨⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087408144) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 10200743955) (leaf 11274616851)) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (.fork (leaf 12885426195) (leaf 548883)) (.fork (leaf 1597459) (leaf 13422362643))))) :=
  ⟨⟨⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 0 19 0 (by decide))⟩,⟨(jointC h 8 0 25 0 (by decide)),(jointC h 8 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 31 0 (by decide)),(jointC h 8 0 32 0 (by decide))⟩,⟨(jointC h 8 0 32 1 (by decide)),(jointC h 8 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315))) (.fork (.fork (leaf 14362001427) (leaf 15033171987)) (.fork (leaf 16107044883) (leaf 16643981331)))) (.fork (.fork (.fork (leaf 16912449555) (leaf 11275624488)) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (.fork (leaf 12886237248) (leaf 14228414548)) (.fork (leaf 15033720928) (leaf 16107462768))))) :=
  ⟨⟨⟨(jointC h 8 0 37 0 (by decide)),⟨(jointC h 8 0 38 0 (by decide)),(jointC h 8 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 42 0 (by decide)),(jointC h 8 0 47 0 (by decide))⟩,⟨(jointC h 8 0 55 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 0 61 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 123156577386536)) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 105565196386356)) (.fork (leaf 131953475846196) (leaf 136351522422836))))) :=
  ⟨⟨⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 13087719478))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 123158187999296)) (.fork (leaf 131954281152576) (leaf 136352327729216))))) :=
  ⟨⟨⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138551351017536) (.fork (leaf 14228676692) (leaf 15033983072))) (.fork (.fork (leaf 16107724912) (leaf 16644595832)) (.fork (leaf 16913031292) (leaf 117661971955796)))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 123159664394326) (leaf 131955757547606)) (.fork (leaf 131956428636256) (leaf 136354475212896))))) :=
  ⟨⟨⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2629771) (leaf 3088523)) (.fork (leaf 3285131) (leaf 3481739)))) (.fork (.fork (.fork (leaf 3514507) (leaf 3743883)) (.fork (leaf 3940491) (leaf 4071563))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 25301221392) (leaf 25703874576))))) :=
  ⟨⟨⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 31475236880))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (leaf 2301971)))) (.fork (.fork (.fork (leaf 2433043) (leaf 2482195)) (.fork (leaf 2531347) (leaf 2547731))) (.fork (.fork (leaf 2629651) (leaf 2695187)) (.fork (leaf 2793491) (leaf 2809875))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩,⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 31 0 (by decide)),(endpointC h 8 0 35 0 (by decide))⟩,⟨(endpointC h 8 0 41 0 (by decide)),(endpointC h 8 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891795) (.fork (leaf 3088403) (leaf 3137555))) (.fork (.fork (leaf 3285011) (leaf 3481619)) (.fork (leaf 3579923) (leaf 3678227)))) (.fork (.fork (.fork (leaf 3776531) (leaf 3940371)) (.fork (leaf 4071443) (leaf 4136979))) (.fork (.fork (leaf 4169747) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2891811))))) :=
  ⟨⟨⟨(endpointC h 8 0 47 0 (by decide)),⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 0 19 1 (by decide))⟩,⟨(endpointC h 8 0 25 1 (by decide)),(endpointC h 8 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 47 1 (by decide))⟩,⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 61 1 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088547) (.fork (leaf 3285155) (leaf 3481763))) (.fork (.fork (leaf 3514531) (leaf 3580067)) (.fork (leaf 3743907) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18858967080) (leaf 20335362088))) (.fork (.fork (leaf 20738015272) (leaf 21543321640)) (.fork (leaf 23690805288) (leaf 25301418024))))) :=
  ⟨⟨⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704071208) (.fork (leaf 26912030760) (leaf 28791078952))) (.fork (.fork (leaf 29327949864) (leaf 30133256232)) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (.fork (leaf 34159788072) (leaf 21543419956)) (.fork (leaf 33354580020) (leaf 21543436342))) (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (leaf 28522758198))))) :=
  ⟨⟨⟨(endpointC h 19 0 62 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28791193654) (.fork (leaf 29328064566) (leaf 32280854582))) (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 18859163712) (leaf 22483042368)))) (.fork (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 25301614656) (leaf 25704267840))) (.fork (.fork (leaf 28522840128) (leaf 30670323776)) (.fork (leaf 31072976960) (leaf 32280936512))))) :=
  ⟨⟨⟨(endpointC h 26 0 21 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 3088579) (leaf 3481795)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940547) (leaf 4071619))) (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 20335722580) (leaf 21543682132))))) :=
  ⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 33891713108) (leaf 21543698518)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 18859425888)) (.fork (leaf 20335820896) (leaf 25301876832))) (.fork (.fork (leaf 28791537760) (leaf 29328408672)) (.fork (leaf 31073239136) (leaf 33891811424))))) :=
  ⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 47 0 11 0 (by decide))⟩,⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 21 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩,⟨(endpointC h 47 0 38 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160246880) (.fork (leaf 18859556976) (leaf 20335951984))) (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22886088816) (leaf 23691395184)))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 25704661104) (leaf 26912620656))) (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 30670717040) (leaf 32281329776))))) :=
  ⟨⟨⟨(endpointC h 47 0 61 1 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 20336017528))) (.fork (.fork (leaf 21543977080) (leaf 23691460728)) (.fork (leaf 32281395320) (leaf 33355137144)))) (.fork (.fork (.fork (leaf 34160443512) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 40134926082057) (leaf 48933166587913))) (.fork (.fork (leaf 57729259741193) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 46732801155093) (leaf 47832447000599))) (.fork (.fork (leaf 31339772583959) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4260121) (leaf 53330676293657)))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 29140078370853)) (.fork (leaf 30239724216359) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 57728185999399)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95111044505637)))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95115071037477))) (.fork (.fork (leaf 95115071168557) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 35737416605737) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 66528439902263) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (.fork (leaf 4292929) (leaf 54430456635395)) (.fork (leaf 46734412161093) (leaf 802244386511778662864833232900))) (.fork (.fork (leaf 44535388905541) (leaf 4342085)) (.fork (leaf 47834058006599) (leaf 44535523123271))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 53332555735117) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953849358) (leaf 53332689952847)))) (.fork (.fork (.fork (leaf 4309327) (leaf 44535523156041)) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (.fork (leaf 53331750395977) (leaf 831958574674831012416107118608)) (.fork (leaf 4292945) (leaf 841863304062557166928214392852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 69825498701911) (leaf 69825498701903)))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 70927023611999) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 891386950115555052973120356392)))) (.fork (.fork (.fork (leaf 4276585) (leaf 68726792233005)) (.fork (leaf 4334095) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 69827109511283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 70927023808631) (leaf 66528306077785)))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 137997233135739) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (leaf 4268551)))) (.fork (.fork (.fork (leaf 70927023825015) (leaf 69827243728991)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345)))))) (.fork (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 108311090339971) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (.fork (leaf 128106594902153) (leaf 4424073))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 114908697043081) (leaf 114909770817673)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))) (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (leaf 4473237))) (.fork (.fork (leaf 4538773) (leaf 1005262323854377006304043515926)) (.fork (leaf 4473239) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121506572230805) (leaf 105014166282395))) (.fork (.fork (leaf 122606352326811) (leaf 105014032031887)) (.fork (leaf 106113677910161) (leaf 123705863954577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 123708011454609) (leaf 1030033818471898054197563752480)) (.fork (leaf 141302345244833) (leaf 4424097)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 4456871)) (.fork (leaf 101716168319113) (leaf 128105521160329)))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 4506029) (leaf 4571565)) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 131403384938639)) (.fork (leaf 131404458745999) (leaf 131403384741935))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4571573))) (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 135802505322663) (leaf 106115691389111)))) (.fork (.fork (.fork (leaf 136905775063223) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 141303955857593))) (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895)))) (.fork (.fork (.fork (leaf 4555199) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4538821))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 128106595147913) (leaf 128107668906181))) (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107132035209) (leaf 128107668906121)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4538825))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047))) (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 132507191877839) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 114912858316945)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4473299) (leaf 121510599237781)) (.fork (leaf 134704738771141) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 136905641107669))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)) (.fork (leaf 136905775325399) (leaf 4473303)))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766861) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4587999) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 141302345474209) (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 133605897822307) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 131407277777123) (leaf 131407143526567)) (.fork (leaf 127008828350631) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (leaf 138004750229731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943))) (.fork (.fork (leaf 4506095) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 4522485)) (.fork (leaf 136905775538359) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 1242968575382764907675556167798) (leaf 4473335))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229371) (leaf 139105067229307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 138005018271867) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1204243) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1908841)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 138000454344751)) (.fork (leaf 138000991215671) (leaf 138003138699351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 11275427880) (leaf 12214951990))) (.fork (.fork (leaf 12886040640) (leaf 15033524320)) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 9663832080) (leaf 10939924496))) (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 13087408144) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 10200743955) (leaf 11274616851)) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (.fork (leaf 12885426195) (leaf 548883)) (.fork (leaf 1597459) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315))) (.fork (.fork (leaf 14362001427) (leaf 15033171987)) (.fork (leaf 16107044883) (leaf 16643981331)))) (.fork (.fork (.fork (leaf 16912449555) (leaf 11275624488)) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (.fork (leaf 12886237248) (leaf 14228414548)) (.fork (leaf 15033720928) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 123156577386536)) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 105565196386356)) (.fork (leaf 131953475846196) (leaf 136351522422836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 13087719478))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 123158187999296)) (.fork (leaf 131954281152576) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 138551351017536) (.fork (leaf 14228676692) (leaf 15033983072))) (.fork (.fork (leaf 16107724912) (leaf 16644595832)) (.fork (leaf 16913031292) (leaf 117661971955796)))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 123159664394326) (leaf 131955757547606)) (.fork (leaf 131956428636256) (leaf 136354475212896)))))) (.fork (.fork (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2629771) (leaf 3088523)) (.fork (leaf 3285131) (leaf 3481739)))) (.fork (.fork (.fork (leaf 3514507) (leaf 3743883)) (.fork (leaf 3940491) (leaf 4071563))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 25301221392) (leaf 25703874576))))) (.fork (.fork (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 31475236880))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (leaf 2301971)))) (.fork (.fork (.fork (leaf 2433043) (leaf 2482195)) (.fork (leaf 2531347) (leaf 2547731))) (.fork (.fork (leaf 2629651) (leaf 2695187)) (.fork (leaf 2793491) (leaf 2809875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2891795) (.fork (leaf 3088403) (leaf 3137555))) (.fork (.fork (leaf 3285011) (leaf 3481619)) (.fork (leaf 3579923) (leaf 3678227)))) (.fork (.fork (.fork (leaf 3776531) (leaf 3940371)) (.fork (leaf 4071443) (leaf 4136979))) (.fork (.fork (leaf 4169747) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2891811))))) (.fork (.fork (.fork (leaf 3088547) (.fork (leaf 3285155) (leaf 3481763))) (.fork (.fork (leaf 3514531) (leaf 3580067)) (.fork (leaf 3743907) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18858967080) (leaf 20335362088))) (.fork (.fork (leaf 20738015272) (leaf 21543321640)) (.fork (leaf 23690805288) (leaf 25301418024)))))) (.fork (.fork (.fork (.fork (leaf 25704071208) (.fork (leaf 26912030760) (leaf 28791078952))) (.fork (.fork (leaf 29327949864) (leaf 30133256232)) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (.fork (leaf 34159788072) (leaf 21543419956)) (.fork (leaf 33354580020) (leaf 21543436342))) (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (leaf 28522758198))))) (.fork (.fork (.fork (leaf 28791193654) (.fork (leaf 29328064566) (leaf 32280854582))) (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 18859163712) (leaf 22483042368)))) (.fork (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 25301614656) (leaf 25704267840))) (.fork (.fork (leaf 28522840128) (leaf 30670323776)) (.fork (leaf 31072976960) (leaf 32280936512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 3088579) (leaf 3481795)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940547) (leaf 4071619))) (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 20335722580) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 25301778516) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 33891713108) (leaf 21543698518)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 18859425888)) (.fork (leaf 20335820896) (leaf 25301876832))) (.fork (.fork (leaf 28791537760) (leaf 29328408672)) (.fork (leaf 31073239136) (leaf 33891811424)))))) (.fork (.fork (.fork (.fork (leaf 34160246880) (.fork (leaf 18859556976) (leaf 20335951984))) (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22886088816) (leaf 23691395184)))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 25704661104) (leaf 26912620656))) (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 30670717040) (leaf 32281329776))))) (.fork (.fork (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 20336017528))) (.fork (.fork (leaf 21543977080) (leaf 23691460728)) (.fork (leaf 32281395320) (leaf 33355137144)))) (.fork (.fork (.fork (leaf 34160443512) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 32281428092) (leaf 33355169916)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,36348583872420101510567642270797830,305741587804228498985678562294759821323,186104251986539797038821883895200616460,204715715923834479875035254791665913871,26611551468874179003327384360587280,252573765106100831984798803976665862163,4536095224758256227553485590548,36348583891762914624401709066096663,329669314529127012267222960764056244249,40161567950068951842328705229721628,334986226631124635566015799560618381341,249914984625695158228618696732784168990,2177945403340812686520137377560824216293407,38944762046103104174287087970193443,22717804196366732980586534314741800,281815159094122286975633414628268478508,186104251986542214742670987781759832114,196739373710084838569004015051107209267,4753999269073820604872522731572,22717804196366732980586532435136566,3169205089899514502266808700983,34400878286054996355003299541553210,334986226631124635566015735788138663995,140940972092,110339657790,297766625527204496884829708158133866559,281815159004971260743622292214492958785,337644682622688424010962916457897136194,41216362200273177183272971102195780,36348613544294680262263128614473798,337644682622678749505226878858565652553,2765985238665621959419466316736701247262795,111951056974,129667010640,146314006609,139865002066,86177910867,149533528148,20122051957483014270628282619662422,310722272073888647323062361,310729355623630548272943196,129667797086,146311647327,334985983202574757716887362800646361184,281709381577642519368962146,3723878398533872701730916634725,30506011848043778176203174583111783,34388352219162156208237,303083537579696611855188474320744878190,212692057929625910616795628322530791536,329668097554835392535778668967513034865,233962301564954213651349200758264303730,39674790119581311752153971198857332,265862476112590165051119559366939250807,1644360053834124851057981014944967000494200,196739374185455023761037313553412001914,24016036828635119678110564402598012,265862232723678548598829126245079847038,204715715834702797636837746145349111938,3169205088866370713557492830340,34401264525765547754731697400451206,265862476172014914599720371987679809671,43162096766047774152942870219264136,253903155380969617994779996593158066315,144701558924,329669314608361220000863092695000158349,82217674732442497187135584176420144292065868091540,30830530399284353119650688324735125,3208861485626584720714412200086,12332903453238093325509526112276635,41216362200273177273388948142854302,4199373111202938668743448072351,32940435828060225742544479585931432,33265310942300775141890164678824105,32778473654422589195156423413698730,32778156741772532137806049237897387,31317961906845500442008207579779244,37808808416699888321852770611728557,1782712243390789063004150403247,186104251986515615127724256599308767408,36750328120510008365233,25151990491887668129863527463325877,28484961778804814614710,28484961778804814614711,14605048363886200681223671378972861,337644439194159098196006006725696950463,1505481382111040180887931162822,165503815071903326696741732516450898124,329669314529127012267078777397937967323,745363285440105433296848729894740843586172825974706422,1505441481507866366797620023546,334986226591504507318584238012697940273,745361458250733975425032598413095105485347449458495872,3383883077740910741577662750834824098361238401475091721336249643012568,165508926308408199436049346892853776862,17363000510473306802512033401115105,2545508197900856370166179140067,11419337388782131451645641081158530372546433512,1393962082617626881239932431644203309175277,55660266152751710644131129214953362644061142974933292370986704274668917247]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 39058639255119266975238493215477621017281584546004153388999009040120008218046964323334259975518173455474870692280457651503102656691184929707536315090693131889468870059254812428530880020259334773216871632386808549710843404073944750963833958535006570240695044545354192543864218370836566330602390354786395769469975898642119615060637364471313750386538467174228519029352998591491285216624576828903961601130713359902011282584020555840935258247734464327789093916208943626847184673156593782581431193188501773249474927171164524907853334867997522394575283733386074705367144231698923667772153018146659425993329061963669328158459282940178573275762720694713758888581689121141323055398756886371022353561478254830492873543648151479397448955706051071561165661248573497943344948724421078994142910284215685172876655918362890016219311952690286701666670247068595012796515786292456201812065852833168987027112064457393040728958352485762413299832447540461114611268913122683114824237814145522186762893650114674695127432039215901448448005639117171625486109234154472678273411395210494272476061738946600264475972745976153276209574121326742042984106366835712846866566734272755883994950139096543211638769426876237337702465489127499795411325075161774271599102524806320089051246397081544822739823359761989105372081067806592878428931567937556481891103908807203902621599785189162446801466030473534830995842089719036062769760639613710680587848800188518517414509215059255371514584187521021970903971071257193378101852283344948708942272379624537299388710925195837793416757368344828475577787959746004959760311833289872736037663923900501427752604365395946129049771336336993050755363593571273261156958166438686906894160035319176338408259487922635003325843165194436060480024080647886297193405659400662090203340227137769027627003059725996680776041145005963007972220823852949810784361907727045838705696309171295340913243537142245491825604550391694022055994790563838572744951929161197648512798592196904893973157072486078231938049781878423258623552233043305315357479466911938632480196407957227623669684875767857546129927986041815011476443882326243024630271494263333770233884637480160144308599397568323618197085850904079338897353619897149671972962119804922690903442573899821818132432988424757066713737462662207440831244990392322990471324201521002842347194345814823888491618769775981272307108474868425427969138188184045742478086140804097357755066395456642103031435994382843708707835427669055371951550377659164393163684165684903106342074736425200584344142948785853522097677637928717915464592698080120856569123822042891832915932652709177330083221278904160635892243127465111718373370159586965831288916026748491702368585826442072468681906838011910698919380096689466175970730178570480440636425229682959424120965216989974882226557948436192514740164842203319470569545353906129167660993155874039501093074152987115598785333588458789176050668184257719050850566292742223806294739232511940423971915629519598475100153376147427333215562323659431206103404205248750713639906977233532107915804297725115050189283277262527969312934839399425983443272313973407803669439999798585214460047709208706045930039247230810676674583092679877547645072145757161423305063131104420932691943442759149507421007907942)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297767842154862020708585894520412967532,50423787118732048436506592714461577389465062768247462940480249,212690516010896621932307325074059301639,25962722349988821341376621411570456,413071664076652940791862007516871919252565476218087270437160588129,5934523216631897545218722287661325828012691576040091915107,265862395022569459364472591800288678757,32454242362093741088905258800255848,20203112337738224212161092577760114,1505441482835941850517021496183,1312278362197861317354473556595408277443464,225985959678009861941595997354538439562,88431287059663199561875595973254363853903456998284,40242836246231324739646833957540749,413056397650239148307838918437083946479368508877224695280366097294,50421923541288958533628185500027970815190659908334689886245775,4437082994599965164110731023250,36348465030176330186136438178845588,79660492936459243168279190775188774686678399423382,38944762046103104066176506045404057,149533594522,337644439194159096572332202881644893083,413056397650239148307482095616228163362380911426911314817040094108,4536095224758220198756466627485,4952060006904763897976056320926,32453915510860388548481635418870688,42594189297145527381072347183256482,34401314102605517420796239815283621,35374632025900666463176820036080551,2177945404801393765991652593900755492541355,4001278522268382470111868064684,329669314529129430118844100839923422126,233954431920667086385933130382164005809,329669314529127012267078770800868201394,44542568424457712653901311507502004,329669314529127007691781828566540882869,1644360053834124851059899494347431228150710,212692057454248473050364196373801210808,41945152189828673927506035142103993,334986226591504507170974256626002564026,4021049295417508025212949074875,416363076617914997764791393537212502624982666956253239169484690364,37321971173552990790660860997407678,30506011848044368562085525836174271,44542092968426389558421815418262465,37322020676646714446683558369596355,1376997623410690678515672364753467167166164705389056966,28558900526089675608296528441283529,30506011848043777671793419247850442,233954513109726621992815307437795218379,3941850149484205748954369037260,4476666848432088471460024292301,253903155380969617994779963607809233870,84044997826681856538151039407935639937595235472338,5031294213457524220588436394963,3486193907448872446047302980564,10170294181257344014546427426978271518142338009,33833218411203021913760687714833370,265862475865002157194043504385235358684,30506011848043777960030392468935646,75275987959132319964719184975657056162140813464546,44217812128272677170821680373273572,32453915510862602248077768600622053,4199373112531194322840518398952,45272259714157849693683916464559082,44623222606840996240117604423406571,44461201043516497215909047388705772,44785719597174923942692203409282029,45272497427662564032866937440146414,44947978874004137306083781419570159,44461359499843887198057040104985584,44623618776673100561448618115273714,44623698062872319335597100512646131,45110475893359959425771834543510516,45434994447018386152554990564086773,138793686006,145238627319,145239282680,145239806969,43893055861109536104855503377110010,43893293574614250444038524352697339,43893452030941640426186517068977148,146311386109,146312369150,140940448767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 70463050559653177415865897153614068600723547199597480880696445288094413008142528744450685691107249496277302020219743748816305594368888548636102283060023856292420204969537954510267557821941015143391426583056284306218620696843020644936306615855597137494412562615283794640559089645186557946219575505353306301960635124699851873237218835348547378602921561550645012136188617321018240519301785768349063396347605954555753497767711896894250518807296766442407121604656674214129189607496958694808113856121284162994127927600684344750107714518001649497066784323401980030496677326930105506842923591758828305908141156415041383713528957718193170295922472894055303540183917514061645390209404594528145450520209355303538277517290368141647621382814546927771865435665210238855224635997406686895590238595884811568874068635341936307648109698648274941503621651631819794706707227477532766816936921735340550178402387346028488501758442169033338475927666031270497589972501822773222174224241660907379768579165697810126097463377198440577404797014911551491874054130190009587163702718445217560172402950766446442440852405518603049482788047810043749829318016345056024407078357106211933035217333211997785398173657310831409869479557549343206465195048707703977901691362561325873189400087842708519871563365961212868658479852480501351500524175144730610977118695312595827482998558869907756236812732981069074542604818662619575024920703926716373747646051573781221304799182233397838981107876393211416996698276396422581881676560290887932361736346622620731083858676560746086431372655987101508420398392337188126861820192378349393871358484853117530226343564097172553303629433658716475221315677445712425858278039131816715668133882670364164881065855146830537099794249216014473156748731481110890583003270559303085776896479872890683284828925268268254486957222714870944879299764229934458255763935437491314609985357413198862190209954692038291387741708952583572883651830839251458965924497849284796483760854877032116985846098345089845693380552589297113681657229458737989590302200570165783740885314148117841994816734008302907000526569179882034861383925094775516816508838252435468145138251057479993634102346999747457620865432848447126533994685801420338918708963566435215919711868307496939005848081389164515890036878012341167475672671859534356157616782185008348525286353163629227620499350585697130555590276660032199798891890084819955737029178741600831992918144009077705343902102915458675956991824188848028761820937334148037152170155960137088642261787621168908975691924995150734710226279472213420968403093420610388952093157988735034203252013462831903434999009100957350708662088883706944160955287581371353598297947830724126326964915553190651098869443883121458276730027406991106250007952751032168599830979932157999520554986480866208837045498548510621323202352700157840822656863736079673320515104709140186910512803873876436824092389008514128731469142654423933258195305729983080831454602140949922926548039898970104397744579338397996640679921380181659486183098850328305040631567093836707665194830688292844255555747512754276010310991873195243999756407290589070209006250255667893363101593168334371970613025786113360503146728765121188319604619038472238794569351851612315010130472617848)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [142013338624,143087670273,143086752770,143087277059,147385390084,147386504197,147384996870,147386045447,147385914376,147384341513,147384407050,147386373131,147387094028,147387552781,148457952270,148461097999,148461032465,148457886738,44866611522084816285204971438838803,44867086978116139380684467528078356,149531694102,149534315543,149531825176,149533398041,150606615579,150605435932,150606222365,45515648629401669738771283479991327,45515886342906384077954304455578656,44217990394058842542234905365320739,44867027501375695995801217406473252,45516064608692549449367529447625765,156864157677295512735930502871948923942,156864157617870763630015519223218181159,156867078403699560462169804471293449256,413071664370984889262625886889453060059002582538149458322244342825,34401264526974030852492955592594474,25963197756440607443559670334100523,26286993318058866233089087030531116,4001239836642154801978277467181,37159692081219635016118158491751470,5031294213900534324130001359920,2931508511770125558515583161393,37159692081219339868212979138925618,4555910727129671834804542805043,32291636424574613711617968346076212,3169281252668908119266956416053,3169281252668872081673844429878,4437086614293784211702045217847,30830500683885788332523516058833977,3486193907448908483642562450490,3723878398533908730527935632443,3723878398533872701730916668476,3723878398533908756916214699069,5070913132336882697309108835390,3723869935610413541557664486463,3486156430305742534773857850433,3486193907448908483642564023362,3486193907448908474844321944643,4417277155518394959670354580549,3327718237245794467389037352006,4753961791930654664802058638407,4753999269073784576075503768648,4516285764802221305012859180105,4516285765982939033117443494986,4516285765982939033116906624075,4991683760158784831759117456462,2931567749578026538715247285327,3248480404358026903089242707024,3248480404358026903088705836113,5031297842006212819711761978450,4991683760158820886948710454355,4991683760158820886944415487060,4991683760158820886948711502933,4516285765982812925730270483542,4516285765982939033117445461079,4575694797429831507103957062744,4516266421989107470946063881305,3565402728330794740662689600602,4555904681762703998716461061212,4555904683533645479585176228957,4753999269073820613670764811358,4753999269073820613670763238495,4575714142308998702819847902304,4753999269073820613668615754849,4199373110022220940639400629346,4199373111202938668743985861731,4971874301531059630702224675940,3882421773158037992859834127462,4714346501600092891192249685095,4734189810298395324043813131368,4734189810446059357424277460073,4833217761362263787724288037994,4437086614293820249297305212012,4437086614293820249295157204077,3169281252668908119269104424046,4555904683533645479586786841711,3248480404357900795702069695604,265862394982951749853871815225852302455,25962722379003041012127721604519032,4555904684271605314527447880825,4199373111055364716153771660410,41216391921713714539212265485669499,24015403004544226530929624579445884,40891843652658051479112226904380541,36997502145959059064354061806736512,28558890615315806443588754417816705,40891873363220765035519318435796099,38944771949623418457329287430149266,12163153856342387330883731875086823016473211623996599571603,30506011845625926320801142173078677,30830976061325863755319075576911001,359572481838628352907392330193072395419,108679582387246384565439311781967595399858722047480149096109215,364226159017851684748678645383053284513,265862395022569459069324686621476656291,37321812696675042520708286523020454,6155202574516585540812355049533258839207030161288077087913,37321812696675042628810070742701227,11770942771933746296432997688884831961569813430539111535792,3308021213146746178520289318065,38944762012251852933385782236812466,212690516020836410021178806148493481141,212690516020761455292052988652118086838,38944762012252443301271329315493047,1341079759840499971006083916684386130050996685400183992,30506011848043777960030392469329082,25962752094399687247816819930993853,28558900526089675608276736693769407,32453915510860388548481635418674368,364889393821759551409513062005471810753,36348613544293942338457013966607555,110356576607101797108096338201424233487612941472966,372864761796469046646935904367153878216,38944762046103104012139907586725065,37240900967143111301280301044536522,25962752094399687139712835882325195,10125621908139062083067630774861919879709693134,10259399148764875065692265552726518547069113551,38944762046106646003185838929745104,28558900489820129916229604101592274,372864193641412136543087978864293024980,4516285765982921018718397142233,32453885830526723783090145503745243,41216391921715633288841700593538269,37322139533397595678552304642299104,37159860451945310204367207345001698,83315719020552326620130710813994578776920349578468,367547281658272473051472750623171646694,366885183194205914126007423695959201000,38944732330706457938591391767598314,36997581374121130480728698708563179,372204042546194121397460360335843202285,32453905642403350847595833979311343,265862476172013705378482625205320029424,34401264547527393225536329593558259,9991920877468806445495314853865972891526993140,11329965592705742302116361449866802615814821110,4753999269073820613668611593464,37321971167507623768772758745552121,32778473660467661069167947305030908,36348613616830967308897256181634303,36348613616830967416983647238526209,30506011845625926320820933382345987,38944762046103104048166506657518853,5467043063247482092334091998471,4555925234239507208155616023818,30506011840789484884347094132561163,41216391921713714629284258033079564,41216391921714895220887385137386766,212690516020836418285482280756957943055,36348613544294532688325962169226513,329669314529129426429441249515931178259,2931567749430542671314674816277,2931530272730134617810258924824,337644682622688423272516633379289797913,40242836246231619401088478442165532,36348613611995263976402144514282782,329669314529122175530854708355058373920,38944762012251852897356984680977697,40891873363220765053538114991789347,329669314529127008725411999445253887268,40891873363220617479517355325953318,40891843652659379770786331343197479,329669314647975300667699457731209991464,329669071219445975590522201567422584105,329669071219445975590828439737497818411,92816148832583733570785122053960283383422613132588,38944762012252443247225932884710701,3248480404358008888690196354351,88431287059663199562113333663126607758584455468336,5476929649892202222477537252657,652583508372738039732870895018889753183289364921816371,156864157617870762744337563727712851252,5358087406120805716087221327158,19148842992262549350840910433326391,138253991962742876746046859520825103673,85507971509219776392542182685097958881253405594938,2337505251030925999026462627133,5345925186646383832476210606973275168523862885652562023742,3486192698523052831418128274752,289791500574969112473386972039515608385,159517745345789463602844991597086512451,289791500535351403996074101564446774597,615378959296248039395661128,337644682622696886934710375181049501003,25962128096455789640779783964759373,40891873368057206489989958640244049,329669314647975300667573350337057658194,13462710013611808217151497037671869543427146709141792855380,204715715923878005484186006542571312469,25962752096817538851017280993006935,212686865177196978851373818865549481304,200727545634048443732645679314963469658,36997502145959059028320866741261659,25962752096817538850997489246410077,30506011840789780536655439535543646,30506011845625926573000522282571103,24015403000916416018380011912566112,30506011845625926572996116450415970,26611551471292030570492455897830756,3169205089899388377286107469158,22717804237470210811408946257204586,904041075565377921906117698310321995563766126219629933,36348613544293647100473243922863471,3723877189608053087101741962609,372203474579310141894088338353777874293,4437078158896686718790319641978,37322139546697403061859105378801020,25962752021862366931282223063635327,34401432907372293315395946845312387,30506011848043778176200975827375492,353584951580955029456525739244800513414,329669314529129430709572300759698511244,22717804197571231167219736221324687,22717804197567836786166188569007504,37808808427581106160151766300726673,30506011848044368562078928765490579,24989711416483701102559725712348565,34401264547527393225527532158752150,36348613611995264102518327780742551,41216391921714895004714603023603096,4437086614293820233901189404057,289791906767859638938543304787067803036,329669314529122172874523561740882941341,24014917721167018437698118224188830,364226159017851685929270266100464588192,1377018815095212671564847581162046186099149934054970785,212690516010925636152086164764332397986,37322020685109933053746711951349158,3307908780684068547398826661288,6204293319849893417429793817512894948761965077322581775786,34400878286055291574972672421107117,265862476172014913714006429475520648623,227315350279731086245170045999448266161,212686865157322237048653658938628543922,212686864563100137711684613937781183923,413071665327232167535409342580747542008919597487734576535966946740,93547211872572327642957256259786971417372275611065,40242836246227044608562604036068794,4209230689088692711951000245693,162184233775764140360870569237741704639,25962752021862366931282220647486913,196739779833645886687998519554443843011,22717804196366732980586534314546628,30506011848043777960030392468411845,38863255992908636178899606033765830,28558900526089675608296528709916103,329669314529127012267511177946068424136,1137511577891686624730932940520992638815472457087587785,30506001937269170889537466087019985,38944762012252443247195142530569683,38944762012252443193167342312887765,34401264547528721481181629229077974,30506011848043777960050183677711831,30506011845625926320820924791428568,3723877189607710771739761481177,40242836246231619959596413208761819,253903155380969617994779963605929924060,329669071140206928168818579449109288413,36348613544294975410161736666748383,9188963373917519526957767732428900237021124064,3486306342124979222029355455969,181245115454917081531403911285460973971655598970339,329669314529122176121204561909292471780,87588520700018228645914334544618897518685104353560840748439014,281812644075325390720066467934923658730,1305153123558599692064260925846475610854763935309633003,116933333969600480352173641170382078465030152787436,3169277634155644630609611986413,40242836246230291289558373325346286,3169243775968373949579543352818,329669314529127012267511116365095769588,30506011840787713996911622384948725,957917871879097844683379512124900141218292399870318070,40242806545342525758679089252144633,3169277630613869768457377846780,40242766921589419978316412020594174,2177945402367227299265665029762538629764607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2990614624479832925713741046900086640370029784213721537018754790390152149527289048137108011587933200387755537758041074543963175019209125929875325069764353960507572431563050134832426315180050408373183922384592097668064993188671047635658068777442654370659821309889689475928621358526833568843890893901074738144211807808242009703491455987990388818149058538404622315193971372755407168320303031919480501215526146046709541523933524843319437004018505297305136454566991227329604563784645102629915510451051717567784682333877700324096400286320669084928238323608143492040703361494027679306038058161965877681648743621179111609266820518626468988911108198389338008571541982157069045588622674195016239788451645589170593837982318661545174639069851773652191108097338744653176204547081398578891519551625742396841369066697814372467480716506842513234291431298935943433542011629672544726878171784941062672695794263187516200636108959282761593195179844474481285053177905142182139572796406336178449025628358833023097053062227292338714653683394963048943334377023319571514422934920004479580356159288341691256390562114539397618500601881194458344355131747888525455332367287508982787783768207904563948442771937998074946893636605422994361910278985580801961586032608038478424077853187697674111130698261710371763477670335728901673148357515660420909819823629291676847669577838620683339169439986909540614944985606418813704894284033443147947316210654673818097685811017516293618328925717222847537660456182633042009301234980291778565284198079784691189066433402937091688086377179696675779227958596526809924447973023346545432114051061567081982261471247510346840797653942790481057570110292427515571723198894459078526807822940890559567325967067004802450268009799508428505014660350958627634163430648339546902504524880034864768758855063128674824312749218624578986215496970173169125744764127947447987047192462440290749058775830220467853656418053505530056961494105986032238931014445555054329609460093060527972368772070856146422157231915799685122271005072954349815583644802722321277437617378919512912658185197437516512327230803803630907788840905701949504434856360398932135275777414499093581869027058760567314976819162823149659054341549511151730840296429597663924459178760166877424145496169604867102503111712246598310773237908339200686820463842340433254658445705644922592079210973934946269269404602333423538804375109535645214259751555190712737135439676836085142976853524843850572665514223137777859050185950617324971496531850591047827367707729838491852801077818816556878692374764679253149750773023332483015768433362476475100487453619423151385889599937203189385342731549219767961970183397683974704175772011403379867165489977855460487944600808387526112532472837321348390873705967701308999438161824414789989935392882901114667311257825200275249172712907160472564620359250356955751902909990842431230954616940668845877372875582272070353415061090986755187876617237924979902360254419765926454195452618366737501439278318159117018933939112744937881321861413012303594025318247866097298677124569485688614898857432154583895962180907999547901842048394088386152868227770413116043619773441324581361947569870958614449347521159957403790689496842710116714056896422068748097948869056891822538768381879801008505440252008379043960963875478088829842107712074850086902308219544313835966545479607804566607248437039121063619054401613856264287034796728639540976454920542498988198454392813575204340262373936369077854130538210652720780692870109070191948425878887837065212312256999834418556554795908388318957193344748304196786201959906500123842255772753402414207851607477722606794218289069179262287498190472479724844775538338833778758828873906250222856135829908419863144048076654909109877753587067515573165329046150180750082219419300294310967154276274571451433643254319507869703377833172405754981635118167960189200826800677530501346952246106304445152792884667785250394908052346731113732053403695402003718890610258784172365697338399291223423903080099160020005368716091994162349785344155097014400196478382017227985127534035440902869439811465914839166176491622377419272159626473542286692246960902468458301428127552618844219451860874546775370813815109187748471635079727612197219122563560699191534989298420651342543150645730)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [265862475835275876673440246468148991488,11062503686205093260427672151650747025093367297,26611551471292030678585444024489474,3169280052597579674625787074058,212690516010925636151978058582066206219,3723874771756197643273661879822,4753995645838190659735691204116,34401264547527393171484336630306325,4753999269073820598275452966425,3486193907448872446047034545691,25962128094038233131441306458691103,908369943863015343539271958788275225623769303865265137190336828967,366884615009415469799334813713528624681,30506001937267399876005604162311722,1652315302386369409831371695187328361874102111074620973,2814900154965600207172963535608499517068846,136649414195,36348613616830967290882857672152630,4536115777825355249546074101311,37159692092101738334143883918808641,19148456740462739592814643741038146,25963197755239945819331059543709253,4437086614293658086721343985224,3169281252668745956693143197257,4437082994599965161911707768394,22717804197571378561028340802917963,22717804158882210558498054978410060,22717804196366732980586530824525389,32453915507237153225034192329905743,3486193907448746321066601748049,4991680133381109777699910096467,10437984803371554735417746909729934941390214740,25962752094399687139728229582411351,3723874771756197669658719721048,3723877189607836898917606004313,3723877190198438934259764467291,3723877190198438927662693783132,24015403025097441167866622859056734,28558900526089675536219141582100063,10170375857000772766899147050320579241259406944,10259578825830626402348473134475019734632470113,35374988619123491063346348387079778,265862476172011286936547585587996530275,22124647882680307497095562130999490022926095972,79661072799406498990828966677110565560937590920805,13471261792859106092249767144208753882927732328,201698645310836109598556115135171973215076668249705,1484759992229295328476936901707767183290977016246441578,163706025371154781616953599482190788302644208735851,1643327064997196478836894500729042973174178612033197678,13756302622016330773350780332153775620204559397657137124975,62721344070318981486195,43893452080509369971880380652951157,44867007741484650152229848714679926,44461359499843887198057044671305335,150883524122283533243702548859871401592,3169280052007283877461758482041,3169281252668782003083959244410,4199335635830786269336103491195,751366040181198361233567988748171905341772066311476860,4753999269073820613670762747520,37159692092102476203906832300873345,212690516010896621932307325074059073154,3169280043742926342063968491143,36348613582981044467807019990554251,108679582387248942639363106292808206479808244286160801813337745,37340191655671083144852,38944762012252443301253734980392599,329669314529127011234061102679575762585,4753995644657599039016400852635,35569376273392911095452,31436873228929464899231,359572319579343058409386526011871041185,42270324387911640448179327707256482,128627130882875571899969947753229799845334060897956,25532906195880575080101,31436801030597938615975,33207904797183890265768,35569088038618712872617,33208120996354283116202,37340263730857307117227,33208120983160143582892,33207904660844448421549,35569592367010187679406,37340479798086304634543,35569087902279271028400,35569088025424573339313,33207904783989750732466,30846577304221549958835,37159692092101738279995128829875894,4714346501600092891179362195127,34979152441463406171834,34979260527854463063739,29665913599521821660860,33798056470364287506109,329668097554835387812853605585130198718,2177940749988112413645503076523699211867840,265865153113343558693827989165887198913,319035490681676628510045789747369580226,319035490681676628362580013708703536842,38944732330706457668276424519816907,337644682622688421649203181259380594380,303084186616800300898057299273850656461,265861907927817856972708107699985323726,366885183194182940403309992635133433551,265862394725460220944642825349101000400,329669314529129421410845856792834578129,2700651024622568861944482072042191928792786,2700651024622628261305703017232061942044371,19148843016443869053687161038673620,337644682622688419878315750183263639255,319035490681676628509307166423131985628,303084186616814806974820963500683794142,2177944737672099768393121896163227806045919,2482865657495024521249288380165442782205664,233954513109760473243821999560589940449,41216362200270815513598770016786146,319034273459790959834652666715211142883,36997412994931203487450418257696484,319035490681695972651595413098894825189,329668746621658110020739245842059761383,38944732321035051453756143542736616,30506011840787713942824443169249001,337644682622688423272246417401647568619,908408510449643334136139104302980209035766980789348142884040840940,36348613582981044305644446177335021,329669071140206931710737556789419054832,957920064176400335405481564874203827759446298450138866,30830500683885788332490530710001395,212690516010925636151815924593944467188,30830500683885788332508126117271287,116933333969616434252208668891460359412122296522488,2700651024622568802706673684664435073455866,2700651024622568832929819175030164441110267,40242806535668758018520627474339581,4516285765835365080527230211839,303082807244581361578370069700687795968,36348465030176330060011458282919682,30506011848043777960028193713592067,36997413005813306805456352475453188,329669071140206931710863664183571388165,297766625527204497327623638917856630534,32454083870705731396463146419361544,2177940749988112413645503184742046965012236,329668746621615791860731699942128195345,94768699154,25962742190879372856670636689331987,329668746621656897552262067939249231637,4991683760158784831759117424407,25962742118342052648240021454493465,116933333969617100732574493059120497116948065425178,41216362206315444395499133776533276,3169280052597579674625787303710,36348613582981044431769426878961439,138253991913213185178547718289151760164,11062487347334487942603347811156493484757686053,757360023860510168089579859809052980194415648904419110,22168203984436225330360083732408494481126037292,35569520287437729044270,156867321842132405853503949265734342448,17850580627670784019371763130013489,2337482280554747354984036800306,2337496788550026446072191751987,2337496788550134532463248643892,2337502833917084354158994757429,2387005926754846318955273492278,17841908446491373811461320263638828207747634999,175400535984487510605502791084166538251583221241656,17850580620416196084015860346885945,2505848170378668872755913004858,20528027062451702244878707438753595,20527967641331439860103998721333052,167352598515650383520173945803895060270851409155901,19554421889920217617165332783929150,19148773691802555110586853605611327,13462171238340134492622881656990468549127444458930342303559,421300192867089358820026939442735044227398416965033676640900192076,4922313169478949761892550809423,19148773691795766096273781121718097,13658306728175888440451684103284810846951407529731690174290,40891873363220765215667701577127763,38944762012251705323402161348515669,329669314529127012709926804134576002902,162185288827504661027269398704780056408,18256278336133659118347871094151002,200237143482908529048974384255157272050238021539676,17850580627667980114272559278167902,337644682622659405658518898293504317281,110282106877278966902677294888067018720575993770525910134003554,5546274849882225553863759468387,17201147288861444085591524917417829,40161330207542343086032230116071270,1352992458437645888043317772095079125188696685303928681,30506001937269170889530869017253738,24989711411647997950219589423765357,1679246391050132080079879364622315950503486706030319470,30506011848044368562083334866081647,30506011845625926320794537317668723,150885228102207156482906656400770439029,1393964076459769102956566077935074203506551,170160007765086287672575442036093196153,337644682622694465540305390667305686916,18256278336133068678422324312643462,1679244930395917617550144853392937194804968439681750922,1393961418003945892970163009980745885783949,282481720757956802662868950435412678544,337644682622694466278175153615687751569,8029095918612566411823950622484069674016577440,319035490404370806155455227527166531489,1393962080670386801436028465437770632501155,2700651024622568832930262401291091735844772,421297581372115025052059153794900204728984735880203656833534629804,175391615838862574185930956338293479766306453034926,13266646371565043334989264459072192851646088193401967712175,38944762012251705233330202360158128,2858456298256038507907365901228752038336434,38944762012251409959220845788895155,51427927413587528830988414364906824581005163807710365033797558,156866997591025784887606959978268170167,111694650957116006356741573428511924901310845115220704864343995,17363406565690657448978704881194942,1436881191097197457862408640320889276559123451069700034,2700651024622568861946990829236216427812804,1393950783611646293367418692644816489650118,1393950783611626486326790126560417566791623,1393950783611943398976847183928390371088329,338309296412583976163744493639943428044,92816550262334183804196178232813431728305295792078,335650840421014144417936879519382738896,1524566032192485535472954087621601756714961,2297891166231496493352251135954,149555026204089692279617155246125062100,108679582438132583644675822292987697615658353898501749229590486,13266550590592356401937965939432652092065888973091171309528,11419206691770613081462167525221415474873079771,30506001937267399659799836700088286,37930559479656249825248,36348544258338844324355649970378721,37930559479656249563107,30506001942105612037756732144654308,37970849813664483375029323817424870,4753999269073784573876480514023,38944762041267400769710189517477864,2700641054114219212625916590464944103331818,170161630466852544761167226254355077100,170160332283670170573570779131881920494,1393946129366549720583935413966923155216368,11419206691770613081462174756345092369017313265,227315350279694818322863526147483539443,30506001937269170889504483959412724,289791500822561956476607513468725762037,337644439114893452634860950338421757943,329669071140211768447159828212205754360,140913745711578420824692271570599319546,305886569966500165568829435,39025822326019093788656047695173630,6277823170604035631597923543943517250144140228125677688831]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 15654152696717936672638165653642481425777228485960498635101560483130890067134836608238285107986712643846123510285117279502921933924439732729388538468096632255317776045822298475981048273700144756800982866876293116143447639339394578116043587398671650695638436265495295692175981716286539841750746629683723045885775562199454867358574409462379533480986619644202821706938070902271515938746828110837789875205452962867596208103852140817303607471547711816711604467426010999990147573121483650663532247174145610976068228581238096284995801276823936298262443910521206443127672841346059180122021321180396924577791767333684084451354798589579946810934605291514553929456968563647173898374750396713302757170208175089035563759626557903806593212322575174323396050923567857885927881028180201623894685746722303186501015203584284846746311155782509563382726570242172869969048893791613350154310892006460719328666440557184791290763782271185149929720721013964445977357109001675913822734277319543035554915640657156542167737901765430098835276437452718550503697179265278927615004382220204261395808066532162267011502858186632897708132906614649733548940360728712394377941560435351470355215998530083663287526131776293900817595282810639460363146924370155826940850684414636232899762907233832099375342905005937737906411411671166938220701038560472029126656330917415315989985856824953738751072068308953975629971188131757562086025482041970819778919793649752526886089888876990490573952027379951083978243032564953930922659431582547629353397521683819881849792529270793242531409444382704795158682908705790095858940123011661939276564257718613855768652099359699777953835142107155603997372104383334948834988426722539124092921585289143221024726936526966829718069555607419025133097502885403752740956617213609505791540031946675825074493181604100062227212413742851209185841264949176608530389812383512053066287288924260949279702689856186963236705128583654544777916311521832877314103838852953059532227608271848464292909512225487396501299052712529093265042191128501254890889919833274709579390428836112280601786748105327432575025631059927378325731496685878274112390388779762319363317400361077861862172220432149538386185660770195062456271995988538709097073046702486546714531703050272387653830366942310003627741875424982931914843755928283511830756759652555385804885935242734619516446557435946910207880950036529291585472496633869931044101409660765296759339439800201430795866503653511703304369739934200783374758042056683110597600124282947747585669970570779230711657819736063309497113640300594003179348565874327616448326663607711867523091929747703780620331114911692481653041447264193391961064368895454789954090755021880025626428122101294122081755094949446406401826711105374120887728443800025053280960342399770154976951569396979514896981745238076918468492669720195890275164578933576494878251402144567294431926056230164454911983138714030514213365945141839678685414384584719221697632284729239748259331754534812524591057197065128149248196994227913538328855556591462584578069002709222286581256981885192825769859570447877003279826092294672595476082499734822585851045548766191386794321974224303667853631897382025332647825278349823393606168043302559904610526589403584955615412098659817005253736886842373355817171290096894335675081364839505232468251286818568084031912912863320103598730838964505735965432245773774552853628233178308309128520030096935789499812274387263036244602876456120270430445947568104820433716185932452816115674474736934031471231809124832635623242327033993241061981971464163849748786781983293384000275799167160659796801529116989000494361067425180703121859403113195072432717582536887091348703337296741254005438074217556789552350487762141600140579490623587123851644492010013437218700780669358388891237861508337116229801030943460917436485151657351384839328840799959097630830412453695126820033066480967639094438867480402529440815699855462421527228964872656361253186362305191081930077055637139590498616186276684110793229400044149277044226336444008034462752627795741668451691843082914345190807527675695356196406177986924746949158229161350029854013131656269340204559618579881986842231565037909640844461976443837745545)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11419293824663229580358046506948121642576386051,21410000446362810735540029879471673371051792389,957920064176400335405481564874203827759446298450139144,212690516020836410021160769756261554185,1236055111683270488197654453512067244201995,170161630466852544761167127295084992524,9411632335020900025727687879399439,2314074303036024007701053567077950998288406,170160332283670170573570653771986638871,330333928368538962083078478170904172570,253903155390880393487528376845863950363,2700651024622568861944334498089602252380191,19554471368832030211571950102779938,319035247173919140918604195990038222883,160190229760514975438565619725319280678,160190229651542397778858320804876654633,11196324492944136846192579546031983454449637419,5199499298584370930953417955372,3179181154470630322318047221805,388386084032281579677873940892158556379466326490668712815772669999,6470803559777660307767524055521265432573955217200858037577371584403509,319035247015451933343945585107155916854,11770239292735098172728945991197003846673093949913727342661,2177940751367316266693816665352112299317320,21409940550683245781172361810811812132835301450,11240670043142655615148938080450976320584161356,8965841583069081484818366458791246500974827598,34401264525765105032823350836500559,167499036239723196731544487686325147728,38782482959815115313539482408294481,7847281165733071547641704979845629449909082296541029800022,36348613544294532688310568200706135,1132574708316795968929658889488231364565081,10393241725599221924223923662074427873101125727,673533403548472718080841923317103129172443521842944103,942013257093466083001464919707118929451112,1306799277502701634944726445852501304186986,3451243452299239977646752326459157969972835558287234550177767635916914,13631037151859157076774522910152840,51427927413588259893984844159098815965541833156334055133386893,167496358505978722265632027459172964500,110289389263160433858847915210784194461122181559580322351913111,980114247877510548318353347471198300412056,2700651024622499508287619626080334317721754,93912230382827713696647095873020366250276633221275,164843743828624522414027886624747853982,769328991296124647218526375396738516779691631555745953,37930559327922571188387,7716885501122667688311644490340627705468819621,304683694895006758135666856,127328834552805052347631034628204795690690574955741079490790845757124831941704021413828787,30507170559920549075961097220823223,146232362140139805980761949803211495619,45200061518314945841189718868368487104756583028033284202928331,1306799277502701634944726445852501304187084,238730696554730592417166075690738870206963901403571680566970492609437517033898350347819235,154872262983045312566622359407538510108,1225158100005700395479864765523309837785374,2765983245878511705034564538047157202688326,1955681867269163568603251151301212271525057178941204095573670210090291995650547906013638957404,34388352111407866845533,131243588457832349319150251470516477369843452200036826645907725531000221725901530866638893084574226783,7895405798250812106716934036730906774973749600,127329988049515091832169606378337265097306042735125878708802866548697390236906255297386858,23059662072136977555857764647288069954489883031,8807608128688607490461910557139836117238839676095716307057136183926538970636194813350233458969610052828666282,1238086334658776081172139710927,8807608128688440608314649026733775043625629523723462208015401548731409089886155759697967039079006674230974958,231609800790396460854280510416923257625132782625214788839464881230352673774077,101244943922844914265826589905828543924881652844894210686458367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6347199039569532998455771860930131574056027249725704218847634454824381229552190887161683744187250594205491789940860185140299452254362567489735246901208047325759668628148489142965208836885678651552916337852744135885575766893826965739099344039358878096699058837996078842119950515226748042090182577974717799342555997320021286309309581196419527140357647387478971599121792738524905331244334115250691033536413374125784482670862561655240525696497011946365108971732014206160416025560207896566159761789649379594774053133405552795462125320252681217741932483777609513397295661969919179315564472421717810288933420473337961855604540724194624422707161462988971936093862506100828066275004827965904737072578847733402974031714492672119929649172976669693808616775000027618472101434773939686819266086458447797436825241175357297905052717579319057230897347190792402361992235711849212701819855167013201080890084086311625915889490872091028977598807995051656862534586359810329310050887781888799272494186458230681744050669843829487950459902757369080657494242584358044874384702515640858010025968920919943915018748384798034441510075490025348246630958350039215550738568478713090376574069629977577293842507724087778374490439784954469908788911987417195469844492360759869788283790540336526552596875494460143059339463959890208620355777303601129202687874952128163707589366492638430870616779476363921845595011566162981845371706861052873970476010772695923121754396598757029475607648407571492265757758936508145894084002298039318045653389022019111639796892591944609590700930622525507283064717343112827224750892788920800417631643520809759438559533768225951947036603330865473194199963340498071310280300601061834009890967046733532182245244886951281284732353941654326701303634489537007072657932623370631776893528614858805181799993717170995575343982492009743750332552870747810419561888605772907095392455920584338482035340553592124351706429093929715603327728888693805588103300252335248296603410728156235103045880714682174366604886226030578478439609492085087560928628038807138533667568764568922228946401980447901282260490170158786162733857949477417918176046910792164750766395765130138058608032181226761856690969970207588213533652794344125547399088762483296357907109628264078002236174931200558198449986871317446148079201571495669779689984430640360697620843068974084631759566809125060469332773367428403018306333660285492068209234367695370175492457123607351247891213234606874801462304899493932129680058253594645544031813820361746147541686194736769515263353679822131535650536814592893974249224042550903033403141458323678271269415507711282929357194142758929215572160321670507657851307877930822672594589999940805102646149417030328729384936703093722764921174414131222287285952210590163187508850105692692936939184362726412160646203504656619922313962709210199083510335018457682038487730951717508518793141485516777186179738402084563813074804528109846146195697180027145715575783446333588916183695364012458030872156108184713768846953872446455919630960199543625200346924185351879270211702151475265029085406097489932797694708705185960108819189064811177953455528418)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4199393665450719392253900003909,51427731233197440354790848313021304849165555681327938605259361,45200061575192570748925127587413106008102617846099765854050922,218945482863198685049659918305444986652905408127023944910144064164375938308721,310727143599617568053795463,310727142806984033635146413,47375868976515513850581,1904751846755736103278126328718836765066648340290106883705142666439968268428090073,700482399175885653210298252422379993181732085902187227,238730392968252019217072511704675761307536959785181714758894857516590040085298201218882275,1393964075891792305778110525996418533530342,18256159460035093949570041095133927,960870468554843087590405362240141636374753388996107037,12677928587229173487986414861765784494454101719875469482788,4327433491459143419050284975623132059515571041438959730356378059512616,1303830353263553897971323126899102295539057825230390573275295267873812903118599007652039203743,131243588470064513098901875989700022283534100622903669089665462522125208983902971741781272830333262787,1393964076459699774683456567123281388870612,231612009443626742693765138213514653635464963389207904799919798826052937587680,131243588470063516995412544145587750096411677404573229720532972539651579404893680621415005884082396139,131243588470063517359677804539443109126840484392994083191010020859861847351804704944653587335652416494,8544893441282695076510956450740675768598005703064174720893207242369890557501943257611930553654264,19879078640415904187234046782130474321610166416513209795603078397569375231]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24925960373344743435046133864048135469426132033543366310151545234308190869676573012893496464067511946012958101375208245024254453994785666748123693686394371720558826215475954141108612305142224922090549090397233034377343991713880594953516252684070593203066309923062439418262026064028333148698047117621956254401756549070838579004245266002362811497398704174872618978145561823289192409106057928694169594618489702560653427264876203039729786731733285306570861284134698174655833488085675336745186361342547296581188921737864725799943976527763378865612621495886354833639985268894294761033309425431790498090302372570203692138330456895898141997197598174493657491082622775769202911438725331777451646100355615233325905917932529961512057964033904513987491872607915551556128907215326798175972766581704946695077544756727921186145857147172200505947941503967320554760485019875483351413969346584319298371418288090530616187911639811617719535328124661196278243021960724502515978039879761458990719016810923821672656696915178412746805667592940365361737735803038360812668513456714514525468511380089878611662099421155340352268632844742000258489597068724030106998211207646486799399869230170311679514070557940753244999903698805207149023191711150440303300195058262586233682672944415978522779340873713405233183252268686802603591341985131368913859409838877859911627754556709654823133831352918045972455042215941479641611213875283532662222299988882021564415700733049932933363920540517385485912772508463767613177543186349146062912794476323529684326172488081328173344929510927726523630804338390451137451263974318092482913836102511384557976359558482454695591795267778208438588137239126787759378255944452923037822818510448339995050534823447599974168259346657332474469167297691811335750089013824705010909434137524934614819617803911790040926395118956565492612101917746848978301110726143693234576109504116748374220025463702069208774455462545522072359650347824468296819478168969653989404972959753641085769344977540996896222603165769499184928688500379007500373006931046702042987870103945743926708404727028242474192602460579105025254727073061798829768152867125473827907405601572590148416240624920813707653174054440451030977594022429839996223550913840353658725145762550762532280848957436106769530807667233319505733434646382430475346068069079639770898224413475999813903706574443124983027043077020037306702027323801551135811273639150505102621233884481592629431345354538418566105873817565550554745116649288586440042783124024496740791852334249026666420840349177225337116064736989079603999693360071258111736431572970778048155682055012935250844390115917233400937555291366135973926180967634688843676709274568847262903530621325385674295931546174674758471538971233641530836666086036575983809446126057632241263697943193800204110464177441474657621721896365198565469204642156117267841875568035774053017312068083872373869257898057045341640750269549)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1524607248402738305877448117557134419926275,15421794621538115001197244161323847401813081896315917438334004726892150962292346952974,1377617894613785801479872467228290512952595,8478221256761328360057474035883783674656757443590745485978079268137466288088363723284340015209769,126335341584106212258979632444741000642173779444062116368811547341625887476248030902066511,4763827823146768212953573989713,8478221253777267435855619283654054306336672978147464858364415240518323058146554958049986868256095,146525977127231042538583808618966706179886974868836,622647204156911426622259796502209390886190977064115559,70000501414317121797728250069635131669403607113189696618347926431483527491481937562881160762349428090,1075147476746760333713157338377331639257279325950895616011818829010917038832660006348014312453164132048259,16020937708524718350793094501886353157533467017880544582036733686374519039934009400831647613558262,131243521708234492729734108959516210312927172987143722022779156164680713182039390978515504367302450686,12874510051364816032030167122902797885572320331843540655615]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 270817811942298234219549344738302389613120772232061876475280496790993413763329635495545543960678993175788648274785801435490004636386466600733072729536041625906417515518895265082143785460712052128709562961451174225437007497811293930387993715365504488201442606844000436142793414159062499587012748227401352030168117747467543518217580305813623928615568551397948961287841992619639872300131450813992678210896644004321670449431156299756866425714113821555585458257418391444561971664715666796761676362885386380819443448337655951433543053119847558822979961585205815986699107881451679999174808185927860455133108087189058771846309456473238978447310710540848434317096047972820210927558018405620972479480550881382275430216790019332784590657819869701344710488508658858258438987709657462486837149300225218717456867561314165399185460619273870997427931019279000721239484924312282877241270988301971207462189801650064271988433922986341781481922834113173676751041053817877183548577506523112670401444176588290370745721193033823816959827835914160983697259705184262301109644226522674287672085353165515338813891830723817897356310279774635217072765543846364383994214997128717976155288773034157995357803439541185436303490649894276852668012911774989942444843627661893946517746097037653948740882521512105893876110634367089010306347878308445001345830716083812807245527979047514026280232472030486936149092193171503679771491548486372479919963442962614246789423052545309910270705661145712201825630418406097358767429845290774883266434808414251303480044832222610216700364157892956467374366490562859019832560485137751311712089212399541338844169720891287606774644021350504716565153502415607910568599179916779475372727301703255390543292525939216708938660834670890226484483183623365031246365574777333176518600984715809185553881553397226810481120054224191762096633025893841678234969177570089646965853230318917779596067920134911011374858972344012749657945398697789425458372171912887217388404451883339063266669043874130923999727679457498030769946526617610693144227200756139778895520151338862171161421723296149123078362982324298306368705945606559737793365309944520137376661854395585510425847835747750846219257873879854325479991678347186163340328834758126072872245052134270710946839887781650537205867832207903016313201163411349078064922694599184099370764188659408175012639215087684474044199323535767810410778449897008231614569452190542357167591933074406136226371952400720043421346420008078016467261390329597468761050657273823000026455537097081786031016121080118786304020080183498143013109948893122771933601096286966650888700722583771418692466826844541317768187095837698415765341684417395206118387120666515185255538379717297060573572980088139545667801982420661066961028355290214642325035972982530715867173505258076030642789681596701712862518764114480655396477)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15421794621538115001197242956046691563884714143986924451811780928636797863386633314180,835967140690066842693339587155652469989094301820772304196784430981,2337482271403306670638255153031,28558900518836120726619945607929736,50422389482798778745867769901973143123659973818560604864094089,1643332182081767934966475096620591174376589892134739852,16816139509550161353737414041286804366231707535,41216391921710319635653171937386385,44461359549411616743750903688961939,138253748573827632040485981406441774996,2416733410593332912086616514453,3763488853013203693685460869014,25963197755236404044468907309571991,329669314529122167855928169017786343321,329668097495405806398401504937543049114,28558890620151509451813688401567644,38944732321035051381575368764399517,36348613582981044467807019185250206,4753999269073694484289868013472,13756302622016330773350780332252819285828127122053290008483,138856393785606277432975212465941412166211096682404,908369943863015343539271947897910012689810150830064467352914337701,22433420678802275147686,413056397650239148307482095600276940615319556980130912444560285616,70985485415340860612529,2060145019191591904061881327538,2060145019929749903983484870579,11196226480323051828628045859867456637720174517,10691958093263943926501220499410545658641550913202723528630,3486192702064917745769821249466,416363076421755568533957537999574074973573410426136538144519593920,329669071140206929201836254181430140865,11419359166854344964533646812591628272311934918,329669071140206931710287196826682007495,1377625206665916067359056995667181249961928,160189174966243004940301015799607599049,10660992255355643705339399379847440983013302221,36348465030176330186134239155101648,36348613582981044413735236354482130,11329992833241945787864406443752662893928751059,4753995642296361760984998617044,88065822289435396236419063996141134836357111848922,34401353679211550028561421966024667,1154365408520103930076637037180977742356445,10259578825830626402348473872416840277052465118,56104080789850232588006267099667047951642854767935385052971671528156012522,19798018787551937914011741786415084,10660992239404177618896116063382690241740120045,2505862676750634485357627416559,3486306341977405256243390455792,3169277634155644667994081370099,40891873363220765035519320851718132,3486193907448908474843516641270,2177956700724061832635977922208422576005112,19148902452073750031044638491123706,11196291815866810011968004041531986138970038267,26611551471291883068604057329115132,22717804196364962093129069918527486,19554352550766775225304369922154495]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4873082816627937943793890156829761237615691569908206705598680813738873609342552621072939272467831929700007612387563718873782300219746351179445073868164712402187801236440799284465872395022319265300444502016787684994398496913489440568540664541413046345537359619331175889438468532946389200439666066740675495914876820382278838058865824679746834315349596471711078390062569578125316739692357859494110926932523492070930052531283452135161612496195364297570587348369620617105179947415624095624997781330249163074053346670606978692173707162421357182548163965213768121740570209992829909919571767665673889710195924510194618045083180324933386861118971260420449978142920278330722837186286776071853281583183684643985595571586093070309721403034139316830166925933127448579689713456464052631888887905354552452608228385238860452109195201460197172405897948664275077721519331522921134660762165295918313763164869672564790137609635721227233278801425013279858582122245380550407423891096794415018121737359954437034361603512774233093881124347792205625865166546609942946743531345621802471126740666844077586344619740228673021012639616883101372042344408236598675060389174249315504689436434598060616723653126517199698358551106639889970458014228865112933007585337938018020882824356599268572112217962553408165661186277511100942387775748207388184881132265600680314084788848608520413404888891212370676315943142438022456795584624119414843362354129434797854096797051418955792900993206181604980397584298432727290295143303414562460936707502427454196458667820027588637735682577357285570624652067482304622273332240714440409087585102954580567881672616578093924976656683872972763623950525168610660409012376447360950003939515204348677119681277519110184640651760042093983783827392595193112757870346915917322715427185370996861738930845994398455704463705393792396854791783816959421091961498483881244479715706670752693415665073226985128027437663917716892348820070516483181237778134485387456077892256754350650593276053628496308128554622371985915934365728790970942691648489278858231627852299736904863282072778798852203246406641740996873211794542763424064153401642820940234711437324713528192979999160404545860012877257526500866065476708611767000489419707165740984883984048132167989771105231856674493255534948800203086524230444010485558538818206657749770116514220493725554045952193775467694320638436839475638724772795439314189437037973191986136038222930074396839157753041919649603808652712645460593618237014457924647971934071719718727956355955899291703367327338939212611365970321587078294015563797321525481940719512716893101845814018959738436260783249608666297047219638122151434714383452446860290913515213572685004096022518644868713421883262688587332060786981417262474280984098811409055522943069127444526913904458855799244925576950242010730697047523910689574004333081752747792182171400746386639603493863253625678507702105350322220671992579380489887660286443899725548944003821203287177957787283745504081942002646033445415858520658510901201433289103407002353545539501677969341970478157500985708051441686248557101530684067209123372673229470370653155378112316929473963558161435027299792362)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1137487099211262991619707323668681674467907830341541889,28558900526089675518200334020026374,303082807254476418674640548086367756297,16950243382032016258489582540312572082906767376,8921354427547468002462916984370281288921882648,10660992239404177618896116801324510784160112665,156865780468090684512390237427472113690,1383005125890874026729080467310815207747940216016904236,112691631100516811390105610326378909613065896205696038297149487,30506001937267399659755852475965489,1312278362279337651528174765154028128673852,37930847710032398229565,22717804208451710937560003375276102,544757697290793406114646204487,8438037058754551612039633287356488,110351135219786966596253777626212629939046301933641,723023481685007148095545909322,1030032611427781456270528716875,4462595632665851859539573971624012,114986659662540785541731393152619913293,8438205430688857399929539855491150,13470597561009150809586003898015605262054072399,114986659840813822900603067730865266771,28485177951590149627991,10691958093263943926501220499410545658641550913202723332184,35569592367023072583776,8438205430690038063618846421000292,2307586731970293899966424916069,289791906470754029510015992413751484523,3486192698522926706437427044461,337644682533519256659741178414418731120,18256228812486867714883781174861937,2109692846564936687389403357299,2765975268563158233810025948844948529455222,38944613459447137696776123197268087,36750328120520745787512,4991683760158766782167377420409,33208120787447073841274,30506001937267399876005604162707579,3723874771756197669667310641276,1301390656171343225749438400860281440411778,1366734840804053956537292051786639048024200,3486192702655213575921348288652,79660492936467883474770346387822556013440562471058,337644682583045319678876023686871752860,33207616465637367881885,110351135219794277837424380257908496512753028669598,37930991930773590352031,38944692687609210104026253889216672,337644682454299560315707180920108327073,160190229770418496934323093732741193890,33207616465637367881893,37930847780401142407334,24621389435348732077344247130502953082060120231,1053678749320159694678235250336794163640792246964035753,20771099043283029592165271160332459,2535534551181956405069248831664,2535534549853646707775576318134,2466267937864200616824158134455,20771653644047997377359677001146552,20771415959560749822319662706827451,19554471383341354358905655729430718,20771415959560306866274713054322879,20771099039656252187393197337059520,20771099040863849787360533543493825,19554471383340321161084746806698178,20771415959559864162431345755791555,90797860470049200814006423830201809872701233766124313264103621,34401264526974473646414918148333768,26616194207829350918069906558637880983408941881703179593333061788377915607,88064439599668968354852734564948272309206914801886,30506001942105611911585577055330527,40891804018022546079762975434580193,28558890620151509451813686522519782,28558900523671823842946676698161387,28558900526089675482175947128742124,1439783732233632563168039548448966005050824026193666289,27894738026043368120562,38944454999495332574027354762486003,36159455849409736712436,751366040181198355249445651310438463997031452672368887,18256080245175486950287340747727098,36159744079785888424188,36159996281365021171965,1030072509964793883887432638719,33208120996367168020736,33208120860027726176513,41216391910833382162625612026061058,27894846112434425012483,27894593875670920175876,2386981745582122912755837673733,37045007525994258080006,37045440010097219182855,37045439871558485647624,643795319170742810499586040074,41216243335055682440810580035608843,20771099043281406044466639954092301,337644682533533763769576553964515205390,334985658604792935447676625533161545999,337644682583064668247518231704147435792,37044431065241954656529,14036685339096487350910137164996882,2765985239882804286623818176166197327405332,114988607486937961018789917805312057621,10385851542738602924436249813557526,1257893369531381514243792281879,1030072509817219931297756225816,37045439871558485647641,17769450995297411640469968065765658,353584951580955029456525739236210090267,1267729188228734577747379724572,10385831735697384044527094212436254,1267729188524026611312437600543,960720058781252303137454792992,1238057314683000550357629247777,114988526297878424526265853633073094946,1257898205234551881966018994467,8438344098112162747599562595737892,319035490404367171112593846004146086182,2386981745434548960166161260839,5274020774666148158052864696623401,37045295756370409791787,1652315302297128312091591210898127785932415122822242604,41216273045613673666662430986051885,38944613459446695713587870778892590,114988526297878423198064222939785044271,14036685310082267680159035093000496,2765985239314817513388170656539887715066161,114988607486937960871035792641359454516,337643465281909728267331472693129748789,1257825667914451535548186730806,16816128606557363658701200843443561478864085303,6848239524921139520844456080760565150485994178132939938978927072616760,10884075935245223430729421172554856847270060345,41216391873348564340362195088548154,751366040181198361230971632342559891938062422019514683,2228529045707235120633845752125,960720059814396091846770663742,114988607486937960871179936418616680767,1238086328902977555032871379264,14036695228109691816591184770998593,941986006053016187371786590454688870834498,8438344096902941780079754068205891,110354034316684709786947744435949906334278276981060,8438324291071239033574798873862469,334985658634503497718475150456691204422,12457177434907264756882493581137387314425349610856776311111,1851285632130309276821524684123872390914376,1652313475330600960702426500729174214061234527316582729,941986006053095439713407705040205973659981,19554154467063929420800240120340815,20771099034820106132725814975275347,10304662530355678051965987264766293,2466267937864038469641897091414,303082807244587406207630279030216434008,2466248595050924635571075260761,10036277337309508370996634897422416371295461723,2228525420406020251993724526940,201697753128553085696422786567324571733565521895773,1677026496120563267219174400007322886512991,7441662770544355936489986547968944038233187305745183937518892520939876,319035490404365970009328704911640732005,2060145019929479681378708103527,16876678292701649848690133898371432,2060145017273148534764532670825,2060145019929515718971820089706,16876707985128408400151892617306475,2386957563523289040529119519084,160191365585363553801958529909687591277,2060141394480546692171391574382,1393934830279627669643348809082270298677616,16876707985128408400151892617109873,16877015028112355696090513125417330,16308800550079037912151171608879475,1990816752280565271432715051380,16795825970994305251183345040630133,18256080235503637004795047330718070,16876708003262297532086269615022455,16876955606990470358136283273372024,1990816752279051967399918575993,378511650151609137191006851377143637454979185919802042931646833018,157530394208531512223785090168144798075,158859622352872861802435217420427207036,766335104433935867469583430496396955738214907182063997,281816538684227137607647391347250864510,19553986086660648848836117639209345,3724005336630466009922844533122,30506011840789780536657630504722819,6155190601164376991564922722807249567916256227334805889416,8478221253775263762085717105232207778747197150498447767349994154569956451843051685960296236687754,7063902636181436488782819342169141151870724908879958849754171529765259,1030072509522072030516449911181,34401353679209041055179220847960462,20771574415885778080750279213031824,751366040181198355249445651310438463997038049742135698,20771574425554675808310128072565141,1355829187359520482812750169327888750977432,160190797707605215301508561628316049819,44461409067013188158961899653931420,413071665744070960863428129755864266716620748868014138644339204514,30506011845625926032568558944952739,18256228808860532977924035658129829,20771574470294228995766846172537254,19554600181095743986163796461330855,19554600176251332709454635604746664,170160738040838446568405822199739031977,170160738040800965735855038590345650602,18912344190762428539357351712152738822718235051,20771574470284930701705843309126060,170160738060650327475403244937633440173,18912425885117158949925720328727830474896548270,20771574459409763918043331665961391,20203667001391982223896323136528816,170160738040838450110180684351972942257,170160738040829984087668572572074222002,20771574470294228869666056606163379,20771574463031375784018068260889012,19554471393010547054224503850246581,19554540746669918257353988017594806,20203666956655380587548992602743223,76360477402572386522163112148039747182904138738858423104907757279223662707358833433523761553204902711106197365176,20771574459408730900322427372937657,165508440055562227679051552296293474746,170160738001215898993613511089726267835,170160738030926464658829193134381572540,170160738001186884478290478049857741245,20203666956652428604120438751732158,160190797559035482822045437788328403391,19554540746666966273925434166583744,19554540726118179323931689990332866,165508440015948141847090716670394212803,170161387127459739248887528516135526852,20203666997761072099898176790176197,1393962083348169990967367625735997854687686,170160737931869496128879178768173343175,170160738040808219585992689138784641480,903469586076278390281444193804735766478564956463989951385685303754,923230103500860143901008988888897334812510116872561195874096095694,835967341557325368220425353663726722933883554549562271544635924949,124842339809796681127162116992076395108249806570814768416493962540876317318228319440216538,60667772056364683148333481769316609353716256340510638927782370,19554471383340321161084712983732707,160191365585322448404153068174176690660,10750222455414589441074420732966973746807579109,1305153123558599692064260925842848833395939838993932776,160190797796695791257772018860118614506,766335835942968975318349116519358602365067291485807090,2228525420553594204583400940020,70000067493055121425158047870918275654690847435310456755205627904749445505645298427201864519087923707,41785440836772893498627766491619346397595404633135962231677438,93546498069028305066359894928924637036670014202367]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 163995737084588659456183012755523808587152533155286664695649415939848576049280028779909162685715089678111477565923850237660394780139827624476111611234461461431157169091439238622484440914399550230865490607962335637711042419329685716655073865305841317493778703118611386201511438746802284680525808022021286267415129814286992405226303590616889087980242126846071966439477857319156105750936557617395365156842841214724874305019137781605491456797210554251228692091097172431046152417054285153721028357500839966169573036061006206988102092313987847694439559226030193028380375951453074782548545540773070074308694591049187418612541743401207722661211064674169772597828210531409946581870572655820081350419970149535455262176640411295316358155787635393562663515549991260592104356157335059683442838343819291500820980121082772916677502023883785532912258771450220003970493057673984504054160505300731377221286729812543510998989533399052761442575738556395960397297590156540072241073460724661596066881773805825570224284900530888786010687243573868636915033979455804362075409787470091594413997741275574298311950564781312362050499852969425516256830719651902766862453027023262311138602339917534730455399771151163188782276080192837496891142467509936489457287882248983698085142639977478131036298634437521204073913582104020516009351731037390805487099260691569673732579926568868658459374745628065721527530856976197043481836242320353184400538062762789399253342461483114745861686753458408691440370188434698791333656285338331512735118649992954804948022241144462640910723154586167553180334550268253903023289512697452388127387650833488970948997678004494118198277958348968923891518268282367717861336266842898399705852211005917367741547993765720239234975874769719719992176674813106290753290409159554052751438017250268863818798388027508797011753979760529609292767127500188840407195710711267011397495566977823584660631558150547305406028378355905105034994301032892427445535344594684783672665603596264410262888598932523904485038231016235513731191308479667334156576207720738291247767642578975403139127344327064422323392535706541809694855314632337768256650925411012379380937606534189298633126572955436496557266883616158007871964819817175332036916370487576584260850044173401490912633738749604582085081702834042732639462529522044641802552851305442252546029056511845028557229419866376145277181341913661154700502891207548791509170479064635782007613414149378846377841998092336007060641634364002781279500457940121779099895099988434381765029629080732825714181717026204659432243832895756376399627487330209015922217247583555387506802481416427694163226941766955856210182080536396559869000543275119365954924168792859211193661650487855328895716816089255561569297058055170724884152223828959286945094971166785142074601741943740684590279002274838135558370854342816898501979580801479733552484432873908241435980931758572015738307515869603265645469991845977387542873035885180261058303686017434672435498603934821936129782612860844481459947246641050417715024487130502497651979613349273543949038434125851039469634650161560764457271156722055192892103618831621237903879637001516232272306411155652647628672174862174814553503332902697944756206437854622424815357505984916900514951663330712062399427958011911646983327133797192529253927167023286403050763575759887805245247821793858016099560456313845294944608487685331627125040973180936170934263004314510417493848012217380594070125391778953114830128080101561841976874201053075001391670172490241645398263606229351576826129490049417824852403171920474874590271197458503684679980875361200793010824624222166723681870368386235256611628974582305871446041818789399474886562893641188024023111927520140895446752960330185732972805614341505337159201775343844318131245215913138329709432468577717899465426066597980784913434635640545649606893283573705714142534256002537692844855539931144462118799417050990031628423021390795289442857631155597761715362541852443434303033054353391420385471545214592139585901326646089204117962376327322509256788421519681607640329500282345960956123882305026224687740965933427645547898881415400620002933820751740987761736328321516590965232045832995623206354130192116222480363866745526238131290280143050415764611921365022169209261440162662801869760080862078533533272)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11419250252566931770781377911147427341974118912,2109658992509538397338682892801,24942610376724702667266,7870218727580943131299157283283460,30845568350569387106822,1393956766029964178882317457526074666230281,8631721346824383962305297638138914623973039109567657812493,4071348560748250827107070166380546623406451121442116760717330274066964,165508440055561014030829364427803435541,3222102007585494634755712837696710368484203028617061158784209607303703,35569520300618982990360,13631037147029210083208919297860156,1383035155358951805048186247840441262645965,160188769238825194475985642144511140666,18824324462786328815595410224685885,1505452361840152808872506139456,11083774087378140482713969774820096403869787146771740763126,51021092847294426406839077883490431412047813197179675045821486562215044088,32027421276050601649147,751366040181198355249445453213432415977655274845086718,1034939119167727885580119523280600046653852503977888158484085825091803598220299565131486045183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 883445337435115237733092058009521631437384448539115651533860378184951833708360733346047246298738864852905998290077862362550639545973741985109913870021069518334538266553000887323936420785952592398424656982824084578519811395556786214695941186285275264095036197088716692903116101241293999543421440175154751716928148268826431481947017401322139885151380655931836161387711977832742710054720751783819081938013843970098207269588612048263613367292085917644170143059420173849592380688317805585958637455851156079782381371401198297360656137732159574697899730011990704449348157534185951072741862484654962318517668100671987440892136981989655911581256127993866872495489095910508898993992173365960986583970789786554756723690101179400207023093364794371395517223219632828675325788170386371375017323381686787184576766183299870798036522094376961127745189341240384911696858434390235311738393217331404083864768956986060919162676625631217980340687202735287209511220668031792932680967931380738275800090029659785335381108278468408960102182736243843470066490597903847774818166187562165656814485366664384271329227999251263651679345779093581942602651822273068535733860415923547787303856889081762342839580348175134181390806488041346105263702715960958015409862439842761406400424872625015988093504379878371703707565461902988084471484408273963097942747503520147210527073942716474738813070473786919508060683636336664432298438939314220005712879672153599045937500943651256313850047185022231922812937933398392361513615993604743485789285849954215879885148260924088223487859078556975164323193491651518790231279627573088721285832727748692664763741160329536982809611268487965075107034216272888604462350069753452065405336105602761172811688945192798586724171321587534201806220046749781949512021854454357672328976427792942691935243584666014174526942952750430340561372695028631150947356916985945769991293734217374035824295048349358794430638001527689734013043149650998740638729601704517030198114315642117158022644921413617283947884058496454724775570364124223304700771880126978216522696868065076285811163985566384042613451844382239247713610853929606458578933979001339026511831154509439148727931941308727687599239967034114914088163219527463296104611980374571261682241117799082495780354354646949950761896118489422278790407808327108212598444978153595741089394338048005931384023417222768202672842378860836171771114664233316148377952221119401867640866635457323180683225620500247164916256824957058730183600578995687008454925003602690505471238202482520592927601622885151174762426866334096584890672879547260822432844941246598187293702181757162677133076112513413134527653912894731522857452014682551686795581015262398297355455196698891969314209977052069425018193021384479194549173130692820193771688956411136887836354916974127278195176555232056921478841871938066230870202624726458560482587431544374070452424505771755478550534319823895080213564856415294016046236277038155265894342958085395978158765)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [991017244326801854028725723319107173229570,1312283014820553303238019151062271435318277,218041188476811804355618179920843934865989649281214969791079850322723636519947,15421794634203095239942926103283530054364849002669433316592378664956905042420248454162,93546854880950151111270940402094179184878197154837,126335341695279282907041925734516383089004651118059991466634058788856179498468801584931970,15421794634203095509572012459938406782729486582174284765317064895117153377832220599540,35569087902279807902965,1312262408460115335062616946928265646843126,378511650151609137191006851378473433576112869395639688514264114423,126335341695279282907041925734516383089004651118059991467688744088246066360514058651805015,17363644250171410975505425225262425,15421794634203095927451185800773323600068220430978560206692803444496026834938179462493,8478221260739913932636128981388937274862864663657453036827117703804886544554142424726422440486248,3356909971858409933991414547459221881491763351073194781707782995944826,568963797548903419000163394980586494246922027747532361974903925666011051153870840044797011779392911812051,780531672905078692982350588334716448712357161935661590218726458571767830643610140208568510047269411949356818897577634131996976639006095326684671]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 21688049893445960237860673058023185000630795748492511768135002710399573491538405084231085809975540989794119074856584385086519544454999835422957369414059280285535541496794648492489647574796784740560607784472924789775054420517012441677034322210212143792477877711100142083874715067201213390586252213419746381098613039106156471521657669446514991750321144380090591274612038945940066226081927231097475545073231157974148128472993341918828418627743702938575722842674055325571762003645186860255329865379343181609581966743584532021336366458449066281886756406148520451788992646081437080424102360248116128906580308259728478159462464808943632640790297000479340753016966760383558844842324326334667844423331236358659733377178857152922544171624706176888931888606721289611384517940436287299434963306345536926712241009160074336261595090992612758630220686156389544915879105402905237900710679286946386665912847884765316019399091579837989744843285831417331600702060422461792912981298202849052616089637783841820569763667146344308257607398672121549118094780088562434196853318022481650563091476811047288046638574158141582515815299160110829471654441372946446028067370537075022164530188242430480210509470371449129516617543246178440368636571006656991586725905217481175285467823981659978950789162710372384367989052027851309481745450667606987919677561057688133618498501433093315440274170663282119381010257924065863129221810034386458339138102498804046530066975432986216343344291448784412388486122120329310501491211103687581982220308880202418271103834999422573128283946885095783362777586735298058520765551236172312537826444439622220888516938583277398661813606912436405636542252795711710378966623325278922708026109428356648117964948393046856845839578881013599454779744324433893491915529722576365499576489549641199356741296979426569991903627354793436204972011351372359325240794898748982524768770992658644080538305713324274772855798724339108940020753061408247949123624993873094971350507835006945634163164560829524308565335374071646192989635744624661432921529311797116461687852370331623932719688521714416444067061263317444821914583498933031399087470949742122983159075436010652133508993733091052427255465131576138103280280386301618462820628224645692828544675391148506520719749735394222574210391372938380601011058340744673393230183282758228865430087190950890354627643972473647780199057452249041271511991331530187598576546078790787310077162011054470976681077012027568969719467368058408720698537781740041699634299490599272900517827678742560364291621019152987925455481583679440704911502672875793453377011956310802179237213521960805365295789313821198790882285188494802066479436911213701009237624028102531951940838632140592753051337347489729481595035949071813719421957435664285157686978865595556552370409505368419434339615974849270218972952055640391022719601422393674317)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [81851853291834359042274525422228059343095551239750,165508440055522328108949315379700278856,11062084398505186091987850757630002745064400464,27720662318255924590721228738918256748737416315458601247361605036253750866,1882543290307995024407095471592227789839459106771170613489884031442468142487545631,34401432883192596205320257680287520,2386981746467566628293896152866,4199373111202884625542819260196,7870218727580943113280360727291685,35374632025900666409102808116209446,138898899244981997111905223569203731635322545588212698129870455161066732793142657598901982279407609639,16950243382032016258489582540312554485351819052,11419293808709735243075065966457957776578062127,138856393785606277432975212465941412148612199720752,93546765677970686946960727665432462359004847810354,1305170665681633774773244347903806822272010463199471413,88065510117114241416062378050968131279183730452290,44542390045021008047095326872020819,30506011845625926014483791153506133,36750256177261958506326,299837365283146665667077975,23466870864023688685400,32291319492581300602383184215648089,40080557159943335986935037354813274,35273831906311351674715,35569087902278197290844,34388892651104552724318,35274192194281541314399,16876678303581687059374786375853920,34400878286054996355003282361001825,31436800905252539311970,303084186616800300896886231428265256803,14280529863433349509904810734266212,1713513346447682839760635176805,30845568346171340597094,19554471359160032998530196309649255,20203666946981021452622690687493992,421300192867089352973797360883083839295765474669296327982509041513,319035490642062547105465769151024441194,281697426862290332350523244,15421794621538114623728369930789255656852016216403548604776496220316811823194340173677,281815159094112615569076462393318025070,6972804756407366298735789525188346174651057719367891860227028430648050535599170183536652489893866033079494511,303082807254470370060613257721325135728,14199400200840226471945235253962610,8653603923711965991974300147193336065864345459,334985658634503497718150761527189809013,20203666922798373205909543204792183,38944613459446694974918353094289273,1713513334051398678871871596410,175754849957393801836711731050453655289613234218875,19554471361578474933569814975326076,303082807244587397943326672479282898813,281816538297955991885722491421754763134,751366040181198361230971632342559891938062422556387199,20771574391704161536390271523727232,1355829186628957499554653143207486008436609,1352999766525651891796594602463868984997526146262771586,41785146543751520093958617939865943343125253613768665729607555,160187633245621602341258910977571268484,88065599129520958109757111016728011567356961105797,3249066894582034894670644175117601848082512827575029637254436335658888,51026143874639922245139741446688498801811905160083711824865161,38944762012252294664165725051660170,126335341539601336092604645566437716132299849781599083348381750041580575253763744283600892,28558890615315806443577746414938109,1860302159272608625331350955465165343017730867354876330064844301696933042659108863]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10250804195765366776224495112946995946804830468013027787084348512780431650513007908575167098905943587445114055520433922787445530322498118502901485085141797522496568913201175029018776095103016726807822727819757978621768546233273944634719523502099490321600556873280115538823115582421438574596150117681592983924913214521979027562223307886656123401690159843008448847434374648015403992607936421600473296853581976494991841351124382810407688764132121055505543450420414748796799288654870554176677372202713308636894372012933994549976811651748222548135765235531861932937921831592318513522654416287289229031141590153143087524936007441016997669746554228902331150340265107825002706315397436911759309073261356788181063627679280355521762797478897186906646394595875063705998868291783647593831088891194278484732548156018546626003423292342392629917963404849540885120445146634200285767635982021454442392983505921209656977826423547504746682821128171486818416942706752509150386212834368101719352013611772517353518781657705134478999385747620149931157704966966171943509761137038462813933297549312928378530887997560370479950267329789223193943803560964070216202950669271666834756628329199270886269324842171811169864268701138383006328306367173318074167261109890325350939719091169633545142226400702892638371224149067651544053852666691463383399295698345211142967061826617375590281138981662106506954742108061222208931321380449035162928296076412580352511651804678534379943813715797663299463455611004519944568262211379252666437044296754464121547983767365827139699759621139256549975807680469153478469521452295079957469512145531736899473095740156477463140944227539375581172384350322555616720605963311571233441767872309834177895829934631890799897420697065929896975747445623958615487716162333341142957913022613848952152558965236256037141255369654157854312763502576147810824323950941778493431539697247562507392765242767356240521222910224714644177435280282920219207420243507034751913685032929142990199691331909252402326216377949501917300471762613372130591129074381279530923542939408195075236857181110783444289941236311211354800957462367492433306135767379279734207239126988148764658591430673060801699495193725810157419159550656635350648599483188260537454641029701291091617870062559684205755105615564622990596408972328876767573595947994302924511317898508848584567517278338697661555173368183596168058589142963956912679831859433155860129057486014373045317201598894636177189997979785128559745878414380921231426585158394495072227138899624362405908496580659435959644418367860687459063870881412673533799520759354879349109200288331814208634249984956451383638667338704763607113076586582012782507914364378501720100548654822349297705234052793748251249124060596745880986461771272313311125741422201397031898711775823565966504228201967291272828939042849324064162957340940992330297791575368346713902040036620406726495594356021482388073741027908412990558508881342833410542157007281470770754424102170370484360408471641652287312219944029623678006063988877896007378012587210355317071540016630732110997904949954799647661709779105862875940054831505013731210096581696844872349581973674715746843034198669367147185339358380035981)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797782584064919840613107331977913739723582795907353405105464774760582079021240725598962051318917152,15578148468979770443927650657151046,8478221264221176661611572588358955045108671318266766267038345649599185845147974297495365629356356,15421794621533366222241778023246791520056134006542856853812791885888873254701192292728,8478221264221176661611572588358955045108671342212740334513815891690613840900518747383869177178492,6277775271347812342470960543298506354091720624538676472193,1312245128333633501349510188322912954067331,312791155741119941209706985988040685254763520287660145676088207987642191145404696314764968951939997799909710113122715,38182514128554680323450558817254001401897808631976308361991432499307099224233234673981684375576923903236839156169,124843250517340349019200954908773117479918292604404310482750453869340347089268023557728719,8478221253774656678056896565086281530224027688219566198666217074339783870930360948556418064165330,126335341643391756205787695232167139785511410614806046938142233302509434082437864244750804,4660951431434461335234452096736435551571330994497543475828480812929846912833556806681467024235248224238152183,127329380995129046025984692420908226442881519080979597821046768469561477625555736563657215]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2234534068928902680129103161027479527302732177742265702795854336946074908499026703161179703658760957558039902828021688481729100159590929967253902713584780339169825798310397254441724737707390409117492587909811430609113247641800487873515491156716412129836253630600858180645789611327550897272548691661269052402595649230611209861196956159127676876510536234113794203269218027198790676361241562751221457152166883318108996010499910108284186045070597987399799288155256182062737689115129831355711967128062042717592842699596681892769970210359386556952075234535279986872769545803758515561870086366673642349266331946180390126273364852228902174038136419647999501027312342440441976659217366745354449639538053007528517038217652418466761601080278120811177934301773599723695545455732335507730786620052050550571095759601493994740451710342242790916854941649228147753283710694927335324623227282603755432867656722903175307106267642330629136562898728782003710225769194324053431692888377048764225689091535117591945751901753633519211862484237999251972236347935800405652478086493697009489569762778305007081937716974753281604659570438521759668689110630679875061882311891461503776789662429251644194360542445840803484134457947131673031023427358856078798268691181800764968871395453090012655496222906945241656849943489805767787343198391411737209888095803012715882660468925927420190900710983965918040157309157157350629638735928638366384676869222418266376846400606233364407905921704701835904244418858981233159856060805767065126203278299401700028710750849975856199818321116257099345682243143850569057006643846692361451789091435944316622881490309143328638031170214952229753776507040804897744711925787805798291231730628986208894766986906186356585015753411908154111106377185300980216574321845279752003913497577338892500033131609959967809942818760080905518721690950928217837368984143945845457035973075664415395855784441715937863151339294259947602501624297163828078560512884357333919795898374603658364371716544792188731342365108739500489331043094386057413301672691022388136942478331952927367392965075803294730969384182474466204117063163328517762111109431312323661734672073776068749348515044952161320795923930341293134184156367679490955273593561658322812723803070864327362603650755021284384968912168124360640081522506920992640687925870178357161157836898646664736370751623855708360321444360711224950593014125764876481837600684992972198558459421752538696003424254131678803349270158496062317838290193290177790454967734403306621454047734531339718761586860336477444216115262466594611993546708081205429853906521802182960082567347153087954141063466150056569593032837022445191677683537723764018530039747289744727344820360120272668106362413546876130071696882275019091607428856122534514924661471662282537448772538800192884625573019036668347309380777157705211216869590646168637146298774579949825025194415273023914984408308588781558)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8478221260739914006743066093271279308080925461509547278932381871067778724693606903770855327771344,126335341539601336092604645566437716132299849781599083346840118551857705489826366904969951,126335341539601336092604645566437716132299849781599083348381581681735232442046358002707382,20990958249583896157550206744681861987117807668068901814438056972988225515525052825742564990191502973337357124768941211921338,8478221264222026838634344855501086012965202795082020963510898146211958532172894761146851495357420,4660951431434928680203143753920936941524336545478559759029666383792133934684067561544620571354871493256391679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 33369003342277962667449854217767651685519205716852462590607359314043689718152829192599804075216029539676262992345424966161915394382620588583406921763655433865352741797088787130284974957307010130578269399722512968473773782367738600387964793917955401332159601772142126730215036158412406278784248852018713796459766892191851371594976936926403592663308269611656909066858921048146326919472323628916101401698955643711381559548310396458676010154376946425522375301292584074004401311045261695607879543716165561225049063957928806253561230024999445743028036268769951096131377931858239850730602838145677428785464559441229581234033748009698970556050311783092506206830572338014242012021376330891995580891525125067642619507588057401509860977102551537062449751952803928517104964640098685833263437696242407543403783757499474713218738372783480103621167006728607155935633434884232270972959134697405217564908791868761080077435922050735282160906881276550077420987994344382167325059943293201045290162893352141076678376441940868259075881416834644897382877551407114272138787115761467082942711930194949021388060089638143475145143318025813596963934750670112211651493201782695663449058903086793729623510401246976262340079404620861393682064135530072598035209418949623697442682459579495652155936523787938201280656580667435352899511235916463597431522387210719685274643146499081810933687448659933179770666584602382579547521764863539314428438308437791530299536305516757488880086470651482041688786061890683221895150958332481602956726696475471430453399838063558603590231243370828776334180919624508644686844979361723467217336015881690108288197436595195354266347017931997131855923411084846849889089464054132231805735046274899910869036200039438388347986343098055855765142304953231705538807327446303908702121302413392616134324139202438638656784013986554976696859446089162726980187097708984845784023583766328309527183074525897902896143154054788421735850868831005357457266534198177036614589307061200817999932413962046573639475004152996621755536227844792223287996933398367621552662388067553135842146568699100022403828534059164495782564800486712345458768108509333711806131764414687126438613375141128514888235623109572123044539087643189853557454851595575814923666118395500318468929146827844958766502483494146934320635458601133959647558969303837840066147502458816727476133608784321674189523656676206593366150072211654496409878056909784890919285214150385520438521981413784997144601274007150652763763102169659051097523008742782260133079071618988160256122851963436981032749351925866285937824018590069958204302415309708949446984531097235323331335640051226118378116325946926082377227377382346194979657293553384342566302175905870165472774990393113297561821231981304685926896165685358108622369869211129143083171649116369305971970140884221437578326731022042210771036302016080038681071792042607504684748253159147178381)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28052081000227866985593899599516462874343195063548760061155992828700110078]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 255 s14 11264 (Replay.Compact.unpack 255 11264 705989116278339691706295015913969038287937373925737892966322735695018464716511128124263321881496858778831595651754931816924000733144895797140195184661975412576713633304971833748639522725965936953317224274437642955212064338732681706469649012360138193500384420952369395911998406099382319055193413106340387675369307267498191608477791001737694839079390258716571637540759683972782000570286801837388789787566275445329521406646100916952312931886689004490026635044985866871605956005082680690873524749769551447394880810404702315592581051019882918073173956876235399112056192031966544778635220276474470098854429026058457944731276764159874127669077434181842952851920254548395559018093066932074354624047623142632801008424364309344130463694618544917290676006349573493882340542270071232652149635971827016070924656301104722107111750214263653999559711948902168380850326102545584909316043166720139256201052648927408026143627786729440227229582865427854091844797869375073988502170494724982436500123592345729049259957070586219595365887275491542436192401766546203784219230525260134833112991926281996973338092878751068273089571416850640508144729538456752312695801159045436141070441026753553010072191895088747623538620564933453539714816494004300469420296184534062998213997656777932451993880056935857466178414412972599486073772034135638016198823179136009138900396441972349737394160711550035836741688128370827243441)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084469863702388714486389490411966658183269356806651576328 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11518
  rw [show get s15 11518 = 32566525313674753300084469863702388714486389490411966658183269356806651576328 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084469863702388714486389490411966658183269356806651576328)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b49 : f 49 = true)
    (b55 : f 55 = false)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084469863702388714486389490411966658183269356806651576328 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084469863702388714486389490411966658183269356806651576328 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=47 ∨ z.val=99 ∨ z.val=110 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b23,b49,b55,b56,b61,b63,b65,b76,b77,b86,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b9 : total t p u 9 = true := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b23 : total t p u 23 = true := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b55 : total t p u 55 = false := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b23 b49 b55 b56 b61 b63 b65 b76 b77 b86 b113 b125 b127
