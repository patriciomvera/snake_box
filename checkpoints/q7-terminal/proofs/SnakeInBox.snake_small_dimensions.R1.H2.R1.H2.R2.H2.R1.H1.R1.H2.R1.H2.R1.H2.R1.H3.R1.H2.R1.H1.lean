import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 21441483431939) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 57729259741193))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4374799)) (.fork (leaf 79716807745551) (leaf 79716807745545))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4374801) (leaf 14844816416771))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 4325653))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 48934106112023) (leaf 4260119)) (.fork (leaf 4325655) (leaf 4342039)))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811)))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (leaf 34636696870935))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342732825) (leaf 35736342700049))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4358439) (leaf 57727112241189))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 34637770711055) (leaf 96214717030447))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 4292911)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 65424633258023) (leaf 100609542250519))) (.fork (.fork (leaf 100613300412471) (leaf 100609005248535)) (.fork (leaf 100613300346919) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 70926620696633)) (.fork (leaf 35738222026797) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 70922862583869)) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 46734412161093))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511778662864833232900)) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4342085))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 52232641437767) (leaf 4260167))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4276553) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 44535523156043) (leaf 51132458688581)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 4292943) (leaf 44535523156041))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 53331750412305) (leaf 44535388905489))) (.fork (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440)) (.fork (leaf 831958574674898568059919368264) (leaf 4292945)))) (.fork (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 50033618231379) (leaf 63228026216531))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (leaf 64327135158293))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 57] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 841863304062557166928214392852)) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 4227413) (leaf 65426780905495)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 4391255) (leaf 48934106603593))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 51133398278171) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (.fork (leaf 51133398294605) (leaf 52232909938767)) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 66527500755017)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66527500509225) (leaf 59930564993069)) (.fork (leaf 59930162339885) (leaf 4334095)))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 64329148555347)) (.fork (leaf 65428660183123) (leaf 66528306159701))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 66528440377431)) (.fork (leaf 66528440279127) (leaf 66528440148023))) (.fork (.fork (leaf 70927023808631) (leaf 70926621139061)) (.fork (leaf 70926621122665) (leaf 70926621024345)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 137996964552795)) (.fork (leaf 4268551) (leaf 4235779))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 950815326183454880137059500096) (leaf 950815326183454880137596502112)) (.fork (leaf 4227457) (leaf 4292993))) (.fork (.fork (leaf 4358529) (leaf 4391297)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 114912455172233))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 4456847))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4538767)) (.fork (leaf 4571535) (leaf 88520417992841))) (.fork (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 123709085196433))) (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 1005262323854377006304043515926)) (.fork (leaf 4522391) (leaf 87421711769627))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 88521357615255)) (.fork (leaf 88521357615247) (leaf 105014032031887))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 141302345244833)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007)) (.fork (leaf 4456871) (leaf 4555175)))) (.fork (.fork (.fork (leaf 4571559) (leaf 128104447402149)) (.fork (leaf 128105521160359) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4473257))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 105015105872015) (leaf 105015105871919)) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514))) (.fork (.fork (leaf 101717107974323) (leaf 4571571)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (leaf 1084509830362490931464203714710)))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (leaf 141303955857593))) (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551866543) (leaf 140200551833775))) (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (leaf 4538821))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4473289) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 131406606491851) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 119311441764563) (leaf 123709890961621)) (.fork (leaf 135804250415315) (leaf 135804250415303)))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 123709622509769) (leaf 136904298930391))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184))) (.fork (.fork (leaf 4473305) (leaf 122610379350171)) (.fork (leaf 121510733373595) (leaf 122610245001371)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 123709890928845) (leaf 123709890863261)) (.fork (leaf 1178595087880760525202285363292) (leaf 4489693))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 141304358772959) (leaf 123709890961569)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 135805324288227) (leaf 127008828350631)) (.fork (leaf 136905372803303) (leaf 132506789404873))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 132507057823917))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (leaf 141303419363561))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4588017)))) (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (.fork (leaf 134706483601589) (leaf 136905641074869)) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 140204310323415)) (.fork (leaf 140204310192311) (leaf 136905775456441)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 140204578857083) (leaf 140204578791547))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (leaf 140204578889967))) (.fork (.fork (leaf 140204578824415) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140203773386943)))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 100617058443311))) (.fork (.fork (leaf 138000454344751) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 11677319179))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12885426187))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 10200743955) (leaf 11677319187)) (.fork (leaf 12214255635) (leaf 12885426195))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 0 22 0 (by decide))⟩,⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16912449555)) (.fork (leaf 16912638076) (leaf 138548666662936))) (.fork (.fork (leaf 11678277678) (leaf 12885426211)) (.fork (leaf 13825761358) (leaf 16107044899)))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (leaf 109962437656616))))) :=
  ⟨⟨⟨⟨(jointC h 8 0 55 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 109963242962996))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 12885450816) (leaf 113262583201856))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13826023502))) (.fork (.fork (leaf 16107044931) (leaf 16643981379)) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 136353804124246))) (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976)))) (.fork (.fork (.fork (leaf 2236427) (leaf 2433035)) (.fork (leaf 2629643) (leaf 3285131))) (.fork (.fork (leaf 3514507) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3940491))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 19932512272) (leaf 32280543248))) (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2433043) (leaf 2629651)))) (.fork (.fork (.fork (leaf 3678227) (leaf 4071443)) (.fork (leaf 2236451) (leaf 2433059))) (.fork (.fork (leaf 2629667) (leaf 3481763)) (.fork (leaf 3678243) (leaf 3678371))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩,⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 31 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322096168))) (.fork (.fork (leaf 18858967080) (leaf 20335362088)) (.fork (leaf 30133256232) (leaf 33354481704)))) (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 28925394996) (leaf 32280838196))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 22080307254))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 33891549248) (leaf 2236483))) (.fork (.fork (leaf 2433091) (leaf 2629699)) (.fork (leaf 3678275) (leaf 3678403))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (leaf 28522905672)))) (.fork (.fork (.fork (leaf 30133518408) (leaf 33354743880)) (.fork (leaf 18322407502) (leaf 18859278414))) (.fork (.fork (leaf 19933020238) (leaf 29328261198)) (.fork (leaf 30133567566) (leaf 31609962574))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 30133616724)) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (.fork (leaf 21543698518) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 19933298800))) (.fork (.fork (leaf 21543911536) (leaf 28523233392)) (.fork (leaf 32281329776) (leaf 18322751608))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859622520) (leaf 19933364344)) (.fork (leaf 21543977080) (leaf 30133911672))) (.fork (.fork (leaf 33355137144) (leaf 18322784380)) (.fork (leaf 18859655292) (leaf 19933397116)))) (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 22886187132) (leaf 23020404860))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23959928956) (leaf 25302106236)) (.fork (leaf 26107412604) (leaf 26912718972))) (.fork (.fork (leaf 28523331708) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (.fork (leaf 31610339452) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 49 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 21441483431939) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 57729259741193)))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4374799)) (.fork (leaf 79716807745551) (leaf 79716807745545))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4374801) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 4325653))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 48934106112023) (leaf 4260119)) (.fork (leaf 4325655) (leaf 4342039)))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811)))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (leaf 34636696870935))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342732825) (leaf 35736342700049))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4358439) (leaf 57727112241189)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 34637770711055) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 4292911)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 65424633258023) (leaf 100609542250519))) (.fork (.fork (leaf 100613300412471) (leaf 100609005248535)) (.fork (leaf 100613300346919) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 70926620696633)) (.fork (leaf 35738222026797) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 70922862583869)) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511778662864833232900)) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4342085))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 47833655336967))))) (.fork (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 52232641437767) (leaf 4260167))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4276553) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 44535523156043) (leaf 51132458688581)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 4292943) (leaf 44535523156041))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 53331750412305) (leaf 44535388905489))) (.fork (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440)) (.fork (leaf 831958574674898568059919368264) (leaf 4292945)))) (.fork (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 50033618231379) (leaf 63228026216531))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (leaf 64327135158293)))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 841863304062557166928214392852)) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 4227413) (leaf 65426780905495)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 4391255) (leaf 48934106603593))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 51133398278171) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (.fork (leaf 51133398294605) (leaf 52232909938767)) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 66527500755017)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66527500509225) (leaf 59930564993069)) (.fork (leaf 59930162339885) (leaf 4334095)))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 64329148555347)) (.fork (leaf 65428660183123) (leaf 66528306159701))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004))))) (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 66528440377431)) (.fork (leaf 66528440279127) (leaf 66528440148023))) (.fork (.fork (leaf 70927023808631) (leaf 70926621139061)) (.fork (leaf 70926621122665) (leaf 70926621024345)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 137996964552795)) (.fork (leaf 4268551) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (.fork (leaf 950815326183454880137059500096) (leaf 950815326183454880137596502112)) (.fork (leaf 4227457) (leaf 4292993))) (.fork (.fork (leaf 4358529) (leaf 4391297)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 114912455172233)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 4456847))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4538767)) (.fork (leaf 4571535) (leaf 88520417992841))) (.fork (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 123709085196433))) (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 1005262323854377006304043515926)) (.fork (leaf 4522391) (leaf 87421711769627))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 88521357615255)) (.fork (leaf 88521357615247) (leaf 105014032031887))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 141302345244833)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007)) (.fork (leaf 4456871) (leaf 4555175)))) (.fork (.fork (.fork (leaf 4571559) (leaf 128104447402149)) (.fork (leaf 128105521160359) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4473257))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 105015105872015) (leaf 105015105871919)) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514))) (.fork (.fork (leaf 101717107974323) (leaf 4571571)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (leaf 1084509830362490931464203714710)))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (leaf 141303955857593))) (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551866543) (leaf 140200551833775))) (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (leaf 4538821))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4473289) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 131406606491851) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 119311441764563) (leaf 123709890961621)) (.fork (leaf 135804250415315) (leaf 135804250415303)))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 123709622509769) (leaf 136904298930391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184))) (.fork (.fork (leaf 4473305) (leaf 122610379350171)) (.fork (leaf 121510733373595) (leaf 122610245001371)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 123709890928845) (leaf 123709890863261)) (.fork (leaf 1178595087880760525202285363292) (leaf 4489693))))) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 141304358772959) (leaf 123709890961569)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 135805324288227) (leaf 127008828350631)) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 132507057823917))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (leaf 141303419363561))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4588017)))) (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (.fork (leaf 134706483601589) (leaf 136905641074869)) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 140204310323415)) (.fork (leaf 140204310192311) (leaf 136905775456441)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 140204578857083) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (leaf 140204578889967))) (.fork (.fork (leaf 140204578824415) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140203773386943)))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 100617058443311))) (.fork (.fork (leaf 138000454344751) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 11677319179))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12885426187))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 10200743955) (leaf 11677319187)) (.fork (leaf 12214255635) (leaf 12885426195))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16912449555)) (.fork (leaf 16912638076) (leaf 138548666662936))) (.fork (.fork (leaf 11678277678) (leaf 12885426211)) (.fork (leaf 13825761358) (leaf 16107044899)))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (leaf 109962437656616))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 12885450816) (leaf 113262583201856))))) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13826023502))) (.fork (.fork (leaf 16107044931) (leaf 16643981379)) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 136353804124246))) (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976)))) (.fork (.fork (.fork (leaf 2236427) (leaf 2433035)) (.fork (leaf 2629643) (leaf 3285131))) (.fork (.fork (leaf 3514507) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3940491))))) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 19932512272) (leaf 32280543248))) (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2433043) (leaf 2629651)))) (.fork (.fork (.fork (leaf 3678227) (leaf 4071443)) (.fork (leaf 2236451) (leaf 2433059))) (.fork (.fork (leaf 2629667) (leaf 3481763)) (.fork (leaf 3678243) (leaf 3678371)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322096168))) (.fork (.fork (leaf 18858967080) (leaf 20335362088)) (.fork (leaf 30133256232) (leaf 33354481704)))) (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 28925394996) (leaf 32280838196))))) (.fork (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 22080307254))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 33891549248) (leaf 2236483))) (.fork (.fork (leaf 2433091) (leaf 2629699)) (.fork (leaf 3678275) (leaf 3678403))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (leaf 28522905672)))) (.fork (.fork (.fork (leaf 30133518408) (leaf 33354743880)) (.fork (leaf 18322407502) (leaf 18859278414))) (.fork (.fork (leaf 19933020238) (leaf 29328261198)) (.fork (leaf 30133567566) (leaf 31609962574))))) (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 30133616724)) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (.fork (leaf 21543698518) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 19933298800))) (.fork (.fork (leaf 21543911536) (leaf 28523233392)) (.fork (leaf 32281329776) (leaf 18322751608)))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859622520) (leaf 19933364344)) (.fork (leaf 21543977080) (leaf 30133911672))) (.fork (.fork (leaf 33355137144) (leaf 18322784380)) (.fork (leaf 18859655292) (leaf 19933397116)))) (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 22886187132) (leaf 23020404860))))) (.fork (.fork (.fork (.fork (leaf 23959928956) (leaf 25302106236)) (.fork (leaf 26107412604) (leaf 26912718972))) (.fork (.fork (leaf 28523331708) (leaf 28925984892)) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (.fork (leaf 31610339452) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,26611551472501694385986224773140484,186104251986542214890497141950568992773,186104251986539797038821883895200616455,180786690887054981592196098807461842953,22717804197570936019325552790081547,43567507215594198805125342282715149,42512821916204311943080085215842318,180786690887057399296261375476134842386,32886730854116157514563312765433374896712696565783,2177945403340812686520137377560824216293401,22068687851214777970012097658523678,204715716399240931661029344854877540384,43567269502090665129625028923592738,31235564463070449511865100141695011,186104251986542214742670987781759832101,4753999269073820604872522731559,180786691055417244786286724495748370473,3169205089899514502266808700970,34400878286054996355003299541553197,143085244462,147387617334,3288099320137791868688260272189,3288099321908733349556975439934,304677643984648196863725632,2341300881777161219535163002824500014649409,39674790119581311752153971198857285,25962752021863400093065534578921545,200727545010068634460472869235045371982,180786690887016294932716542378822078543,265862232723678548598829126245079846997,3169205088866370713557492830298,2177964678688214697677821434983189379027035,43162096766047774152942870219264098,43242750948432238402841872903016551,180786690857339584946068513693184036968,33207904783999414308972,329669314608361220000863092695000158317,285804709538530755002259443106014761071,4199373111202938668743448072304,1505441481507866366797620023427,38944762048520955705410162441326727,32454242362093741088905258800255116,2911758290802637286683556647053,754363580306989335672810803021516055676202065160179855,40242836246231324739646833957539984,285803329829589708179498160130666991761,38944752137747086612768778280243347,148459851924,36348465030176330186136438178844824,754354809512866131716417206616317990087034840102604957,2341300881777161219535163002771723456516261,149533593766,25962752089563983807211123655053482,7405832655303098032860190200639126858159774909499028279468,22068687848796335998934887491473583,41657524977320113908159717963498964063937754140851,3961659608259324773984574607542,285803329997958016003047179914728378551,42594189297145527381072347183255737,34401314102605517420796239815282876,32778869862935596765154592614650045,329669314529129430118844100839923421376,370210443416458358808805038768969879745,329669314529127012267078770800868200642,44542568424457712653901311507501252,329669314529127007691781828566540882117,38133366589275718217158620500136140,32941129103497330688016873319960781,4555904682500627811459051950288,40242826342711010456606833787801811,4199313873395037688543783948502,364893531433318695317189810527848501465,38944762048520955687408959950426331,291121621541477460303176515840265359582,4476666848432088471460024291551,297766625646085427020323639033352065248,24502874109260193320881697697501410,24502874215648174456366869068976355,754359194017756354329787078464950736952285780021285096,200734117808355358642840545602935656684,24015571422417713554258430401974511,329669314667782341886543331485206188273,1481004570367263352856031381048371540398323,265862475865002157194043504385235357945,180786690877146625427060612515202601210,180786690887057403723516010550748516607,289791419692923541869961864077247123713,362235075679462368285721379428263399683,42837340469862738669863241236418827,364228917673139742095077090018683916559,366887373664709573840884704139244605712,45110475893359959425771834543509780,45434994447018386152554990564086037,138791063830,41944676733798531495709248820711704,41944914447302065171209562179834137,139865526554,42269195287456958222492404841287963,145240330524,145238626589,145238757662,359576619450179031825574582286727123231,359576619687892536539913765307702710560,146312368417,44218049870799285927118155486925090,140937826595,140938350884,140939399461,42593713841115384949275560861864230,142012092711,42918232394773811676058716882440488,143085310249,143087145258,143086883115,143085048108,143086752045,144158789934,144158724400,144159576369,147385389362,147384996147,147386044724,147386569013,147385913654,147384340791,148457951544,148461097273,367551987424888527062997424648409190714,44867086978116139380684467528077627,149531627836,149533397309,370210443654171863523144221789945467198,150606156095,150607008064,150605435201,150605369667,150606549316,372868899408028190554612652889530569029,372868899645741695268951835910506156358,41945350216704183943947613135671623,43567942984996317577863393238552904,42837994143311386508185462827782473,43162037289307330768059620097659210,167501226254634700615339458422335738187,45515668438861625791706024665813324,167498630502384936122017563281205629261,19148456740462739700920826275926350,1505413674000315851896185262415,34401264526974030852492955592593744,25963197756440607443559670334099793,27422946894268903300566948704784722,2363088258262086410022587359308556619288915,26286993318058866233089087030530388,26936753373896771997326899487871317,37159692081219635016118158491750742,2931508511770125558515583160663,26936753365434291260024493385879896,37159692081219339868212979138924889,32291636424574613711617968346075482,3169281252668908119266956415323,3169281252668872081673844429148,4437086614293784211702045217117,4437010451524426632295009489246,4437086614293820249297304686943,3723878398533908730527935631712,3723878398533872701730916667745,4952064843050818288247934423394,3723869935610413541557664485731,2674044787859293618926168248676,216680227991626147812073671582868935013,4753961791930654664802058637670,4753999269073784576075503767911,3327718239459457803828834079080,4516285764802221305012859179369,4516285765982939033117443494250,4516285765982939033116906623339,3941850147122770305940413682028,3307908780684068547398021353837,3307889435804919377075756274030,3307908778618033211142551572847,3307908780684086572792720855408,4674761433972263605541853204849,2753282622960706511864854679922,2733473164185317259833700913523,4991683760158784831759117455732,4991683760158820860556136419701,2931567749578026538715247284598,2931509719957967308410813944183,3248480404358026903089242706296,3248480404358026903088705835385,3347527697054273456135469601146,3327718239459457803827758502267,4991683760158820886944415486332,5051104882929962842485103202685,4516285765982939033117445460350,4575714142308998702820923478399,4516266421989107470946063880576,3288099321908679299764377227649,4555904681762703998716461060483,4555904683533645479585176228228,215350837716757361802056450171237142917,4753999269073820613670764810630,4575714142308998702820921643399,4575714142308998702819847901576,4753999269073820613668615754121,4199315081582879438439014732170,4199373110022220940639400628619,4199373111202938668743985861004,3803107770711970567280909095309,3803107770711970549684427035022,280485769175762097949789580204547707279,4714380351523042100809141457296,4833217761362263787724288037265,3684259480983130226464554357138,4437086614293820240499064181139,4437086614293820249297305211284,4437086614293820249295157203349,3169281252668908119269104423318,3307908780684086572791647113623,3307908780684086572792722690456,4555904683533645479586786840985,2931567749577900431328611144091,2931567749578026538715785073052,2931567749578026538715784155549,2931567748397308810611199840670,3248480404358026903089244672415,3248461060364195340917863092640,3248480403177309174984658391457,3248480404357900795702069694882,4476666848432160529054062219683,4476666848432160535651939324324,24014927634359034497631122274652582,36348613611995264012428742509990311,34401432955729768767786889899151784,36348613544294680262278551577203113,4753998063689829875798022033834,329669314667782337311174340452933964203,36348603640773628055414814773612972,4437085405367964597072870511021,305740695368295163999969028906449015214,4555904684271605314527447880111,4199373111055364716153771659696,2931530272877618485211369181617,24015403004544226530929624579445170,38944762048520955777487549300511155,26936109643868155703786464212029876,40891863459700451058748290502496693,92084773527703884863265257419763031349792543216054,36348613619248818930118715507741111,754350425007888804793213765458806858863089866888384952,116933601584033242607104381085009596091044570010041,26611551472501989515868194491077051,354244615838900883189965544579389297093,36997412994932974555177245632369094,12163153856342387330883731875086823016473211623996599570887,265862476172014914599450145013847560648,24015403025096113002293316307947978,34238985495089327314007140776120780,285803330275256584802972368094839116237,108163253709872121097190598311940256327146248868305,2945651667104091047748243394139368204407251,7239232804119049745371730425634590856876680098575943128531986326589917,890303139406834698994697827677537082570347201492260048647411372513,37484418632984506334753979539853794,37321812696675042520708286523019748,2983765290179405879533736452543422752723430,37484250257423127868046414793085415,265863855375867962913309200399693517288,37321812696675042628810070742700522,372203474579307724337596985681841820140,3479275619725248328983523385117586881175982574,329669314667782341886561352488838500847,12163171762660447947238513916862617852124649401321390510577,163707363415856724000925370810305104239307542401524,212690516020761455292052988652118086133,38944762012252443301271329315492342,1341079759840499971006083916684386130050996685400183287,36348613544294975356125141701792249,157122042436485520159703673733862617460938336801274,2700651025758472939899007879572004011414011,3961659608259324773984574411260,2989207810069971162606565849394205813510653,38944762048520955687397962955100670,220665883629064880959728941108368413183]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 177532816711278750959764223629172767281223155018774421269729927787213815445943505123357696307478915472463622377361131320951102018968519915423276376567802606127093938170911974656039601058369047965142602261136741167029819195343322483169060640145875803509191884159270266922796901160837738200931925829005317171586069886196022528411053907220785674676132840285538059928408830225595980324041583255359352968542081991997965966830105417929058367109525361916138441452217673097716982102712536016837779565702323170114490176119735592981271926699176416530006825263564086828067333001626043475842174232646063726622783876639385679440828773939894418653986502578349478376256722102079792141557827565687535453156822079251238804452332234719456383783713500886067665233349301398624793955109679729802488184274586215286135952124684345568918263309975320087456416413948131447532669168622436062607347802448804471533978426275101167799591280610770674235242479209067267290285531625565540712538992198742300698167571751648534547117180789431837380781983421487088737732936843907453634201460804759796484759426031450118297648538715077732507453985504586389207656874917680474303407643708447809119042310898926320459539379174666151709343997685999824021857240855105747901516273618325429731064240673272795596510251822279924716770148296513376637366151599762756443459970714526578506593006030680846883273631217262896391318736531660138953857313935618785846313464206650035954181637720457346692870403609408311881026575796067388464534196991429110143062734415742448748396246700251147285392311301123950195022268493472269992524383336760416508071890118277357586528253690918340554179039453047753009900482881132211315478913311807285637274501037580155485674873883471284600476533057379955546356987361449433183314659899720631373438653463595192162753402493967402861701016743087592946164126061628911174274526328562880892259779014873648300403817208718322726259627957121827853104067340737290212454044837755449646914011195457972000598770807914692607685204701288106123152117956970995040575418738992580328539833947785440682985245256579543691083842687465295620128116105969673888669500802015826179030950933346485207388057409480909078023878589702634720167275656982872688800570491550878897972848529752173888288438790993388519446852761664355145018366567976596171673616516144675267120809468941772266327130124864448375111792000677722748303875043449829972225953498529328767639555530958384801507079634698196142300423797437721921996978778995477683140131582155429134375723392839297697571012995640713544285659639887613266872389306719432271807025461527557238193741283254027016132091800609419355510890529365624832469818067360820604260130863868131399673326573852802135133686225259502031326720325230362854650238027814744544101166481678279526616392750949888735376946442020078102977040333031366919467518039628913785262153140326002187642392979424934907281465083088314067569810860967937051395416265510451796308119951799723390732526093225650726103740164096896378505093892872031399155188541800652559187738361540358542063573470344518408599601574183534951535996700937177877770042013356005460338487731873966943664022901801861128446596171700127724576675873577021318336984698677560939093586886281088265011887182685476296284599735561458523549046526287390797183943562522744577686290800976108509880038082776464417889820533028494722920882118533665899469010522332747497227069517012605092039110349849968575952343051233976314553134985642316861477243847576033919263939575820150513493551731640372072361213975102842531241089351057033261621092950462523927134531973754924722802742525805545231718443082848249776640013574304006362985474231235933956370800036707985492073403020193721022570065473780154593353722685434689177549400020562170925848166457332471033248910863225178621911260676549740354415752466192127277135159309428465506734066560661859840004043455195113102014053757613733172721385809760838456670702529474846272950710742159808855627513844371595314269240351073672544956942950730574269137738437741434271156662020421490870859094618325800281846716649898963589777994589842425611801182640320432595572220036713090143796099867444584309590620546412558030865997301455760782030776654539531339328909581864609321700611864064807694011882966025818038252434733050410776914371612526088638099888661969823730262)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [106066052055253374378616006709090222466923001871917217854329344,36348613544293942338457013966606850,36348613619248818930129712503493125,3054542024518791347591533774021105310110216,1341079759528382104999911124498852189135359725388960269,92084728773755022908915212091900692158203463340561,92084862550995648721897836726678556756870822760978,92084773446030799646838260720298616123962456674836,4575714142308998702786828014101,38944762048524497642419495325667863,26611551471292768566371595600466457,41378651200962698327502338215842332,26611383109028836191610010159288863,40891873370475058129241213127889441,3054542023950636290681429926095602449256995,32453885830526723783090145503744557,37159860451945310204367207345001007,754358464738950224799869058136356795891125082052760113,3005541365629554977841714969202030754533939,40891863459698680045196625290433078,36348613619248819002193903611187771,34401264547527393225536329593557564,180786690887019922300633359198328099390,36348613619248819020208301852234303,36348613619248819020188510105637440,196210475538831934647383962920441103879534943507014,146163366906824522890964740118290656194880959713863,37321971167507623768772758745551432,2931567749430452586125570871882,24844402314567239460694775577849491463799181900,38944762048520955777469957113123407,38944762048520955777467757552996944,24015571422418008684149211246236241,36348613544294680244259755021210194,2901980534962489597410538748409165874565715,36348613544294532688325962169225813,4199393671353677495840956224089,1742442458414731581779862038066639269794400,108163253709872121097190618865302575331717933470305,2931567749430542671314674815586,2931530272730134617810258924133,6179746449874856637831666098589994797168032443488852841064,180786690877146625427060645501893612137,180786690877146625427060665297129738858,40891873363221060201438896029602412,40242836246231619401088478442164847,2931567750906282192812317610608,3248480404210543035688134414961,180786690857339584945564070951157764722,36348613611995263976402144514282100,297767842768939518887317081417414251125,22068687851214777970012093631697526,113561277047,200727545010072261828227523482348884601,3248480403915305045320213467771,40891873370475057840984440107078268,329669314529122175530854708355058373246,329669314667782341886561350289278374527,200732819238771281090624943554426344072,26611393006504373730557868005102217,38944762012252443247225932884710026,3248480404358008888690196353676,88431287059663199562113333663126607758584455467661,6179674604279636614940588084365065518103939430009209229967,156864157617870762744337563727712850576,26611551472501694385977413647635092,22149421359698622022599799208153749,1030085803425866628615685378712,11683460271360928952060639893885595,2337505251030925999026462626462,26449272401930184010181749831209631,289791500574969112473386972039515607712,180791640716103037802978328794078909090,34238985495088146722386423364817571,1742442458415038590909604812374814252602021,269408099157023010857464874322448136472502234062623401,3836087548218650282393803440915119821295817387,28867913632688955832885666729829324611443595776685,25962128096455789640779783964758705,186104251986539796595883853344057594549,289786957275600186021736869247859724984,37484418636611283793597867063972537,200727545634048443732645679314963468987,181245383063859461870383145730450198027520330601152,40891873363221060201438898713957057,36997502145959059028320866741260996,186112365584253710502917707556035236551,3169205089899388377286107468492,180786690857339584946068513695331816141,5877887139399834095167569058277640282284994991622369881217373697217236,904032306555553959089378854991524403604803207920095961,2700651025758472939898859693068292361458395,24014917728420868575359661779751644,186112365584253715520954559344517845726,1644360053833817841928238240636792017687263,186112365584253710650491660146248520418,24016086405474498940258565040116454,24015403015424706445376282910921448,4437078158896686718790319641325,17129019533612868512352350321603858049596658415,2700651024622568841397317967286723029668592,24014927634359181999515119844037363,1524632498866206437547954952149249011487477,25962752021862366931282223063634679,186112365584253710650653809523506582267,24015571422416532836517127920325374,11240925983341441521007394059237973753093755648,168093117060717443690197038956795666505882535039745,1377018814961397298710094143140114729438555031939945219,34401432907372293315395946845311750,196739779833647096794409754901029819149,4437085412451604391172205089551,329669314667782341886993695853505942289,25963197680277837977869680838185747,30505942512518736502702754286441237,329669314667782341887047811617607127830,269408099157033899893044085076450046244453651451056920,186112365584253710650473645747202167579,2700651025758472939898860269590617316037404,26936099727048771907200412662764318,36348613611995264102518327780741919,24015403004542750683297541253534497,329669314667782337606862684192157209378,4437086614293820233901189403427,1524632498866206397653403066996072831914790,354245183993957794326849152608494523176,180789044280397931634582743388680098602,57868744179562830861597193530148325863003932300853175597429772981887111980,27098200556015585089220392424805166,112497825749082582939114514309575551379641922108550738769089330,1377018815095212671564847581162046186099149934054970163,3307908780684068547398826660666,289791500574969112473224703885473125181,6253336173601333798580968969486533119197025778808425124670,87584989746502358205011343222704276196696526397458633279673153,3054544022498634303661103000930409452016451,359053624936848659371365190,25962128092829455029901055595909961,2703702151933648721566110946122,1393964077189935845054017558618799544210255,766339856143179670603898267146581662497767280659141460,40242836246227044608562604036068181,24015403004542750683273349849846614,181237622399093168855743941990355930557599825957720,167502038204720104756529083238304879450,25962752021862366931282220647486300,24015403000915973224453653729416029,186112365584253710208076093336469902175,196739779833645886687998519554443842401,2931567749135250637747737105250,163706025371166080703984609698564168187927975170917,329669314529127012267511177946068423527,329669314608361220001169399044191556456,22068687851210498055109441380160361,1481023850745009971775362352316112852751210,181246185890695916327689641719604732126376664404848,38944762012252443247195142530569074,181245383063859461870531700954049100557894309811060,40891873363218994166107038874833781,35537218121318102842192608975623031,396258745804447006292667968722012533611632607879777255232276740675461762519930,36348603698803543262561294213354363,2931588303825807262225699214204,24015403025095965428340726094664574,40242836246231619959596413208761216,22124778550444591446594294754788921208657580929,22124778550444591446594293426587290517248578436,36348613544294975410161736666747782,26286993318060046896767398479762311,92083792115220801366359102228858259138560774771593,180786690877146625427060645504041390986,35537218121317955178168026751800204,181245115454917081531403911285460973971655598969742,5308422302316066243667432838031,87588030217655070753096994788083910013857191719993383797265298,40891873363218994328232227413595029,24015403025095670316473141196264343,36348613544294975410161705796277144,24014927624687332720740317417149338,116933333969600480352173641170382078465030152786843,180786690877146625574670626888589120413,329669314667782341886867665433489052574,40242836246230291289558373325345695,3169272790188170816862733472673,196734181581587359190634474882099352482,329669314529127012267511116365095768996,119857585710319015125355296985217002404918193132453,38944762048523317050800976669184935,2700651025758472944737219338763801766400937,2700651024622628283070057119235482987172778,2700650360657697179471860376453654129316780,5051103672675887553964964516783,329669233399483760924209034749625668529,4753998062509238274873430643634,14274088619335996136739944808491782799710491573,8337745602109650680704092812631174513895288694544621736886,24015571384941455868053897580417976,265862475835275876673440246468148990906,26611551471292030678585444024488891,24015403025097441221909818387502013,22554891260597162133749832310002623,354244615838900884223001227105633670080,5797046794722860128326353770939874973328542862633225148048680883327937,38944752128075679929761952311546818,4753998060147964961446329062340,4753998063689829862592607720391,923208409739054207138091067146403321348087947163640794291559207884,41378651200962255371417799433360333,24015571384942784033627204668396495,291120890849839107409331929659777684432,35537218121317955232211248051065809,40891863459698680045196625021539282,40891863459698680045163639673099219,110356576607101794592691302802657426512433333408725,4753999269073820598275452965847,351586728002387962581041538487933834201,37484418617267437644061476641084380,25962128094038380849515685307487197,25962128094038233131441306458690527,5051104882929962807292138591200,13247584645229733846751995899150709707252012010,297767842768886324823232579614715319275,30505942510100884917547477791118316,13248014767462003996386473166297070361550885880,180786690887054981149402183444394677241,36348613619248819020190705639199738,36348613619253541476771960405857275,6969643190789896130707515250134548882876549583213674000202660189410303]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7277670079352051545245062340300665462275780238481792275320237032222827590783546261271882821985454732530442499121907198857099813219910019999595357087562468174952500079859576287615205248656506628735788933749304705064719045863214703856998263633710881793255775128173292884038125647909895970571368676215540107014473535744733229863720617073685169664327164562384585888549731566111924443808684153415990386529460577600496377090058348800847181223150348503435008094529565652702119405259545528802776304630587769581908287451405851594572279825956182343741106024226983610326940736723946239767119176104024976509805101749136715693981124181622806894891692117370874160164042963148821179924281712341305635102991027921395489760765327385434668036484410923334612152775850516316223291804268994469883339115838169909947057824768170993589743107357565041215125015565536232286519092828807016701810602339817743446790181233420947203868336263119501772520975874195184535813792302436621615522925843212779811741463472383465175258083147450918495364715608770804932970951973641526074693534014928072078743869547468499141067123840606403969089562689894232959115327093518710214851696586664316018118583587879270849983875530995244302632207975308011575683309255871477615266774713521100873126265690845894926409720261116666224141700199986396939713091800474585022738518196370378128345936685872910936886580517242777437301213570678264432044909383260389993978039995433533438999518408935549574861604921134943377932812449319960846407586037130530943671246305917899746917780192502588971468164635910407608493155381053595068906305100009748385409576019439289450340393219548452047573792980999920876172281082597145308657680359629600649001402880918206047203739021302590717996457470390101038455604776726781792941171500378087025128588457565576019943215977787424472094512356156214575836949868672075424473119254163744842069051390642120377043970235511978693225597464451173869696891655782347287232857465167322354520660037920567521044819757969268660510574654192213044329580885072314967330249835179605087982538395456594594626291502153301871170410514925982824440313180957371903201163949692903097210861332361608951031598556817570576214607017762467075655578743829851436620345757591630961674599986311226133789971018572414157819836308244048129419232360093153590966584523208338204391612130611287455318864772449154934641053162515273099847123119371628090022158360395166949753804499609721127154523681129981934035238753278262033572921269727342910754072291882272848548474110916656946160104911577301090643153147312271456399937106338438884038769968324802263311941416339402202194086855333135114592055809534392594328259488481415422909220014696734498848445872882441881849586396768760874796855603077402043675132408729000124053680504120758405094080898279264341558948580114049508919227153210981248139730812468256088163140070091134559220156921143274011033796557000377145978033774846246798719844875978384749016700132985059960079851512645144923228151342663445554690940580873154436148996780928628163975031729800718921670707457944467624048156673056712114891360910556416772053416691893006192111385975640776906968678507322207619555084355512605567025318668511587986265725385295357780553002662816438374702375266049099659575351510962415939891457752999360934254321903479148999940631131529583534620176868179824310389213099736046219515198221113097619679198675949866438227579517778595020786742683185710474335920316906260873237355459300726062906521364271025455212076573571560318833410460340254764372725975114405716633280432029953792447998255917175166491374287549670834875820101310546765818839731132957321512192387556987220752311408809235792843470265235589376430465160817506894217188376363905365990825444892820856351914481058142115569847398357095377966835077757244128214634896632498889193767476627818715140114930812635213720574837408813)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [13247590109026603431564171409654445969493824524,3005541365061370193444083448037838409307151,2967431736566874059434691923898569961903121,4536115777825355249546074100755,27422946905149826026989548906583061,37159692092101738334143883918808086,19148456740462739592814643741037591,1426203646406363384273394832408,21905774902143333542426947486848026,22554891247294107817265478655644700,22392612161006119100650665973748765,23853123972658047252902510973785119,36672854840491326993900825301062688,4199325962653197797241613718563,4437086614293694133112160031780,24016086405474351366305971874010149,3169281252668745956693143196710,186112365584253710650491660146248913959,186112365584253710650491660145711649832,186112365584253705927692809721606313001,186112365584253710650437616950720074794,4991682551232965217132359685163,36348613619248818930112118437975084,32453915507237153225034192329905197,5229169955971864506967905408046,5556111869978225804651614344239,4753998063689829893392087127089,4991682551232749028954397742130,5051103673118555368540612793396,22068687852418981315028874801878069,24502874146737336648951355551454262,2931508511032147689380639904823,40242766921589124632237455900677176,24015403025097441167866622859056186,184769669206811952199750694872654386235,24015571384942783979584009139950652,4437085410090421160731156124734,40242826342711010330503845198173247,265863855375866753692341680591165985856,20445897057251189820467763135779905,20446610168748161147707222080230466,92084773527703884619599043608176150817565013054531,92084862730672714473234492934260305258058386117700,22124778550444591377269651226605962137548788806,22124647882680307497095562130999490022926095431,180786690877146625427060645501893743688,1742442458415038590910637794005344580047945,754354810092729078972239756392219911877909099294102602,14274088619335996136739946431877354068587582542,13471261792859105785240637401434445707944924239,1484759992229295328476936901707767183290977016246441040,163706025371154781616953599482190788302644208735313,108679582447123376342126199002891804107866156623992395073492050,163706025333054456176746963439358066351512062792787,32886730854128785505061630166314469766647735489620,32886730854130114733037608041558843518106111939670,112692709998329668448637718838053950148885878452369658799985751,904032306555553959089378686600246694100966922827076696,40288301559726196495453,27422946905149825990960751887619166,1372169386949346168217570119713749303432288,36175689439178211602841282443130644327879866946657,1676260545301552901382665167231589933876855180138910818,862311481966456641026256861575338835238032302225819112693119128676,707647313808942886758588106803519180170626963419207819733783549029,26611363294734209913816903898600552,13247584645229734153762334567582469939475354737,981873342138933371906910622617085846730924689570501746,329669314529129429675545782333893776503,2341300881452642676757216262563222372422776,1252389994361004062564640208081472282793090,47371851284030664316038,30506011840789337598651277476893832,890303139406834701552771751472047923181427151014498729300128601228,36348465030176330114072247071151248,329669314529127011234061102679575762066,25962752021863399894898354881598611,24015571384942783979584009139688596,304684875919159957823820951,1524632498866206437545889078891999907812506,1595443884667469875740343712919556918285571347485660318,22123727756501697594951416270574621084828963999,304680743416115494377624736,304674839449082445487805601,304684875630925183625598114,304682514663882919195841699,304682514663746579753997476,304682514663869725056308389,304682514447547409361147046,304684876135253575100404903,304684875630788844183753896,304684875630911989486064809,304682514447670554663457962,37159692092101738279995128829875373,4714380351523042100796253967535,36672854840491326993900825030857905,304678972456486086734386354,304683104599356929200231603,22123733203014302838767016481433842769497298100,17841968310929617843360738850124920045288559797,2177974650575431425949696433935590112105654,2177974647330245900247975314054124210230459,3005541365629554954867992271770982812095676,2700651025515084031903576546831313643377853,22123733201019568329995845904239091093313295550,22123733203014302838805702550887771830382630079,2482867651337176664621304879841842878092481,12132977521493746355425041868187851863735145666,92084773527703884619529689950133077192996951594180,181237622399093168855743940781430110942978704315590,2700651025515083994427171791086146845807815,2613538739826821623515131243633750286144714,2700650360901086094715385201532068266644683,329668746621658110020739245842059760844,2177945402042579981707936028535229224817870,3054542026466140383046218087987725807260880,38944762048520955777494148786427089,99393352226359819826099106269130049815196421330131,329669233399488596627505512079257244884,12163225703032797015808861617732748542942081257566648046806,4516285765540217175348414256344,40242836246231324289218684319470809,24015403004543193477223899436586203,2700650360008570969491268022784478535914718,116933333969616434252208668891460359412122296521956,108527736975048739415676055860326096400246722630887,7847263242607742227210763747446380634049648053007063192812,22123727756501697594921192681857994428166575342,414697683799025765071448808979909597653147243314973211870669935860,1287202231928277182200142455520274339261030427176408311,22123733201019568329936608095851713336457958649,22123733201019568329966831241342079065825613050,36348465030176330060011458282919164,38944762048520955777467745472910589,2700650360008570948939381839642366060172542,297766625527204496146905902017716163839,10986125387133502929497466014357589055571282667445030491396,343611846874858987872655140025574593799,1486422505706690099261426591667148027958536,32454083870705731396463146419361034,329669314667782341738987399898625217803,4242378709490616855772264560550228080523715199511872771344,12489789430711962799656231320908608325621650706,204715715834702798374653448307358864659,19180029382984576428919929237935317034586248468,22123733201019568329975294165305642397343290645,2700648366815703502100707351843498396882202,1486468365370321746775119955514709009077533,186112365673419248715227056313089660190,2945651666941831762453007500557840111506719,20447105414891166189249900288087329,11062487347334487942603347811156493484757685538,26611551472500808888218682208195876,4922357907851473458932661785895,45434915210391619867114362443502889,167500578049527070769899166919892047146,20447006362761438534693826219873579,20447006377269433813784914374825260,20447006377269433921871305431717165,167500983806663910856501515074179339566,20447006383314800871693001177830703,20447006368806953184568901208773936,167500578049519816181963811017108919601,1370957236920567391484672589427423880770380828542113074,11230881684853287967595268674752405581237239163444929860915,1370957237054382751711597798307469018393708814160762164,167501876242591202540990276461815797045,196739779833645886687998519554444137787,181453658516003892809472141470023652669,38944762012252443229207136328717632,6423180905528466781910222456923230558834922817,40323926242752000407230225827370307,167501876242591195751975963389331903813,6179752428145430637704015772586672594768104383496088458574,92084059582591094503311616784886096016613327803735,227984229629306446351856918054325258493549517418128995539108854488826430723444,167500983747235533644998143027856184694,17971703118293585849656297117527537207591327932187401262053686968690772102476491494776,1481023850745009956058883831352976476476793,7258713083013303724675651048650708224424578444205553358202,766335836433770512539970385280456960091512048845460862,136925088326930760595301629074065331584,136924114771264948431251200371893474690,304680891188065929563772292,200602340616972689394713981067160445453431839528326,13756446314666978664721398163673850472077108836582628922760,414701902207551367940373954499741959019755438367488696541899756938,304686056654878271123756428,754352616100586246172508275563965397725168127697261970,2332272363672469058658462878780767832054262186692474670496111115998622,20446332821815833616573721490265504,196735561092470088985931060166139614625,24989711411647997950219589423764900,22123733203014302838805705059644965854881650085,886073374391272427328570684649744656301828423364941223,30506011840787713978833449515783592,19472896056278242406129368826418603,16227710442316818661999646230484397,6277865082086489277332141367618118626396336088953665263025,14767376950851242060328829962458547,20121933163596276451316398278874548,26505038244037629411324948559545402427540708038050593918657091619359135162,1388519558021116735670330629311282448569787,11240925983340792444283577949168801232167441852,1306821215687323471287489265228174368216517,616663085970539781024645696020086623351604823363524048,1897368296233133257916442817192332292902463767396137649541772386438961951343220184,616663085881336800230523203453943750261011377339602398,93181479607737019750407830289265778060395253634530,1350377358653203604282207771896474096932325,11010064628666114657575274181921114015312972505671314544117,318176156160483666244970809785503141639523620651860785406531877941608045611285898547006278437737534095219376663915420944049640959]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 167570385904112507213370682017031108553947995888455801910585917046353956339245644325845704606780374282615712300249462946579403979386258190247827885230645571952710563278968997221481400880698918843880511625863676262862553605390991140058938583314861983714051439807224994265188241539156240505649209597205775534325530123859601140089492022539419638010007273304262996713800426456810921759823576997854030865342656091767249506515879914040347146708022959520483285925159240509416130097417681967732568332447455552112342273866789598609560091756715614011121723832140329857024645390458439929917906930907595218588956999873143039528915735052582614953285051489750926555812840006910689659608128719077300777790768208190081166096328624232169829530591358321050189254229840921759022458353478763430450383531590641119040532069139221724526704824344568489640179188922163992821519470265229211649945880094530215461931614324534808032199976749194552764058043706036362725696633594374128282540826785853081639182792890224483695505779043601527277693290650888540653402403750925137606453543171295476223840009146505748178358869583190929584564609447175750721010902597089883997421529698380533126242505046472788885222652190838299704503895454864438865800382840739939688887999160916134983665912561852171453350353811907190383393485326954845372877968207733744880127822476751228005804664644411874656128948291540418598551709865615633952834439452985291433284535646089325179830947968362996853249398692608331406431670713502594829216120609042385370744646752691631380482023533011907450498904312297107606343039703531765036078051512322606312950772658318637573987090745140825667307052598655671083418925960761572172477079653411785318768669287666022799928331062430912631810515536326448400587651186074538104810834531551728938986095231278069640805099185055457673315591136338685432942706472678799818604507413753484881483834517591727959500373249250592542533393184373112111395299594734265082094165091385111721166019021365436671460788598186825565674217468761564963852244803349299579591155828294975236630773819763101303434193599316730497988606167374999403370598774775843217602721905573340406049558740807853129694983968631873340366093208341236374985567875503914008021859765435161232434172248312163014612328855417218040583318003615777335078731006274905771273263321768119896180261465213924003445692812151165655430762953252332004502232671837808829088962944727493711552521663079565867094380448607748255398912568885783348420197896183463578266036209082085179457077920654149456164375301357481902068614540913015615334236729374523464882186610278255520118810760711202673191756805117059073853585198905799406771571536103789159253509134680537689859938458864671561468290061669678180968847857770057407759511436727467496425951738392478897844401892941018971081388385767480528273695539156128475715665981827463251840085852775204829758903848401977486569545930472400848480337712649281477571540596499374676091675836221685893598525909620881281804046318252757004587695215180690694779274413189510333318176121519436701768181746184122918155271801878837563784853868161489662406546099697792930905553396482753808773775531906763530378009289850618349355882558865743093173115808928484271709117408740330502708303080785197894738516328326327598817768033081951230608640370804886049773870934653995994834348570832687309870032581480153338958250807307471727537405754600677709754693126484501662614251426785920103552917866339067082471307482756227043020088066628080478503205807285155753314383484979261189185134540877426192571135100777888040243575192021543952229026332204463547144202541564676439757053058719431803311687982796050327051260963076271658498987379497912020527491404046610905692200575609954339834859575968596045735219558053798438420463381141112926508648685314843223880794697381869115853247389580931491440357726571671400395390311846937332099815984614821)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4463144892267073285137925789926160090047296138579181573775,5051644133874994990240136027133720056542716850098651010727,1524632498866206397653402886821301411125002,1524632498866206397653107702887325039335179,1889954887098862318732934300030830535858613049800821936633407418547067242565179148,12489789471925170720959584266287791493410461454,50622790796820235344283929992644282106903740035093832879150863,170161630427217908075752695060433868563,1393964076459937462801909159894836071241493,34401264578959464535507890432218904,11419353724994200054297596262703141399671740187,2314090256692977129303923101033107485497118,186112365584253715520990592539583321887,890309567159038687240162964265779403669930346523984047930183423784,12187158904180390562352179928714469308978790740460582639404,2613538739583165305968680487129612498114349,2613538739826821623514983831916300311336750,2991094064390740015298436863793,319035409542134692260915478464971937586,1372146788937464210956123212732578598000442,6277856086541904264317616667555756181272588793124410136383,17201266103293869729780190409168705,15543241092692931429687596242986101523334292594637409278110360241017132356232361908069,180786690877146625427060612514128762726,421300394004132959556646948693730134955823149790347952407763752827,15543241092692931429674428189059821584252092877603051858991967313895080130568796608385,3248592836820578433420333684610,16020945858659434537150199996913021187157581591853908080145109910344304494282881449421274391615390,167502281940282740307040774346160084895,1111044642116630209850933143141327451270513685753885847910278430272237941021626161956155803413305463707596,60190521599519362797018014322852376176300429491289971342146293499903219683,278120134174188391524104587142239096538417261478316844890417882470443462755509653843034833193415940916328421413271376103002411799633975756501702059957684282144612050021563188221951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4798774644308810490507244748786886556558556305520041138854584328522964371108661198797339793036902846907971517205596365991290398412537064234462751217623396556943375252205922054431047255771174373061482289839740883494891646283721859044063437817968548070495915966415092311936759759902890937179312161155348539056709588873787225019943378081450350764738534243912558678823358599724306510587556021105583264115890062577096425188754217911713824420767626884766439826168426934283226214988786771215638003074499073706734217737260474365358504838191351777167102581600055018324787851998898324240853495586603306416563037319637701219460870503022008880957117920051414071282641353251310275932195999600700538138963448085559682004267389462440177455400219090537348207245824097650061132038654949314928291659758249264290797989608478271428912781749039583533646116357501825685919128494673470208955844804203684622886002872704938466521163439979848212284928218874892814419486365831554465791907548066111090035267198710148138932573782394692104285512589313326256743861661244556704399072179064420911361478391675731117406916877795581346608964266188148930917168247852179427097819704086289987550296895857528052169601407170833263738271073115016050081166895903197207526411546986382625878052056797021013173305740190119758648501075049149760185791250178039751120353520417572326726515982999521780288148118705059157469123956881443630949587288178009625856321341142554470075215146317887013275766516071075946670207745775104678718967884751574132446589525872315709985875078838788219854380282728512458462524200654298181561412801783872371622678751033686391027479678015682027048526888393119923591581475780834094638317206356547061895652783894543612130478267926390805078472714557270644632301750851657395528716941249130698323765743157883174005244339086021694061791553286159252606856281508911680312799661908374321186861846066842328044800279809494346937971535558360463173800522192417224345599440717310568823003600556884492434321528199286113031512200960784897172594711837934918870580596877486947247008981917920787982662776293979730508475495445228945755838748148642605464047326475618155474353865921816645458454678570479515460434111060690936568638636751964812156638755424448663628997915299627781964095211731271277248854687148314755025054246378100442034742745446257712976216364310021212025060394797217924357888588045347793364697947271986064651082249572979223289540810042372459409824366013570605445159492125635772309571717494842750541684140120207216981079058660727775790778613636339788041587787785799865459217657602390062412782284776475368575067075440819313039418137782453683090950406073968465425085679624350508921960528658257713607917594572596330504264357216735801237675978206918230652924267621229470022663611665891607534218049695871389137607003785511855562542114985193136424241075702859053811602821145682344260201368698290820250392214753042056881062135627775995155762918586827966937082103462367036)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [290171714524713998687180864,36348603708474949729382141777057860,22123727756501697594951418779331815109327984709,167500091311250207468509961512334661704,186112365584253710207769802377219283037,170161630427238462323443337780902893733,2297891166231496493352251136380,126832725662311367756448898268562859043912548383177203435750793376560637633314290663528846,890303139406885585193777064188048102672563001124111070247544854927,108679582447129588036349739280118523835557317691977576303991185,181237622382757621401475855042479195401095513250194,297767842768886324675622598228019943827,20446451717255293473909913005103508,3723878398533656491556548155797,36348603679460730148707435671460246,310731128330676405767248279,36348544258338844324355649970379160,310731128330676405766986137,1889954889749159928507341418673956124886607395042312252676429347497397223002577314,108163253709872122476632163653090489304813134191011,108163253709872121097180694791625973284947055876517,329669233399488597660252964229349906854,1484768762577240275642494071526380411887058966063520167,289791500822561956476607513468725762472,285803573664171828623017455461854550441,737272420853082471755437874811223086321358384802514866785138153900,11062215080894223042062364382381498169832282548,108158838004405206058194701236452013746215081580988,1388517564747208818372521148922466369575360,6253336172870672166554119499419330143194882737910092929480,886037200932087470627067284081863777612779006279653834,1747857731566342028476155679771333687876050,40891863459698680045196625021934036,1677079001518416738743609779890046857157077,3479275619725654016804185228305548730739825110,5782635116757096919,41378651200962255371417797554313688,41378651200961074779814674208365018,25962128094038233149460105430833627,51428197159743677436087449944251409178172888558225631930128860,108163253709872121097180705671958349816611776010719,48212383706482122600073030896266827201317771698023652846049766,1742442458415276322546730273846432054680040,304676168137035910117038570,170161630466852544761167127295084993003,1393964077190173571861491264515193734306284,15482510456827437148117265344194545041056786961600112085502407145490689256008785697262,1388519559319369191909029589909790708341233,1388519559319369223341100521561382607657459,291121621541477460303176515840268507637,281815158995067740429303232237825071608,412556142752490656101648658494887934988908884730406648959611481269044034050553,167497332071614554076065851949775329787,20446659697233164352715830428441085,17841968310930997047213787163713748458376010238,17841968310929374325681595728724213005604624895]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 113301638451024572415608429529142764799587634343780359807408725226750812772394764006394447017764693906940984385549267097274559717321092931580980482385949523230252320974836424406279726785852279110325198417048669976104300366079925563984801330032537816543298905427321022257703411774332206815252410563667754843461577579782955027166076076219564580037432602535817618851642333180627063346293001889560110772224112201267622281694077068148435628846834876284673838897530527015713920145569919388288386326560328724093464307751698762983125256514320505731342091310835249762952339298494803252490313081024699744839934527911350987291092711679681508188004906171088089220397848024254234882999985855854987349826687456637610710096647327189320084389399737157587508206746961461041090214940779156216783410753711097628123185465004476397798399021684459220220754944991581658732364908031505936171759071077903436301651021550851663997564908803934719281675285149769101200657326149200803746091907936007882830919210654256726111887768248070011166527392581656697127993109037312704304762098756019928877040973619112479199282647074210721724036970629012714122103285047278299831255845559106363441644027620878889453399286323696064933910051629307875164931998693600815749414869566401201996417734099365770622327705486044355727539103604651099834335477872553220456411376637922656197502961608061594274880898490767685332940531813255390413621299336553465745399140499605057669193837101566249563914803590266730759434666967530637836778214240721217677222718060223468511572200080567517065557226843973076787476553803093798925050573339832358082229386336283473921535694007209444645532066797008398078297488587630848535545301755218397746632472347952041453971613840747552710480563451330339041008051548166258177917256664637678718425811655012909513640046249666866441801783145223194595882722239916464264608336267383964557089783390502604904110447836325129688741160560650050978162674477728097637425611468534759518596684952360564168712485027911371792289595841442464012325152505268941891739634359882350375688913768303445599501065477713964873648287580593860766376369112810722407962726111687107829399976028784496251031698975662779975473488073276410015968611059645344063509103730538178628155849236142477019288535631122009196047339878407777524244554367229549692114661260918224887058838627026791452624224399691558984959716372910311150656627325939792136228826060029751738114979428142188174834930675395679414923122199440375531990654156671880800642778564575619317548413053580054424678112591251248751617586486079770636480288434308391048564966122136524303860824643977415932395514042650232543164887843520570237431005954886123519008534926509893880768402998457254713368519546180744280438347748316052799510642877825564945434280820583479582845747330848244891729457831095278561927878809783365146241707059931055666963910919607431128303210826489777188648091059230501521569945502761768492454465287597533161139349158884413450430592740900216514518064128656422808017361502449533409689804147136257253714530526925315115420)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1372152104875812453021110605523800820292096,34401264525765105032823350836500993,20446659697231835538518614219430402,116933333969616435631798770112363363417966483085827,169497016597655071893666098224668514821,36348613544294532688310568200706566,1132574708316795968929658889488231364565512,5885300754190618096693812373928267786118742336055929838134,7258653220272907628683567266685614369071761443491856620129,231612009443626742693765159170351872884581984045884163265068262641344375265900,87699287088873276147512573420050099049219423246993,886073373097388156661811566509926753325909580106177170,2700651025758472939902402098495965078395542,1393966071924593270586752268627729775500002,70000534793184153801932714074020232719338576638647755982363695754446566920445118618449230980081359611,763346700789876973456313415456461199120372324777597698,1747857736597251198555360511725677142186771,310731128330524672088611609,269853729615853760216432979678230092571,304683694895006758135667488,204715715884220399208198896354941770578,167497332031990796099714466293111102328,304683694895006758133308281,1524632498866206397653107756930520567683969,29141923338275685223720437550979274910028889155343900113935161210213028627790736497542,28162522431633323150707258018631235449340819626459669304068837478380968840,170161630357884802951429507567922191242,28162522431633323150707258018631235452664863300356505269713164910393924492,1075147203273670138477400715845115092607830492084218435777025563923569080945277487669976100458126144281541,131243555087117936825854580473905801537406749479484771705854733722539426663735614217421677734146448383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 336233047813747515303460545802904368152201325571975796204479935799035013754616303844386666778043687735804288091819909766487836700827412247438768376821713384529053812781383055338723539889604193390424849969599832121847258064636147928617220425150904462458744277669790325691205006927500844014933803186799238710698005496537843129066292753614490983664122070489760573400634735975302309411840923289816399725509526660202168699862423079076350815342738271569362117513188174643958929178175732401238419133799942886649129514627707393622340736979250009978213242279870562284121391775002704095724184515217761481010927743960377675203888730131719137094422575224589591364751489159287752237551524977088115340855136907624347561817365533535253482734184138500548810036593795542861556991925267221832189935553540874232977873183387079346730715420395318416733517977822857213884878336180305161743704244415553857850197096413299238454689873453334287622397250137499734972204173047518511168263489319828460044186644338700638541211521475030476251447505953559180229294089549233471451100240160875997116474454712268969855220859381590961045128140646570556318378085995008494735018317791365256597630519251989165641137079857512335924959138369410032210997064140925444897178610775033586279879084822716227917766177835344589856399805638453523122270161732467516983211307260665873214869465567674703338385626608509936797341466273292001329467876810703985503809281964574649045756262282441704086279220052695747749668691003556628173502768171624580396237768388966151377037186493312727651139275318452726299199497062354723326934884764179457348211686487725356005893742311433168430647352547680315865397574445426737311039735605022666785491513775288883203598739415174493627826510554621055397962874867397006330512023586940974601317403932129250254619121935567486810723273410180671987352311246692769439432261432401680589673287997219707782502668918510534421408675748107360221117730217299920342476887554814444284263958293672036272461341035474039262541171081816036360916100649172443074983182422357692631199911932167441756595324170487975643766672975199041910868301182073986441909320095941997105815219075846560212660222472863685788375837621208210676728377305017960037593778993310804887616175572693625320918446660664967467627301404535792962660692209349242128858257415865199681578054094200778529529032646155985991765544859347578462860957204764321626137743528293345549493210004949960529051738206833772774542917697340351201200405882965801378413850355786049190738450795442880936883678416270195430989890443304434837881418580962994872086903714465459278418538989292934449693207663333127306662144970160410813929056522821136849537445307802333937693820452705000448768489772691290036162010422061771220390854259047542910796303676970213383123128193654577018613654241511520024914099529218021103521862592662262680997478484655455782808115237504723358299174276443068654717650971397372)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [107068426675780921516618055730644678681724410431767220915903626,230707384002582999085564984953146379854090748724025746768989540255592395938959,310731571538993303296417126,5392404042364013760587583887617931036706936521964152228000059598839154,230707384002582999085564984950953993479283675498322206518862599196048799931783,36348613619248819002176310619413923,38944752108731390950274806880148953,1889954889749159928508948356733181988411457724370737770994159366491870718165360127]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 16186737011597395254747280559857751736220283027078160638904567312400341817817564962290259464221022604624434274611306721189667266592619903956989318683266194631277067735361589446501061327117025836124106566327614067185465425087185822002858398163138828705283159059092044360562754234581494688769936520036262637155456753718928424437346460065998144495747781347052800347240013158690785981702169489381685401514632798516308392677850479685288616408172258757025099031444541364203641214282479489897678703353141282566428184846982935526152983103448875080862116387116776591726381903893343556416836831540245950555763941265338450738390403978790542664621618082636436720570934061009940624167762524935680984657991756113435193210821335798444369847218120470285383168999460623208845409753994590958447094412792844369150253008341759036448889682980051564081094652384750394021631555604259194881903315575291194146158219548783932180527448101816603100789491762212096693561908945303500651855294447671253441877226993929668894814269543401119494303990814560010859011993478030671613481330218556225859780583857780314769615431082418809401414057346045630197457820709375365219009875421022913358655910849270898286699376830993496806304149755222656490517000518675679134175457507787170615842298119026604180007116064653144942122466100002742827374045613141064107805623056090536899791598630395492738192483584004126111829989795759683480871787302756513939872901375388316353479568145792608335345974895789433897702780495370540020134224920348817924109921466440955663582834642106557783098663883602635028663233586727013641936462023193373598644989620043985753075916036985987779211513637463230771315542338080699765108911270473450064270712154584163555653858407627792460696147745309348652970280402534000914186405446463935516022788494786501899188169141000133656870455099885677966571151194717830300902483854185302499461399341264489956921227737699706065752367119645901257092965435069981880376053073197863621924236514292622537169678827492514628728299793125665580255584605501235035073793470387857511736327082108656220141367505284383595543133638644872886484494457248783021472385514236523788791206711549536787282898987432669429467987766306762869037631896611633623578763945448878002158494319565621676457450970371046322223225198987723221465962645401992672287438234738310615717776889257864843471393477712277576406461557061606250770725629588626946519110270704125905582415654973425232960089809860661249383689841246216343004001613151260343991742855259244758709988675405594653637234429782982594210815678805080759941778519275605428428925849897769068991957756826526748616167084356278426340691742918282688192814660647147313551471144391897814795714739636024069783871709316163915002950595016007286883598916578768857081261088112872007452637269594882258090358482024865210677500856245614036272172034)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28162522461252807505562131952020751157139120544228784975447050643126197761,1393966071924682437333595555904332160769539,353584464723875827563219733036420636165,169497016518455926550785750718354955784,20690553733120032708902090749386249,230707384002582999085368825521723159776197191777626007406790331477030944742936,40242836246231619833434049112186394,2700650360901086132192085177240008454970907,3248457433439234608620227501596,329669233399488596626911032522881637917,24015571384941308276095706829725215,25962128094038233131441308874841634,12132977566694313943591423826176653098322501156,20690553754882764001783997689241125,108158838004405208816780673117178347303033351806502,112692709998329668448637718838054049192551502020094054952869415,105258708695825956097131514980273238888610954925605628286410281,48151651445976296510055497941008758216826255044329341515134453853184073258,2700648366815703531111975471485211023646252,4415972265572616196957905085072841903035227734,126832725662311367756179290574368566039935667457461094342992192513778227014258515897327238,763346700432852679515634320387932396275458106556948105,19180029382984576458630490180784390855607099019,220665883629064880959728941110247464589,4421602403564946643394613509163346396650352665483734410188406399278736,37484418636612759533123763828104850,38944762048520955651366955906539156,1393966071924682424036150022475082641579671,167499928180405556846685500115184262809,296728714362913119458825616323756851809945120722173923965735842548604207210139,421300394004132959556736178897113611123466369733407140395244592796,2700650360008570969486398046258649544171165,50624482917374825577117008679405739509926134909251977700318878,4575734694490635975088954449567,1023782637246374174374468139226923248000985138565586594,4753999269073658457680864321192,30505942510100884899464909291298473,7185240484478953958843992478048733349440432111446513845138941716569772,1676260545301552901382421718863791123481600361447825070,6179743453429474145510249077369540608237458274413200023217,1484762178059196623938228891740864288086428216508784306,106066052055253374378616006709414770746860620748134792890228403,11374752229944840654428025667116233665463885493,32291636445128713828308099138690742,11374752229944840654428026110720823367454564023,20446451717255293780216265686163130,50580419075249825645647060888833172683205733480759715906195661851323539131,11240626497634568178612268199372124445558972092,26449440761774346104072076018163390,92083792115232100210011083796616990550865181810368,883692196292513734992386227912060266434051157821390591233299291845,17841968326880353792779729324970604768652697288,285804709201811064316636008327815831241,4991682551232749028954397646539,110356576607101796621070923332704526101786609884879,26611551471291883068604057329114834,3288099321908715335158465961684,7185352398876264085700844201308927534035910874166231591105125377220312,27748455833808976500777612638625498,30181453668213802815195430234267356,265864829109788672645582608886605029088,135287402813918791784398329970534687217800442987589490545805942066014417993798138359553764,3307908780684068553995091123941,3248459852176353591022632312551,2177945404801116462586411520497713007828713,36221578165440658308990960698291124298590244091928930247868070854951804652,220665883787529668468994918701558308589,4313739575413094103826484229619909772714977492381776544902566086024942,4991682551232622901767962271472,196734181383506071096749467152341540595,14987908427791193491983169240438849715256565493,4575714142751846661379248824054,285804709439495551859429021114890133240,22068687851214777970012095779479290,4437086614293820216304707608317,2077963709677103389526922106320443264789517432985813595807756081584775236551982474113451138828,1017796326450663813898155357799849828476383095511162639,27586176753566502289896292148354834,26936753373896624423361109497650964,26936753373896624423361113792880406,167499604147192101635728553459038297880,167499604176918381270671903249442283290,766339854269655705829832877352192388296202574127963936,167499441897799447266140200160864018209,6277856100426214447660222532252480425874326004571593514795,22123733203014302838805702107661510903087898412,6179695544308784158923084525664476583089246037447503519546,12489789430711962799656232649074181632709369659,249915309679040122995477511010784157500,304677791756888929427988285,11240887865733440586796803203930203097172057921,15482510456825118134353532461022224253619102379559867530490025539011726776763087429447,218013838077318631806041394674831499081,22123711415636925764925076422642037890789941066,50624458370494252199938292673750251424196345786568952947154775,1481076360281524862644991031980984881422168,13471022277275381694905408898638493670328278873,7847263242607742227226714483306665523253849173340887195486,1388519559319052290140781153099302191931232,11374752229944921635489456453188479085824089958,22068687848796336359231651895091047,93181970311264278986376235247851826562494129774446,216848231378384859684260478103217852585279284082965227629755968279528374147063054230757232,34400779250852296246439084160196465,231612340997085415729685002461803624326101924800638528379081245842979682787211,414703911468734662352898630416634515403635137234264572822394019733,15543241092695581916012063619192849284726736959855260679115883213367071674342591209375,167502281781742983899423580904552144805,167494411364960720381014771497918308263,51227329928159833696441765303967663853829903699171784384094131,304683695435537670540369844,265863855068857623359001335084450586561,116933333969616434252208659219611008559932743360451,20690553763340226215812868323286980,394058394803151114660157072970792010517917397406287306016963471830544152294936684503572476933484154526039059279749119]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 89915329349354701242195259364403166782897323006171616875194708721222562130186752315387006810926518371836421947426317466097214866370719329003037745654605221672568783809616627904660803316294901945041423101140921015108607192613947909833216842093095887030776935145836028581810254286008193903263264806549166588622635625858157074232788040253431140449934062993421393250649434595428107716323416654938363367101136051947115646980460677303035630906317673384786125282722484008504038750999822343859406368178934346311673425251667729957758824688144856898206074972210646486484197116389720467608924883336383574263695496681455076570904796315181331915443341209243734482522719742361499285117377638380023891035055874027844220895682761531899513937367808992541989973337590050189365362809543693634981350086133344861250095124300730390471836656444340475163214892689423091743990216886399709005352992374698824872599969456482289548953446065721441285510859311570997172316640039234552884607468702883480432350957959773372361737879123992888369397436797081939897450433271170329399163563984685081518710399875781990045759078208146424619272058102570193470297506409371317885473900471614947914064528427686286831681906840868784503908946726452535895792469583106220555712577691808949319078197636854899013545690687035129352465887565055908155175938046558171316199735653725425450461069032075891463593506922611197337930803227200743765765052378588821969298425436870805939179497645381627301877455705456480349257350088208075309487280505282009910570833688114282473886123787543352028188469080090856964409657791574099084270288274538114297038635265549184549612664118715897948225194317872014922112718641960477614513892097463838802217913569203579572225711118237916549734556555656830099479274605421287041978555100550182121973523179965226145789486206265792712852530136430264706489010352868241368141379450846924214648241538694982330451121093523306628872942076788601823966746784909352691098274042991603160591272926125157853454442723029290421975561951225643424565596689320161344730798710707466080574384009613707626756084397327693061247527431908657849798423170270215431702347177446062238454350350368480918703412831759920814340121387523163672072926701691988438968992028083962192767000448538012899668852003630576201053188664891686510681035255111575582507982473866735975115161504279855996698613261418445568200399360184696270197221620097193207050913180775323890275882364706750076947361283667935751980697764951218195959570642677824852503988907023656174018285498731951474566763345654886599702011589787836356783773230896954387411547073951396686147973616931974021432360686135287684786246114196198778198750660102098471030482571869002498625598207583544407703008518697480842354172868970243477786637703267379627217156250796966931702937231746915807064985192697500680636280867825089877174119184768195760504719859177086859438631734976618339276532974605543290039224085371517511820764325973114990097913794352739454079098571110881927991297381622923983339723122415678330858225368621091047639078189957106086747211183295736094750491370518314339410270920871347613475086540615991414515379826002238703531887059267008997848030818637194627084370858263641431327431332796278498094454909125093159112289323105695199009523551428915794860984253421665174033225324567040835925324152680815230331680284)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [34400779250852296318503275804762329,1889954889749159928503323632195605739986330855776245269539458194697555033398026495,40891873363218994328232226607898888,17841897556127377584393899818888382500879999241,15482510456825118134299227194946402221968022370522990798115532157483969348163854246392,7339930284005849890064688912019151321745147809320415534732247508947563849419629718670029836184510884894319101,154930414423160709423800933283914437348575355904511]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 31295176711714115602709830713315993511587259348543593622344232211040911187276519521295555787824035274464107723618411373545491088354952552116055262773173227956552961055116579942427128207093374260288485153769477514281313757211179354366784347870624805518707653945015792657623925727288254731764149142105626166261562658894367572326761595553261554975469288182545483467141863081146972962929876638364415622847028117376494118490291170724827015626783142561806524205262719995201898398141029825728696440172620682726204809128961792645838508900984808299416190992478799416217227581550781887074852074646201568789460281626071431309335265120118261938509382936294058234972551567299626626354466964924671436513372272407917097676567938894030644365049045035482049994754947968392644988481107724253175166610240351148453229244352478925086302884597133218483197422948802602969909122518346795133939435886841490448319898100088872651315596907340499140022708095368060657085417736304392231956026500748865256815582349720220060375922620509082917902536503507343738711445119876215225603145964027434864996455671292870516332104851556233299505524737988180145744561267696968901227970003068719908930313869274481187467848284171108928056815680616079331830416295158170342206443948720101433174561657556630479128750723148545905650984684911227236619661684261791576940485695428053125649484143852373456141167557347751290708608136314203394983737877524725168492626927009413095237409853964549428134224785077892689505851638143773016855116419552587344110648300298036490943997830727390152996310257291558600826570738646003898107160925212951499625786595703819147456227904534479735379698849726971982835180837744337077220561497370707052726907876436930697015779354545950591541264861619076836908708310086750252869938557651944412506906447991180771929537750360683319995658333672655768305830101951904957484216109569068682735863271386424801107983845190117439254405737603068434268149677614016209462985893965974348791294544968328194969485901211276506847123833809690937683897873354311973591379305084643381880907349281760013519109045572809346624090788913730165632955033008168313709191103544483168158565924144649272382497283757134109994586967289797093158800738771114014076128590569932518618721330416288026730282338023213085209585534558810345880132670188783960965201390884128616872980946194830850213621521363117125670882809685180270288945931581532809436986047776320721960504538793097841607059487825438555926657505717519745007142061479039903483976101971994906482602936285864189953529360970022060326995447873548383900230503963205652019103701111661900045489009040956250672712743311401240077217150578898783946569611762560776505090539041033065270095334907156663263704311967959228764760372237580075565592649551059247610096287315761068208)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [126832725662315891106221973175213766606204268154200143314866734834694916198023542677283432,571203816031210563028902636450227530678816286241176100079273747297936326545410263114501101917253025243903,4697656369363697682643748584286302528133554006565785067916303397028150837839513646789009040545964045493347098,231612340997080479216013038843677159418554252749123580171484345103389636961051,8511600137221363504434178996722991628572177392932705987761396389553405415757613721883999100576559,69727028324117409828139526996829009875463132398077359494352835822611572749195361440405276517837415319,1039013688625654724658620573130759594003349825612117318630183420023329929378552797040547570603,38944762048520955651369154661360567,38332839206320623355413797040635251052831162429034122089245283652056072167872072392573820629186837042052984841215]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21926006766539041434922377570854298669646254657307502805655035824214167862246376670591068184369322440360825011082065442826697518610280429666116498115125845032824923979359797939178748629028201866786181175809007958039873533461046690553825133216887288987840000719721229391249702207501707835651252593985081531740484620096566365457397824773091168868951101154239996225048747847121966178730567768109576770576910130936207163932143498831309313888766681923872570363075254323955366116548199848348839546723977442761741784901239849792380022086972064887708275252482413878401020238864278689980754205323788034241071403360848690969175594697494585434743938021123344955584580254722264988596858911654934538524404626082429346920828725549848896998340605226052405393514762734573470897815487628679412891498223771211281761460666741330785216727705882848877833927189529189824580831103368426870608138121890990295521411462271886901830185140391467833722853187042933986620144837852072882259250377861081648438708994704441972404038528458036054236439654428062952674688219363256442441721465944405052484353525993861049167353864979015297335311683187862043543963366899844443598883513249870161070356896399238726328858444529139611289280383532387808451425303792626095236829894754297635276090979172756026840806050026324999994192476855766425226856985372928300691113862971156655964730253918259242290783793830641299525436515179836389050402925704901882965970478528153101540329637280571105202720735582088446288958055434873016823919806510335695220397520268633729525614920595697242021520744856164969566812702328092899747337807649450848083098964935794535565114470244264277540431824078997880187920189743953421326592721043273909838334708235448889213461387233779945404127517119803425331025417033340129643163796475571315707597557976411019006837913350188300732713247608015541893167729091228145157841884258708304138055820243090340078143643139591444776340783577005594981726098206640824564021946150057527893908305615758796127127749525893457239318232589160365431098542780887782594906117150580588719739140023920847588199502353276087445459993097118824168918120141359755275851945235348254263700701525734206474901745251653421500570705758740271203505498013695012751075562090936130949464738448257776761442422792411625973974128225546799020175941281958752269201436202063601784004570270627465965449298464324131438986016220003872207845432153777324277179310705193862257560119085463517701907705464032291850524677180589058645333400373027029553817384526186425413375609349666304583098403868036017267085737986412238932898948467079416844533981947759242036901719823375305452681375599900196623527437037718444756951057226819190018056646541656551318101114245469199387388559513603159849482847756)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [126832725662311367756179269181000927002362039660775865817376787810904699743821921429595439,15482510456825118134299227194946402221968022370519001978313239605371714185936941196741,15482510456825118134299230007161602319982658088344385200703735177852152122086017574367,44495469989728424012314504827465553982023125171342948482903346769631664629156075425828519766328493160582583789055]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 16848195817117575465602985762520668522002540942444088396724510495842669239268112892213641471470147992296180345359096609285610841792537333991788194303849183966726349351109164994622963704115494239737426234330675967430116397872333419891498023191632083300459543778975220956713584126763319970408655642521678529547776084647261587160613605992460087220800071826908310109801432622848874347227047559349734298058468683561241803125896623815719128732447278054384170931320273162337333566330233188910532486333138403053555276103724110559038677782866791096487876661142211844591112458170101683276454265209854451398492783274434198405335515767394997613756051784930438867829025506498645707284115762983974865375557964477698391905903092548320988284922832676016935656741714577587371486696341840044882397570918389633775759653890395889080633739576798765536353952085093764839098052365463062213759008962352157842707528047632126649126317489398579866520245047240470089183555717566097484308352257208115223869251565987514324745494514294968148708480418264274682897951603038669273410802619248702573067229811423252836565638700460006705240225903393326655528235139867504152350073543195561822602830835544544775254165165076189907162741064423640438912337194962054693023203671962650081949281255305912109620625650232583216957265969216044595270993959103252081077896316101742058884576938945310782852780440247603788913790390301098739671771612699214266749521850482405300948472830269846193867091847776334657169396528239735328886656643499477963981312512040522266630759342436298752695937541770874455845302895509823977480849993040333247641168688473091742231573372723993697152739602831953240859941183188582563037808022409820804839209539721372184805027279068298504900331544584705986647945741134963464782371407917284294254037819088072500556544961335993635202038770825464675089068667415438762310267720955010820719975231426456155086280906251837598651062237880725893264188623227949879572056666753427513016573433045577271131757485590166606180299263664469625527929679145111894933023391208956472900937417245677550839740375881657221503124541419177324017375864760441180300615975795727817942983768125481178319439476365876107081324055207111617852927018799777727693124487879888614682042478823424594735249460330848591243379879880694445879206950693773366887641076993682718608912908295968354484493111734655969124934348189824204471188389191323639031867984146488127649593168009317427937644226237316857010544136975178601488216620951121950193157542411785465780786816600713979429228762291627760259654765099260452212314081997124652900570685663446094116347887695641664968121779009476801940867524567033647911463870149818528331301704604253051001120476548011248874592696333)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1889954889749159928503323975483594033201008067424851709060605814807488285137544838,655096234915682413089907250891668029114522122622694376237920649295398472035703548379817765251424736431097222931785575,24285251107711362640789829066204734919871236350828375864237316962681836165249764960155,353583896737173926655786850079825012673,40242836246230291163457577316526019,1629755613793251186715445491387180551893689696683471562445708703786548233279435278760308811722,1889954889749159928503323632195610855554277398545567331330682587841874468584663038,3990356799919333540049851333547168838656389583008586501737795800901631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9385040410149519616604575191284559232237067112469881304153991276538739642463967823753927303401021264173692312972513255733602346786128410579255411035441466048660034780255419341672003234017018472789962745064318637608099636037864491410170296898977158807669498702144890192836370524292023616903655060017716377151801710839888704114338512602040209200445195429131601718313711365947094247272611822883369442774155194855689907262516571982853282769711991732849112396952983372714946794653751864073393298616989141688043527160658857222268768022811642333599446926556417677256645409584997713511389714898801156900510886111140038850718922163337260422569035009142599394537167516610741161486600875555681465352122208790570278676691862799338798066115759301608041013731037973003250374795332705029446114050878422940147576992340418274679108200927497873282596446814276684765000384799758949949078242049740414642826143291129494520412323501406757198021347401884414278147026780803897951961212302707901319842403004835801989232058492688048112132335219917219421481742710402059888089141997330919116337197870849835044678922391167722463647458446620971696900580394195829625905145449519400003674784249805745760289938165933714499752443187370038850811763415275278348888556536525939152013740726427928884222537812817592685710214732998509504953532292943677062175550713751630631283659516950659841914742229712921068966482881382477623323822736338017308195332396417364554183032161614353276163210077829640267895368930428561209185259964281566871373896106801451662014401245266590238115765116174190562286571001195734276073685563577173581018637355312229912949058420133050370640200656128332010309199142884394774796193208209086585756794157253910935924118622785485161947118707216469996122590235061215776553299050672654551777629819108500099950806588306467816089874585921018703584769805138711728488217133145953949162729419649433974911638375577677679997935430477504701398303685074144377212695074242301826668115557584126276424256549813428473916262884268263484047358333084476918166598705394421079543239234289726292044224540296530065914688736886313283785042318264972805910443754653597709724045143243854018418112714113918445619211593780257341274783721592231906189192450394599374670475797309538621413866843630031066121435654726068023972754430017043221962769707541326736631835974445216203583786280447798505102361705509654100950541397305509158612377883991810088485212380982609559830525413081402409165772807809747268939399745052811220058064394128827977391110663450417574431211256681929058215246070605322488568747004008805999067035728941994723139345680593018354561312022737970238859147991167936395933481934236537042376884766678819351001603199734677043253055621808952328633707209355047832303362807108000334158528269)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [230707384002582999084878373070752653806925153292998676828192663896525658761241,167499928180405555666039827393266591771,1889954889749159928503323632195605739986330855776245160578974072993157103715723695,419654286182905292436049056263217322448243981760094810594013030853,1889954889749159928510153560251409357288948341251511387741112929292498561023453652,1889954889749159928508948356718215114582291869682255515789221277047161466396977649,8511600137221363504441419646476314889537788324682570996496324177981169762425580950335538132527615]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 232144449586935166798514875715767374324517419836023659514896962496858027721440735643385332646535348627226689810937883870425979471597174086641282740583078690762055876956887460002947293268437390799419425724274716612430240005302035152275611335501658701764529773595909000063581701726212636776315473440619457727447669056171037814454999155460194350370974921693125776827129330561044102840495582711560189541766897446063481990414796759779464173078463277604032523195499562852639746169755421557916577900147232733374724321549351474976262419684596710614712697383191973084195553528726291164439172436642337231444578059207277564690642018558076597503210160125300915371901951867698894647695602404594624425758592668994534014850944908391748142054000557619586396512358429286951755124977484072749754874724970813475287761518266126084307520292619787235253671348401350343546972918739591053786705074754362479812844738582649860731836715429607277209218891164550360220221614167209862577290492409843613339450644099269743733474479276321178953411714225979321265242261758959469958816882220062176231141686205364507321381612084555879670754238541586434709722290635408236903540847378314826858995997886410994404434000106120023415714215790619593108461359607094776449899700318226547511655933413545094699146261794324100860559843777095789442462777170155298981516192645254745698525951529824119927119667725462545838053225152831964543462184994237733167498198037222592896936908600155341140448984714026077185647997182424123609064396940027404637466774265743324796536867555249052418936903612544737484505385747591162522320435972801568122160427439108843159947693616149750015388273609079377733479428365064440631788836998543317456766061691099786662786752644492973466649898744361922321153983896634782317636763606264202739387391165230761093784936054423057774876145880254054427818949683953597954197702822481012805797603435713466870666120190371330249610442283592953790000846117781572126025624781478643574273479042852890729881211965123852710360269318233393455925556396494793720679660120995374719063313543919028334320163184802094815064090861087738106646122373366385668987248076463405640652667752473640034624220833414254872419764322376208810875936880874336580641174465589288357565446233896973866097375999539589254083249945896935623066286899266563907708924250590983219095485664767424796973604701319843565165841216339220578682913436304004219265082120355260686145512336702915983080861398945327083967757339137568351462561226209770893920526717842696805012967338429324811282074869081609828889728343410851254291569729265928764075275833854888087472549260371967131721991852818113402907413121821669775289364831024088865873826852852528669013501598529312660659156616089029474875890454358030488)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [230707384002582999084878373070752653806925153292998676828192826026112244099621,28162522461252807505478317025238361060415668126586752542503976296402496372,11374752223960150270791098694127133301158456188,6253336169947356327524659428442124438125943854702170221447,2700650360008570947729570576312198826994589,51227329934146145785698791805291575944985000178100498483162040,419654286820525226276444502463631028843770361764277809553238174655,1484751216796856746489698829498650162331813920358542302,6253336173601824436752078817119208238873928888739525077987,93547479541407729658232272256165575044759511411689,24015403000916268444427422236158954,2700651024622608455476213934232889858730987,126832725662311367756179269181000927002362039660775869141988240381311244364625824668822514,1039013688625758476185571098379915152582090415347234565139855925761586757373523142284626996215,3437807917633399257915112317126872779399970671349513336141148950146047]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 881361744464757289753390792220007376091868412338743972562581054788439083963082183153423176591129006483035837216013252163679047609499546244138239444355391631855681091551012930683235981205295806727357329015456888806825269922411997239684577700942473658828233185053297353498001141818886449595761920431788093168474107664560050529997000537921690537863037515435238973984569345973893012744234506077650336738302303604247571948873906695010486013344640950568438508423586770949324200329612697091403126026722954067686543628861836385060578412921486479551713106966744567374321442878703224847760838085388397340319200850803625148735385263338991020689611367646571446546214244525036067131556554866043415271662393048612008163208237683139915740795580699843208929293590698592145074423523581757010134218310658488705776608165973654152146646748450402541879830670799355034082677557185766765784425476322998401262118807019413579743237168820313735599237145388447761788052604011494206535565695280748654430832403635206982837437574636536351360307722890230377693444448339153839734359991045592775672726898967589545961788757691051358108361509209171484278791923327393475428687831421519279649205435878467992669629771941896441367747801358602253322141177696997300889329064005584681078343467262427846337558700840215705960020455634494268331166081229704714840625153570564932812628239999675090225775987822554168567448427730800147684858864983126787820651476603773998567620074025755478803518742426931259231866427842727655782593370217796743711779038284968383048619217415963292556013575132028025602275838911074432073009238838164361454688571465594516527794780401829596977396032525884391366249674370303258568156352960531601236639745363157108547099783082993320998844274549774959654991535379700660392654224573337998346045935792809791481412079985597799462180551582650674015016682401162181368870123036781064660003658542235474582956940079315692926217170053962713333176267089506197944741536875228780176642209476412191822736601659963221414857205323605558177312488182249881467095296412549503669558976559214306139437830191545050796369541094869471347460922038357998419754052425154865740048729414065837336153999294555712511526382351907869710951472005688246464328305696049234379636037654781532320904786205733537631588397475338252382566315419902810463953582616887761582186733485576608209117504366586196706445362836379224135650062907276424756479708934682132631024626542026778682999812184951162963945981995910666262818831790492270942591102561525324691977413089801699108334109918161521672863914386162111450380947998502360681058002602996064947911191126414936706466663341786250321215733349476414194196059480934303891853610937488469529479422689189595538910048101005823924037675579679120490488754733212573863918196622442929687337909240779744762641237487429456)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [230707384002582999085172666092492326007771841228885783246700568133152532442217,28162522461252807505562131952020751166444284432108918749720088539750837538,28162522461254012758207019230913939645716192689768375020747205940604939743,1889954889749159928503323754804236149137471441672339034336284390730684097930309119]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 41020790562853980437286309783437574689322498089618715967652424369302434322327094200007236541575742720999982173748389184426363206834681702619542345022880150758389923293543531657233959204345731956600298289460482217700779927221762491959314685261324679831523673401146700968685299679026837836956882118837377021836714586906256751409311000096837111858900855897276339180094866355057224446202986292967177651580889763301502862663574340889571782082942479089032299435197089193231655199265347225641630430926972033619399784411151240354313527273513151625089522789121720374439450251308716459213155291241485596141097599909993913821536470416955574420030750420723374915725888547602932088357854894299766897199471554007300352505005961260455768526132405749851163394653711543541087754803701444995869038396257478979427958456312924416889001479706788979883008731244433186592024149998527464446932208723858775226292067990246408243853708225817346775750065624516387364195113731955319250910226341552203209756255163640944897655524705417723075900193591480650493725994105632513027551043271951962626869966034821998349477941109123723515449040276853398336652335349137057491394838905678690006028765592212943258567471028069590910111328723421712341319238185870145758473858642478013688246148931055066590979610329063238169212720870702316764613119361367151416274290004459546982676083097906194584188012191308403958496649509520740847914043669452514013209344976902323680309159116994917812912461512152641449037403201964808492180301000338888985045923141658716591891422454227710994240033867082830318088836898324348487798149621527383414886224649576384881184898846541806501553383494844995597951054289109909044126034223309653076440634997449717617892602291067036982556295876888411425780472491196218860388247063270168512194156253090252692881069564032720994041476161254228890894083532540548135415792745227532258296398800687486778157368711374519329738714971261239576274836456560312234876824284159919632773993533946707100783019730204300035255685590653595286158450884476727826276535437322970676593726745711510386261580538267381593583199628072654381292321030665993651270977249095171651302593862358878310418471206346983912948174065646101244046996981099045962429539606753220201550454789330662807425399889779139058740543988402163685855532819677920387414757158813639881547263118761980606976912005822196237426960040630043412028467744807405384358021205721838840874990549635961581905475011943346651288036378301018561374143892702291536427669773607355885864154221179384699782770689769861195521887518523737858138139817098228908094572278177834752412727051210275256924745014576724721132091672276651963562046847554902239473610308126719825554564488614997019642482401662348818986988283975538894821946261773353742855359919937019100895534078491753370994446697709)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [419654286820483319542978957671498672074312986829679453234383663099]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 508 s15 11776 (Replay.Compact.unpack 508 11776 80463039809332636972996962499986102511778625169447717851533954847103795153936811871074056413046605668900657995924698482181608818460984035673234238744827647183890582388696820992510056682076414975795018252489848128051508938032719015159097505438023780768640210877376135129840663490136759036044042234656038778591339221472507232705136903435552429588907521030089999396544944328602097143342539891952096793885320063884749367876307716684776695321400971979715974299574493166685250388999407841645476022233849929405248061536535606838274316355424116969288157596062726322352889194141300151397812444147196439800515689329218199857967288167753014268493474339429609736548414312230609427270007580134809829644082697020294837843356323148136535805286818933768028326567346914522848027963140759748245371399255678981412309194922151983631370418919835570838596459792534650091064844302147198982082637180825565441706131294805307676999781286441618143060465342988121951583678953298590779934518150107043605522704500089016350539391412100426840036072472267845052255393673008750298135978293805316940938557005002667531245043791931809162796722143633345526444528675550195821102043574605123740472896342927051955856537919616524086543341377890643562436165293802074378332005609294316795836707144400124652308555287316033928321321310406711027432048328249626043455998109046560487950338750038875597072605380872616792982292692472860427160534698858538643612992881547292486995986230269880464256647798632281967847221455681036103001900197593853115638187582309724098121491396288422446193899148856370945804474682553722632140196837937116379890640725755014684761723790753035985562795982082103733774825615773011143749905254828568955747017238135206279826745651377066594668987520271715497056981730730777158025300142945902076274539910649995273781321516317799964795667433968813705186495634825842680587935531282566516913342137170874794546724107500363484126205458296062981865904913540766473715750015292159946163241673389690634977078123619473663377834161661350703090446211888144522072239565398289454416818457358714028467929761117849515236799303681708718098899542860753175484519938037643817416385456520930549260437728854803497922454967768718831432630635480481073171357490465693693783705281056999892045505919413156517066770238964809284061146216240513576739722754639935016780533163017039918272805286938758814910625902544706426686883337511504913436994997121283121151014531092980200352461967363319741568842700506334570363202169992092350165383648760615910865308993002464030938598277203510139672394172901742951739401405346228546657799649287961768512439178611190433297681529179881307437229762924826160243591239077508258303865607724050310876579915063406337609936665927920361995163287401094860962637527827324227850092740713406678825709458975949887953178093)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 68751553254255957704251682268251390092523646212096806554122775657373755244552 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12283
  rw [show get s16 12283 = 68751553254255957704251682268251390092523646212096806554122775657373755244552 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 68751553254255957704251682268251390092523646212096806554122775657373755244552)
    (b1 : f 1 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b126 : f 126 = false)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 68751553254255957704251682268251390092523646212096806554122775657373755244552 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (68751553254255957704251682268251390092523646212096806554122775657373755244552 : Nat).testBit z.val → z.val=3 ∨ z.val=27 ∨ z.val=45 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=252 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b13,b22,b49,b56,b61,b62,b65,b76,b77,b86,b112,b113,b125,b126,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b126 : total t p u 126 = false := by
    have eq : total t p u 126 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b13 b22 b49 b56 b61 b62 b65 b76 b77 b86 b112 b113 b125 b126 b127
