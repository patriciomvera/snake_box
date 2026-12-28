import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(12,false,true),(11,false,true),(55,true,true),(23,false,false),(59,true,true),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(12,false,false),(11,false,true),(55,true,true),(23,false,false),(59,true,true),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(21,false,true),(12,false,true),(11,false,true),(55,true,true),(23,false,false),(59,true,true),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(21,false,false),(12,false,true),(11,false,true),(55,true,true),(23,false,false),(59,true,true),(31,false,true),(3,false,false),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605869319544422404) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 1237015) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 33537051025421) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428443107331)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 62126769446959) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 128107668971721)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 114912724033677))) (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327403610133) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 65426781003847) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 66526426865689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 105181121531399715726983244)))))) (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538517150)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 123709890961617)))) (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))) (.fork (leaf 70926084202605) (.fork (leaf 62129856946225) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672183) (.fork (leaf 140204310323415) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731)))))) (.fork (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967))))) (.fork (.fork (.fork (leaf 141304358985951) (leaf 140204578889967)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4227345))) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4227349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 38656098346) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 39595999320) (leaf 40401535092)))) (.fork (.fork (leaf 40535769206) (.fork (leaf 5538369) (leaf 5620389))) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681)))))) (.fork (.fork (.fork (.fork (leaf 48995361355) (leaf 6062811)) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6488847) (leaf 6570777))) (.fork (leaf 54633194075) (.fork (leaf 6677085) (leaf 97))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 128759233702948603344208010) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 105015642841255) (leaf 67624193450011))) (.fork (leaf 125908377182341) (.fork (leaf 137826103698209809360273604) (leaf 121510062301381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510062301325) (leaf 136904298930389)) (.fork (leaf 136904298930377) (.fork (leaf 68725718491165) (leaf 7718330403)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 136904835915977))) (.fork (leaf 136904835899593) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 136905641205973)) (.fork (leaf 140204578889951) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4473299) (leaf 4489727))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 116559775957036)) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 942139) (leaf 154))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 12 2 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3d781d7a06bd0d5e055e80af61cbc0cbd025e822f002f70f9e079e81cf43678167b019e0e9e834f40a78127bc02783c7a0e3d031e051e808f61c3c0c3d021e820f000f70fee07ee81f7437b817bb01ee0eee837740bb813bbe01dc1edd076e81b706b7415bb016e0e6e8337409b811bb803707d741eba075c1b5d82d700d743aba0d5c055de095c015d0f2e8397019760a5c025d0e2e831701177042e002e87e741f380f3b0dce05ce80e743b381b3bf02ce04ce806743d381d3a069d86a702a74053a1c9c0c9dc0938113a009d0f8e078ec0e38363a0b1d018e0e8ef068e028e8247402383c3a0e1d818702874043a1c1c0c1dc0838103a001d0ff607f6c0fd837da0bed01f60ef6f837b017b413da01ec1eed0776c0dd835da0aed01760e76e0cec04ed0476803b07db60f6c076d0db682db00db7875b035b40ada096c016d879b039b40cda1a6c0a6dc04d838da0c6d02360436c00d83f5a0fad03d60dd6fe0bac03ad0ed6836b016b4135b00d60f5683ab40d58355b82ab00ab4395a0cac04ad822b002b43e5a0f2c072de1b2c0b2d0196874b034b40a5b04960096878b41c580c5b828b008b4385a0c2c042d820b000b43f9a0fcc07cdf0de605e680f343b981b9a05cd8273007343d9a0ecc06cdc3598159a02cd0e660666c0998119a00cd0fa607a6f03a60da682d3406983a9b06a602a68253402983c9b839301934149a024c1c4d831301134109a004c1f8df83e301e34371a0b8c038d0ec6c1b180b1a098d00c60f46e0e8c068d0d4682a300a361c8c0c8d024682230023787c303c340e1a1b0c0b0d0186c3a181a1a050d04860086e1e0c0e0d03068283008361c0c0c0d0206820300037c3fe81fea07f50dfa05fa80fd61df40df502fa827d007d70f7a077a81bd435e815eb017a0e7a833d409e811ebc01e83eea0f7503ba0dbac16e806ea1d7506ba02bae097401750f3a839d019d61a740a75013a871d031d7f811d021d400ea1fb40fb503dac3768176a03b50eda06dae05b409b500da87ad03ad606b41ab5055a80ad072d7832d012d4116a00b41f35079ac0e68366a0b35019a0e9ae0d340535049a804d078d60e340635051a808d070d7c1868086a0835001a0fea83f5607d41bd505ea80f50775706ea02ea8275403a83dab076a036a86b5415a805abc39a819aa04d5046a006ac3ea81eaa07550daa05aae03541d5506aa81550255601541e55072a819502957e02541c55062a81150215400ab0fca07ca81e543728172b80e5076541b2a05940995806507a541d2a06941a95e0a9402950e4a832501254112b004a0f8a83c540e28362b82c500c543a2a0d1405158245004543c2a0e140615f050a010a870541828082a0815800507f941fca07e41be5c17c807ca1de506f202f2c13c803ca1ee507720372f0d72057280b9439c819cb02720472803943ec81ecb81d906d9416ca03641d6583590159412ca01641e65fc1cc80cca0a6501320e328319604640865003287e903e9703d20dd282e9407483b4b06d202d28269403483d4bc1d480d4a1aa505520152872960ca404a50452802907c970792039286c941648064b0e920692814941248024be1e240e250312828900894384b061202128209400483f8b83f101f14378a0bc403c58771037140b8a09c401c5e1ec40ec5036286b102b1602c41cc5066281310231700620fa283d140e88368b05a201a2875141a880a8bf04a200a2879141c880c8a0a45809107114188a04440845c00883f0a0f8503c20dc2c1708070a1d8506c202c2f04c200c287a141d080d0a1a8582a100a14390a0c840485c1108010a1f0507820382c3608160a03050e820682f814102414020a1e040e050302c1408040a1c0506020202e080400050ffc83fe01fe61bf80bf901fc877e037e7817e027e403f21ef80ef981be06be415f202f81cf9c19f009f208f9007c0fbcc1ef00ef21b7905bc01bcff875e035e40af2097801790f3cc1cf00cf21a79053c013ce1c780c79023c821e001e61fb80fb903dc86ee02ee780ee076e41b7205b809b900dcc3d701d7206b90d5c055ce02b81cb9065c812e022e600b81f39079c81ce06ce7c167006721d39069c029c824e601381e39071c818e028e7011c0e1c830e408701073001c0fec83f640fb037b3c17b007b21dd906ec02ecc13b003b21ed9076c036ce1ad80ad9016c87360336604d808d9006c87d603d67e07581b5905ac80d6075641ab302ac04ac805643cb01cb381960296404b21c580c5981160216400b21f980f99e07981b9905cc80e6076641b3302cc04cc806643d301d3381a606a64153202981c99832601264113200981f19f078c038c86c64163006321d19834601464123201181e19c1c300c320a19010c0e0cc183008320819000c0ff4f07f403f486fa417d007d30ef406f4817a413d003d387ba03ba40dd21ae80ae980ba073a419d204e808e9fc01d03ed20f6903b40db482da603681d6906b4815a025a700b40f34839a40cd034d305340134871a418d008d3c10d000d21fa907d403d486ea60ba803a90ed4836a016a704d400d487aa41d500d530d54055480aa439501953e04a808a9005487ca03ca40e530d94059480ca43a501a53814a024a402521e280e29818a028a404521c280c29e04280829001487f203f2607c81bc905e480f20772706e402e48272403903d930764036486b2415900593f0e64066481324119001921f4983d201d2436920b480349c3a901a92054904a400a4c3c901c92064905240124f0e24062481124109000921f8983e201e2437120b880389c3b101b12058904c400c4c3d101d1206890d440544f80a2072241912048808890044c3e101e1207090d840584e03081d09068481420242601081e090704818202827808207024181204080809800207fc41fe207f01bf1c17e007e21df106f802f8c13e003e21ef107780378ff0d78057880bc439e019e204f1823c003c43ee20f700771c36e016e203710eb806b8c0ae012e201710f380738f03380d38829c404e038e20c71811c021c400e21fb00fb1c0f6037620bb101d80ed8c1b600b6209b100d80f58f83ac01ac435620ab002b10e58c1960096208b100580f98e0f3007310d9882cc00cc61d300d310298824c004c7878c038c40c620a300231870c030c4086208300031c3fa01fa207d10de805e8c07a03ba20dd102e804e8fc03a03da20ed103680d6882b4602d01cd1066881340234700680fa883d440ea036a305a801a8875441aa00aa3c12a002a21e51072803288294602501c51062881140214700280fc883e440f20372305c801c8876441b200b23e099001910f4883a401a4435230548014887244192009238224002443e220f10071186c402c4406221d100d11e05100911008887840384606100a11010887040304702080408800443fc01fc303f00df082f8407c03bc3f83780178413c201e01ee10770c0dc035c20ae101700e70e0ce004e10470803807d860f6007610db082d800d878758035840ac2096001610f30c1cc00cc20a6101300e30e0c6004610430801807e860fa007a10dd082e800e87c3b401b4205a104d000d087a860ea006a10d5082a800a870e50065081284114001430f90079081c8436401643c06403a420d2102900490c02403c420e2103100510e02201c21061081080208600201fc107e081f006f07e0bc003c10ee0837001704138300e00f6083b040d80358382b000b0439820cc004c18230003043e820f400741e1b400b4101a08750035060540094100a087900390703200520809043880188302200420801043f001f03e07801b8105c080e0076041b0302c004c0806043d001d0381a006a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173b053d82cec18623bc98b888790257931e43063e4cf2610ba0d4891e4c274c18ca0a6506a482ecc17f60abb064b4c72612421e8090e4c7b4c11a608db066d82e2c2f1609db041d825cc14653cc985c385e1c3c760d3b0f7d82c5c1a8e262116844fd26100228e10f404dd261a761eba93a4c58ec16761e3b0b9d87e9c3e2e2fc096a4c9024146535498f69828cc132615db0bc587d6a429308d30bbe8336c2f160b9a9324c592c12b53a499c388256a54931fff056b87934186d3c498bc685f0c689317b514e88298a7093178b040d4a126154615b89824cf3841465204985c58316a7f1308db0f6d82e2c2c96082b0fe58ddc42fe1238985ee835f43cfa358984698f2c414c539898fa98240c11b60b8b0bcd4fa2612321fc09744c30044e22173b059d879042e220c31053d825ec3c7608bb058b8299c56213089849d834ec16f53f098ffc831125e1316f90ff14dc2618621fc90b3d8ac261a761ffa9984c2aac187123098fba820327a132c510b3d4b426740208949a84c5d542b6925098f828264a72131ed306c587e2c1716084b046d8c8243bb623709d04c28cc2e2617f29904c2f7418b608db0bd18d0263ffa1f529204c2e2c13b538098f698316c2cb60b8b04258276c15b60a330b8987d4a57e31ed306c587e2c1716084b062d8236c3bb617a318f8c7d4c3de60a329f78c28cc2c9617da9b78c5e2c2bb526f184698ebc62cfa0d3c9578c22441a9132f185518363418c53cf18f698772c17961fcb05c58212c2c9609db0b2d87b6c66e137718f0483594175215a905444cdc62f4623718fa98234c2e2635718fd9828ca4ae30801053085d843d0131718b71828ca42e3084b0f4d4f9c6123220709738c5f743dfa32709338c20042f421e610f404c9c62bfa0af29138c57642c7208789638c2e2c1b161e809238c7b8c12e538718b2582b2a50e31623044c832e240e317dd041c87c0c2bb137b1854d834f24f63083505da4eec62fba2db1063e825642c3215d896d8c5f742baa0b19050687df4107131b18b2c85762436308cb056582e2c2c960a9b04ed8256c74c132b1869e88ac617160a9a9e58cbb4415b52cb18649834f269631ee30469492c63eea0c0c9c58c35943f5208e1042687b427e630b8b046d4bcc611b6373185c5831aa4e630a5b0bc58346a5663097b16a8822ec163a2d318533877726a630c011a2885c744e221ddd0b9d8219c14ce0b3b067d834ec11761ffb04bd87f243b621e4105e883284141128318b9d857ec1a9120318f3d8ff462e760cfa97e8c274c2c760b3b0f1d85cec3f4e1f171b4889c425ba317dd05818340c1a1539d185da8a7462cb631d18425827aa43a30d3d0be18298a5da3084b0b2d4db4645820d489368c32443c3d3ad184e9857ec168e0c670f8b89c441a9215dd0b5483174112a0cf305d94fd4619221ede97a8c30c414f6097b0f1d822ec3df60a6715484f54654a2089496a8c274c14f6097b0f1d822ec3df60b1705338352417660c5d0aee4e9462e761e7a9528c79941765325184858225244a31ddd11708303258a30d3b0b134d14613a622910eee85774163a2d9106a487bec17f61e3b055d8251c192e08951ec8c242c17652d9184e9831742d520bb3044a82c5c43231e3b04a34fa462e760b469748c5cec18cd36918aee82c7475230c5d05d94aa461a920aa90aee48a463f4e0a670b33878ec11760abb0f7d825ec3e8e0d490fe8832a411292711863387c5c56233a010eee4cc462fba09d30b618570c175e1659050c85c9410ca16b9063c87c1c3c760a869308c30042fba0ae90b2b833dc129e1dcf13a0857647023173b06834a04613a609ed0f0e8275c2c1e0b6f0f0f85c94143227410b9d89a027bc308010f04835943d020a890590876a43da121e18551828d418b215b89b70c31542de926e18400878243dc209e1056848b8660c216269e70c7a6c10961dda9a70c78ec3f4d24e1869d85c9a71c317b305d94a38617ba1ed306c58ad846d412f6185ee87b4c105630a115b0c2e2c11860cc314204f586174a15b896b0c35947b820c631ed0833942bb60bdb0bc58312c2b561eab19604e9867b8237a09530c7dc412ca1ea89130c212c3f153c618400821845d813461857a85dd248c30c3917404e1861a7608869430c5a6415b13061869d8219a40c30d3b0bc34fe863c76163b0f204de8617ba1ed31ed08330c43422bc105194f6861aca0bdd0f6987e8c18c608c318d0c7c2c146521a185ee87b4c198621209b50c359417ba1ed306c587e2c14960b8b04258592c18b61ddb06cd8d48261430d6505ee87b4c10560c2b051582e2c1096164b062d87a6c2fb635219ee0828cc3e162bc10631884863e460d3c9f10c78243ffe16ef05444988614d2096906a44a8861aca1da9062887b4278430d650bd48304413a124218fbd833ec3c76173b058b8319c5f833a010aee4df062fba09430b21831f257830d650f8582f0c14c53dc186b285c2c19460c6292e0c28242c120cf118e0c21c43c8121c186b0825542f692ec186b087a026d8308010f1a85cb414420bb49960c30e42b7122c18f1d87bea79830d3d1660c7a041b36164b05254e3063c861fd89460c78ec2e76163b067d8bd063c820cf1050449d063e2e3a011f204ad0618020cfb0683895042c121dc10aec4950618020b3b067d8790411e20a089f20c79ec2bf60c671320c30c4106215dd0eee82aa417920d489620c2e2c3fd5344186328352248831f7b1c20c78ec2c752841862d87e8a60830afd0aec481061aca09250f2287f926f030c01059d833ec1412160911c0c23c47b031fb10f204b6063c0e0b070f1d822ec3df60afb06a485dc414112e8186b2825e413712681860085f7416760d0706c387e1c1ace15d9041c87c0c18fa08fd0682858143f6208f91380c35643c813b0186a4835443c81330184e9857ec100e0b470f8b8e804112a16650f328352417661f1105d887c743f913a0198008274a54031dd10bdc87ce244030c01059d8361c3f0e1e41047c87ec414093001854587a2c1765) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24e49e4ac274c3c5e24e49a4ac200417ba1ed31f0a8798c12c60b3706c782ddc2ebe0b3f06a98213411b616db05c58312c1b1615eb0f408f1843c6a0bb49f0ac274c47ca24e49b0ac236c15b616db05c58212c18960d8b054d8276c2cb615eb1e308a2e2602b0d8b04158332c2bd637e58f408f1844e520bb5059087b4247cb17dd04e987d8c19c6173705c782efc2e7e1f5f051f85ddc109a316512b287ebc2ee208450623878ec3ef635649272c2ecc79920b170f8b878ec2e761f7b05f38361c3f6208090bb8823e444023f050f024d5963f62080892b2c3594128a16930fa94c59611b616db05c58312c1b160a9b0af58f1845471326586008274c554a39a513d282ecc162e1e3b053d87dec10620c310b948c5124f4b17dd04e985b0c2b863da491d2c34ec2cf53da597a282c442cf63861055c4e6962fba3ea50ede82ef471493ea584e982ecc162e1e3b053d8c062554b17dd04e985ef43f7a176306718cc94714b17511452c300410620a7b0f1d858ec180e1e4105b887aa2564b1f750b064cc965e8a0a7b0b3d878ec1a760c070bc385d443d521ff10f024f8963f6e1fad053b4d89675a2173b067d8282411521f290aee82254684b1667055d87d1a704b2071041c8af14117120258ba3822ec12f52fc58f94822526f8b17dd05ba8cf14578b1f7d063e4cf162fba16750b8182dd25b8b394506004d71614be17ad0b2f4e716162e0c970f1d82aec3ef617fb05fd8352415221db10fe487d742c113cc58b1d82cec3c76173b0fbd87e9c2bf616091e3c877725e8b0b1106184dd162c123fd113884ed16180216ed0b04828242bba0bc104f8832b42ce939458f60877043e7131458f6082022428b2b090fe44f9162c760b3b0f1d85cec14f615fb061887c441a913c4584e982cec4e92173b0fce857ec3e2e27111fd4835225f0b08010fb08b5e24f0b0d65044585a4c670b1f53046d82e2c17560c6b0bbc82212730b0c011f3c879043f6224790b0487dec11f61e3b069d87bec130e17870bf38352411f21e05068e87c74140a3f05864c8344a5e0b0aab04d5891824e0b08010fd0825843d013305925c8f2e2460b08010f048362c10562505941c87a02720b0bdd1e5c85b6460720c63056c8d81612fa0c03069e4e816109a0c1e9502c20ac18560b8b0425822ac3d363cb90b6c4e0162e460d3c9402c776c60b1300585a483522400b0bdd06c587e2c14960b8b04258592c11560c5b0eed8366c2db23059069e825f414c531f9840082a6c1b360b8b0b258232c149609d1050887a0245f30d8b0fc58292c1716084b0b258316c3bb60d9b182c887425ef30bdd04658c0e4171617c31bd84cde63d0216d90460827425af316610f404d5e61b160b8b0f254e5e617ba1ed304b182d8c11093e798b1d82cec3c76173b0fbd857ec4e2216091e3cc57241a912c799b988221268f30b3506ba491e64e221ddd0b9d87e9c10ce0d870f1d834ec11f21efb0ffd8e9a41a920a710fe44b6e63f6216089adcc36343f6d25b98415830ac1716084b045587e2c5d730ad9040082f743d322861069e8b8a43d013cb985ee82e0c6eb134b986cd834f24973164b06cd4e2e63caa17b4945cc2f74687230590bda82ed414c61e7d161c4ece6112a09470ba3878ec1176216904bd830c24a7308510f404e4e6100217b505da8a8e43caa1e3516604d8e63cfa0803069e4e8e63caa1e80951cc2f742f6a0bb50b2a8b0e62c6a0d3c9a1cc2f743f060d83069e4a0e62f220a88981cc232c15960b8b0b258276c12b623589decc7dd43c192bd9860085f7415d216e90aec4b766481216ea9aecc29443da125d98f8e8cb6273b30c0104a388b641a8d21d986a685cec124d2ed991308776a6db30b8b04658274275b31fc906888836265b31e5d0f6e48b663c760d3b0b1d87fec71b124d98b8c8790271b31e41053882a443f9120d984d187f242d220d4c9bacc210c1a7927598f20832641a092b5984c682e3410ed2359982c8298a7ab3173b0f8b4b566162e0bb29aacc2ec42c1221591030823ea62b33fa90fe448566180217dd0574827a414092659860085f743ffe099506ca859bc153e0d9f042f822f43d7a2898982cc35943da6170b18d04be6617160c3a9bccc219411292799843285c942cb20a19044a8576470220b469accc596410f12599851a87a0273331ea3063c4a6663c0e1f6710ccc5d0c3fb13e999614825ea5d330c311e84830324d331e5d04ee4ea6614321f38954cc22441819329993a0859d47933173b05e34b2663f3a0bb29a4cc582414120bb117d44a266134638e9100c85dc41a921efb05fd878ec15761e0704a38571c3ece1617064b8e804423233e912b44846613461ff10b3a8b3a47832089511e482e1410260cd29e0cc274c114a080505d982e4c19a5281986a48c0662ea20830900cc268c5bd21e3b0fbd8781c3ece0a0919f4c5bb43dda2ce89ef4c5dd419192de98f7d8301c162e0d491d00831942ea209d3041887aa412f60c5d045d82ecc2e8e08a5044a4b3a62e8634e9850c820e249d30adb0fa94e3a613a60bb10f9287c4418620a7b0b3d825ec3c760d3b045d82c5c3ff617471d008a1a24ad316091fe889d0252d30d19063e4c5a615760b6690b4c30042c761efb1b34c79041a220d489d34c3004127617870f20827043d820a049a34c225414ca0bb29c34c578c1a792869844a87f2414ca3fa98f8e82eca5f53177106a44dea63e4a089493d4c812414c53ba9860085f7413460b3b067d8341c3f0e08e70f20824643f6208391038857641012174304c2823f4120932a984e9827b42bda089f04d785b74198a2e911bc04c2a619f620a98b9d879ec18612f298b76833b414bd27298f04835942f521da9054448ca63d8a26109e94c7dec3c760c469a94c2bc44a53242105044e4a617ba1ed304618330c2f453e298af1827325c5317e90b6c4d8a640e20c7c9314c34741a913a298bbc89422545339d105314c8a6107220711e14c350c18f92c29845d8299a68530d59068c8576270530c01058b87c5c3c76) (ReplayFast.packedGroup 6 0x1f7b047d833ec3c760d3b0b9d82c5c2d2e0b470f928f20e112a24830f328e382490709d3044a87a943cca086505d98213c3e3a250305c58316c11b60a6304698770c15c60af29281c7b4c18d609db04428224c14653e0384e985f242d4a2603964c87b7274070d650bb6833742eba1ecf1dfe8c00c128a084f1401c219470d9300394fe8ae741a921efb0f1d8251c7f393bfd85d88dbf47dfa0809067d85cec168e1f25044a8a7f63d4a086516368213a7dfb1e7112be89bf26dfb1f251a6e49bf63e4a32fd1cec8225265fb1ea504328ce74109d2cfd927e895744ef924fd8b448f9e452fa30fd8600828242c12257d0ed8879024efb0c011d6885cec16760cfb0504858247b02257d86b2823c468b9297d867d85cec4e22274117764b9f613a63b5d0b448f6f4175a3e791fde87dec19f61e3b0b9d82c5c168e27111d008aaf27f7b0c010504858242f621db10567879042f5a2cdc9edecacf474020b170f1d87dec437a31bd85d885822437b176d0b76833b4159e1ecf194e85d3a557b17c90f8e8f542457b1e65044a4f2f6180209d30bb68f1143c821db10b048dd143ef624210f8e878ec3f3a2d58959ec2ec43e4a34dd11ee8e8f43ce2313d044a8abb4168d313d8f5282194109e39850f8285db47b393a3d84e988d741012173b0fbd823ec100e0b470f8b878ec1a76089504c38799410ca0bb3047c87c7467bb3a690fe448f7613a62c5d040487dec19f61e3b0b9d8769c162e0b470633822543cca0bb30f8e827743bba176d0f2e4b37619e21ece9a6ec3594128a084f043282254168e173b067d8de042dda381c9daec957460b92b5d8f3d857ec5031235d860082cec19f635650f204957618023a01058b87c5c192e1e3b0b9d82aec3ef60b3b05fd8352456da0bad14764b17619e2285c9a2ec213c19e20945142ecbe743d9d305d957689e7240bb1e651fcec5c9411292f9d8f38823c454d9279d8afd83524573b16651c364ce764aca2f310f824f6763d9e0c6b1f98895924b3b1ed3041a856d42dd609eb05c58212c13b6165b05198228c18c5329d8b0a8345474020b170b8b87c5c192e1e3b069d85cec15760a7b0fbd85a1c16760bfb1bf685adc109a251d14b6835224a3b0c010b448e0747e5a0c6306918e7143c822c1d05d882022543b08d30afc8336c2f16086a960ec30043d420ca10f3c4e0761aca0945042782ec4775208f104044dfb618020831061882d442ea2366891f6c300410620c31065087b043c8139ed86b28351413c609250f7c4fbb665da0a329776c5adc2e3a1f8d04674ebb62fda09729576c5cec79d932ed86b28328c7ac13ced8b92828644d0134ed8648830c249db097b16148777251db0a090b0482dc43ee21e410f67821c42f5a0ace95b6ce804162e1f170f1d85cec3ef60b3b17368a5b62eda16ed0676833745e992e6d8600828242c120b711ec04a9b6109e25650b498bcc415092c6d92b285a4c58f208da9c36c28642e4a08951f4889a027f5b1ed30619858dc151e39290fef8596c745a084b06b08795413d617b49cd6c2f74139a0d530b2a8b2c27d5b28ad05ee4bab617ba1f5705fb831bc1a3e171f1b0a8c7347aaa0c6305318ecb4515b1f1305918ebc41aa53f2d8b2d880b410961f1312744ecb617ba1ed31eaa88f3414661ee315e08354c725b1ffd069e4a4b6100208db056d85b6c1716084b06258c052745b0801062d8596c12b60b8b04258592c1b16082b04f582b2c6fc9202d8f698316c2cb60b8b04258276c15b634b1051948f3613b61ddb05c58212c2dd61f8b18aa4a7361a421ed098e6c316c2cb60b8b04258362c13d631549d66c2f741b160a4b05c58592c2dd60c5b06cd856d414c61e7d069e4833614662bc11c024bd36180209d3058587a2c2c2a0d150b8a82a2c1aba326510aa8a1346c9a0b5f050f87d7c3e9e22d49b26c300413a60d8d1a2683254169e1e9f0bcf88b52689b0c4317c6491363fb2384d8f2c87902509b0c0106b28274c16f227f497c6c300413a6300d16c687da41a9e082f0f1788b525b1b080104e98ffd42c021e0106b088434751a092f0fcf85efc70e93a8d9e8682c5c2e2e1e3b069d8781c140e308d06178267c5a69308d86b28bb54786a094515ec8a8345a6a0b91045785dc43d513d0d86b28274c17661f43069f8f0d4128a3bb49086c35942cc60bbf0b9f8f0d4128a38b49506c35945daa3c350af2825143da2353506658c7447271300d860089fd413a53ff586008274c47ea27f58bbb85edc3d6e0d77116a48fd6180209d30426887d418ae1f570f1b85cdc45a921f584008300417ba1ed304e9883d456ea16630f318258c125e1f9f0bdf8354c17663e75046d483d6180209d30fbb82fdc2d1e0b8f116a4add610020c0104e9889d43e860c2f04cf82efc72520bb3062d8f9d63e2e0b8b0b9d8362c16761e81193ac20843c81227586b28bb54786a09451c5a8a1d270eb2d3505d94a1d613a63bb505d982c5c3c761e0715ec886d2776b17dd04e98268c3d8615c30b9e82af4175e1659063c8f4d4150d21b58bee8274c13460bb3058b8b4d43c7608bd0f5e822bc3c0e1f670b2c88662716b17dd04e98268c3ec60ce30f9e85af43f5e1771042285964188e3d358f1d8a6625a6b3cd506004d4d613a60a3f068f820fc2d9e16af05d985dc42e2e1f17069d85cec140e3f551dd44f0d6180209d317aa828fc1a3e083f0b6785dbc176636150b8b87c5c4aca1f53069d85cec2d5e0b1305038291c1676177105228790415421ea8976ac300413a6173f069f85c7c139e22d585d98f3562e2e1f17069d85cec140e0b3b186ac790416e23f558fa887aa25eab0bdd18b287d4c11a60c930af1834f47aab0a9b06cd82e2c2c9616eb05258c55678c2393890aac30042fba09d304c082e042f02094110ca87d0c3d8615c30f1b85a3c105e1e9f0bdf834fc107e0b5f06bb8310c109a316512b282ebc2ee21fb1040487dec3c760a8718cac596418f1219584e98ea5418861f5f127249a5612b20c7c9d4acca54792a3494994ac274c2f3e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1efb0afd878ec2e761f7b059d828242c12087112a0879043f5e0cf11175cfaac2e7d3ceb9dd5893ac145e378a9275c5f7413a62b6b0b328ee2c2e761e8706338eb444c5615dc95b5c300413a60d491e6287bec13f60bfb0f1d834ec15761f7b0fd385a1c192e0a090b04877742bba0871048e879043d420ca11fd582ecc3cca206b8f058b0727f5717dd04e987b0c2b860a789dd5c31c475552bab842c85a1267570bdd04ed8776c1716084b062d87a6c43a129ab84d18f4ac3db921ab862e8d64a7d57361512b24baae13460a0910ec833ea755716090fbd823ec19f61e3b069d85cec3df60a87069382c5c2e4e0b4704938319c1a92166504d1822546a563d2b8f0e835325a5709450fa94d4ae2fba09d30f6e8317410ba0ccd061687dcc1766262b8f618570c73152a2b860085f7413a609a30b44834742f6216090fbd823ec19f60afb0f1d834ec2e7608bb0b1d87eec150e0d27058b87fec198e172704938319c160e0ce70f6e877746e96334b05de87b0c2b86173d055e85d0c419638cb8b3c831e4154208d09065c3004102a20d912264dd2e2fba09d30bb18238c1859334b84e98268c5c960ccd0fce8f80c17661fc906a6857d47c971e130b164b92e180217dd0616820b42bfa1f250fe4857042bea1dd49a25c34f416460c629c25cc16450970c631825c2f743da608a310664be2e1b320d3c9bc5ce5cc75a1278b8f608364277170c01059d833ec1412160905b88c7026b17370b05194962e6f8208389cc5c2aa42cf1298b97e28282263171f110bd8834746e112e8b84e9858cc3e3a26989d45cb58440922f049945c8fb41411228b8b948352279171ec91de94b22e10620c3117a287c447601288b84e98cacc54a239f29f85c78ec14f623ec9b85c7f0c14c5270b92b482824139223ed1185c274c12f62d51045d833cc5a61390b8b1d87bec7601310b860085f7414f61e7b0f1d85cec2c761e67068387f6410721e190b0c831f42eb21e409405c300456ba173b1ff9c2cec1a0e1fd9041c879644a452bf38638833b44ad123f399588316a7be7313306314b7ce1aca088b10168298a73e73763044a8ece42e8e0b51045d89f4a6de71fa71c208fcca75e70ba711798cbce1a76093a9179c769c174e1e3b069d829ec13f637ec9479c30042fba09a30b0a82a2c740217171959834ec2dd21ee904de85a1c2bce399892b9c2ad43ce939738b9d8341c57b13173858b8325c3c760abb053d87e9c17f626409539c2f7411b60adb1e39c2e2c10960a9b0b2d8e1ce14c60c630be18e01240e7080106b28249413c608d30ba98290c2f0616930fbc8e7b413f20ac1040c4e6ce17ba2eb3046987d4c3bc62cb09759ceacc17b936b385ee8b14c7567178304c1834f265670b170f8b8325c3c76173b055d829ec16760bfb1bf6482ce3c0e2bd89f99c7e9c14ce1e3b045d87bec12f637ec9999c7d543c3a080c9e99c7e9c3bb92d338b528c14a6a6708a30519494ce3cf62b5d0448830c262670bdd0f698b0cc146609db0eed82e2c109608db0f4d8e4b43ea52c3385ee87b4c16461ef3069e8db4c3ea5203397c282fa42db12fd38ef487a026fa71e19063e49f4e12f608309de9c572449da0c3099e9c300410721fd904e089c026ba717dd04d1831f42e861e670f1d87d9a7da70d6506a287d4a6da73f31054d49b4e3c121ed30be287de265a709e30efc48b4e17ba1fcb1e788592c3ffa1edb0fa94a34e2e4a2d929869c30e4762520d39f9882caa7ea737130b3d8acc41a76171d04488e70a66a708010f04858c43c621df09aa9c7d1415ed2553865585b6272a70b250ff24a54e5db20a3298a9c2f743da60a9b04ed8f14a6ca734e10f7d4994e13a60b170f4b8f98a64a73c45042e89d2278a73171069e4b14e17ba08d30fa98778c2e260d3c9829c7c7415e520538f03857627f271ed3062d8236c11a61f53057187bcc15e61dc30bd14b64e143223e29ac9c274c168e1f1711318225263270bb304b2822527d271ed30415828ac1716164b062d8236c2fb631f106314b24e68c61ed29a49c7b4c2ce60c731ac44a24e3da615f30ef987d4c79620c629b89cb44c180127138b2c87e1276271ed304d58276c7dd92313947185f727a270adb04694b44e10620c3105a88ef227227204906314a44e3cb208789889c5f7413a61725050c88f8c2cca1e650432835243df615fb05fd878ec2e760abb0f0382e1c1b0e0d67064b881c411f20bb3063e8584c2c0923e38bee822547992094705a3878ec2e7609870f338341c2bb22071041c8596418fa08f91171c23f42c093ce3846587b4259c717dd06838359c645138e39e14820e251c70a191c124c38e1802083117a28bd8e16a21e409bb1c59942ea208951012820c266c71ed30415828ac1716164b046d85f6c11a61f530f718b98a7cc70d0b05d94b98e3e260a329b31c57c460c63b5c9d31cf3b42e4a173b19804898e154a0bb29e31c5c9458c70a19045c4d18e18b608db053187ecc11a530638b4482d245d460d151d0082c5c3e2e1e3b0b9d87dec16760c0105d8820244afa39c50f204c68e18b60a6290d1c7c5c7d473fa913884ba8e18020d6515118e48c58860a090fbd823ec19f61e3b069d85cec2c7608870f3d8870c73060b790b5b832943e221dd1044a87ee416a21f391291c58643c8139238bb687b3c53fa0bb10404833ec2e760b471d11c329411292a238f38895f4704522238be48225278470a63046987d4c3de635709c11ca70c2eda1ff10f678a7f44f8637c39d018b9f24f870d6505bc85adc194a1f11044a8ece41a8e175d10a24e70e3ff61fc894e1cb10c7d8621c38f468b3f27d870d650f698810c1af20b790fb285adc194a089504328a7f4109e1ecf0f828f2f418d60a6b0b26879341716178b046785d3c3c96174b0b7587fac18b608db0aed833843c2208d30fa982ed411260a330fe1821cc17460b0d0f7a4b10e128e0b470f1d85cec2c760cfb187e4810e13a60bb10f92858243ef608fb067d878ec1a76173b058b85a5c168e3c829cc1c274c1412) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x278f85ee87b4c431e0bb50b75857ac6fae0b8b062582a6c2db63bf7069e4863e10020bdd1147824d4100637d71ebb8e8e42f69228f840082f741a7a0a9b06cd82e2c2c9616eb05258cdda7e1f0d650f698574c5926094514434ac3e5dee0a63062d8296c2cb60b8b0bc58212c3bd60a9b04ed82e6c13d60adb133b8cbdc681e083f051f85b3c74c60c769a07c2f743da63df70ada821543caa16550bba834f456f63bf7859187ff414661ee306a94f7de10020bdd04da878843d0217411b3b887de2bc6177c9f7bc2cb43e992ef786c587e2c1716084b062d893da65ef3c6106b087e2c745a084b127bca01414c538f78eed8366c609530f78b75827ac6fae0b8b042582a6c13b6165b18254cdde2f6a1e5512cc4f5de1b162b370fc54d5de3f8608550ada8811c6fad317785668876c5bae2fb7133b4d9de186a0d3c933bc20041aca0bdd04458298c54523449062d82e2c1b160a9b061a834f47f6f095512cc4bede1aca0bdd0f698e4dc111629b711dbc2f7417861e7d0b3e85ed4720e37d694dbc34f415361e9b05c58212c2dd60c5b06ad8236c3bb60bb506318c2dc2ba62c9304a2820d4510d30b786b287b4c146631330f79835143fc60d52959bc2e2c10960c5b0eed8f75a5a6f1e9b1a9bc212c3bb635329c9bc2f743da634370ad182c8c3ffa080305da85bac2bd60b8b06258276c2db62a069a1bcdf5c186a0bb49c1bc5e2c10960b5b056d8354c7da627fa9bebc5bac13d60b8b04258276c2cb63dd7982c8318a5baf2067146b4d75e100217c3062a87e8c2b6a0b0d0f1085bd41a821e80936bc20043da60c350ada87d043d020c210b1085a3413e60902946bc20041aca0bdd0f698222c7e2e1fdd1c848825c2ba63493164982e2c155609ab06b58306c19363f97040187ff43ea60cdb056d85b6c2f16084b062582bac2cb615eb0531856d43f861f410baa4fe5e10020bdd06318596c3cb6084b0625827ac15b608eb0fa98280c192616030549856d43e821e8106108b25c3c120c390edc87e941a52168c964bc78241aca1fff0ff285a342c52179c904bce0247be53f1785ee87b4c64ce39670ae98a24c6a2e2317869e8c4cc72260a9a9a8bc2f7447122117148bc59f4622f309b04694845e10021ed305318afc418b60a5b0b2d8796c5f0a0b8b0bc58212c18961f4b059582aac13561deb060d82a6c12d6081b044d827ac15b608eb1b59856d43ea61e210f79827cc11261e81062c8350441ce38e704fa85dd4151a30d30f048254412120b249c73c78243ffe0ac90b0e4839e3c120d650fff87f94187221e11ab382a342eea09f50464858726acf1e0905148254272cf0bdd0f69828cc59260b8b054d8c54c1a7a08d31e588af0264cf0bdd04ed8776c1716084b062d8236c3d3626f105314819e1aca09d30af2877942eca0ae5167d83514128a31270f5b85ddc1aee09b70676831c46f0216090b9d87dec11f615fb040382d1c124e0c670f8b878ec1a760d27066385c9c464e0bb30532822543e4a3ad106a48317453552327848e822943dba3745044a8319466960d489893c200417ba22c705318316c14b6165b05c585e2c1096082b054d830ec2c56081b044d82e6c13d6297b06a087d04168217410ada830d41a7a177d0b718254c62a63ec7045185fca638f3e411fe8828227d8f1e090fff82e74151216c9060e834342de922c7840082f743da639470fa0879f452f616eb0f75827ac1716178b042582a6c13b60aeb0b2d834f42eaa0c630fe18936a728f1ed3174385f0c3f862b8710238318c18b60a5b0b2d82e2c2f16084b04ed82d6c15b60a330ff185c4c1aa5204785ee87b4c10060b230ada8b76414652b8785ee87b4c67560d3d051982a6c17160c5b06ad8236c18c61fe31d034ba1e17ba3207184d85c8c1146288712ce820d4178615b51243c34f4456216ea9443c2f743da63d07069e85a6c3d36178b042587d6c3bb6099315034f41e17ba0bc30b3e8d5241aa539078f6985bac2bd60b8b06258276c2db60a331d03c7bcc1aa52a079ab88354a640f0c63062d8596c1716084b0ef58306c153609db04f582b6c2eea3bfb0ada49fee3f661fe29dfdc2f743da60c35069e82f0c2cfa0a3306a9827cc151a0b9106768abec2c9a1e1d0eee8fa6410612afb8aef8333c3dbe3edb05574b3ee4ae20d8b0fc58292c1716084b0b258316c3bb60d9b142549dee2e4608a318ed4adee10020c63062d82e2c1b160c1b0f40830841919297b8400835941a8a094505a28d0ec17160d8b0ef58306c3c360b1b054d85e6c2eb609db0f4085d343c420c210b10856d465760c63052d85e2c15d6083b12dd831547bd125bb85ee87b4c1a7a175504818254c2e260a330fe1825cc19ea0c8c995dc33b42e460bdd0f6987ffc1a7a0c550f3e835f414c60a5b0b2d85e2c1096089b041d82b6c1aa61ef305198264c12e636c10bf6828743d3a0b490f6e87e9c18ce1e3b0b9d87bec1a0e0d4915ec8ee2a6877080105ee87b4c3c960ceb062d8356c11b60ce105318318c3c4215b50f3e85d543f861fe306a987bcc3ffa31db99d5828ca43b70cd1118d4fb6e10ca28d2976dc2f742f6a363905da4eb6e11160d64956dc20042f6a375b06608db64153534db869e8936e16460a329c6dc2f742f6a0bb50baa8200c65620cea9badc200417ba17b505da8870419820d3d04e88200c1596264906314a56e55360d61132d82e2c10562729112d4996e2dd60c5b1649887047be5225b85ee87b4c1536239b0bda827ac2bd6084b06258596c2db60c630fa98234c3de61ffd18a948e6e10020bdd11c4833041a7a09d1066582b2c1096164b04f58256c176a080306314aa6e17ba1ed314968e8b411a60a63063187ecc2cfa3132984dc236c15b63f1b85c58212c153609db0b2d8a12a56373809198dc5c8c18c5231b86b285f7413a60ced15158f3ac3f7a1f6306718222c5bd60d491dc5859942e760c67100d857743dba1e1d175585dc43ee222eb0fd74806e1152085d050485cfc3ef636150f1d89594188e08450fd74b7ae1802) (ReplayFast.packedGroup 6 0xbdd0f6987f7445a620970ae985ecc59260b8b0fa5826ac18360c9b31309c5863f861fb305398234c19b60adb0b6d85e2c10960c4b05758346c2cb615eb0f668318c2eaa08030ada5898617ba09d30fff8268c14c62df3052d8596c3c1e178b0425834ac15d60d4b04f582b6c3ea608d3050187ff415260c930b018278c2b6a2a29057b8343c2f3a17550f36823d4f3420cd105788de042e7609270f8b82ecc3f3a0d4d12945e6862d1a095138d08306419b171a186b2833846612335304728a122bd430d6505ee8274cc0421fc5041283094144a095704a7859bc3bde0bef040f822541116094706a382d1c3c760d3b0b9d8311c3cce0887068394c84c1421fdd3290582863da637bf0ae99cc8496422ef70531899dc78c2165b146b8212c2bc63d12a590ca45c17b97321918b82f72a6430d650bee82514d042172f063e8eea416b208f10bc2594862fba1ed30bfe831f4d0423909104b8574c59260b8b04159f0843b861fc30fd982dbc11a616db055c8312c192215eb0edb89ca478c22adb154d5f08617ba0a6316f98596c10960adb0fa98280c54523c61146b5a0861aca09450b978d0a4775160218400878241aca0bdd2ac087b8413c215e1062b87d5c2c6e1e370b9b858041a02088b2d6087f74ed820a63052d8596c2f16084b05758206c13d60adb266082f743da620970fa98234c10e60a030f7187bd46a1176c18f699eb04412e1fb3188b5eb0699820d64ad60c359417ba40c12a60834f415360b8b062d8318cfd024cc184a28fb6c3cad54c191db8c0e4689226e10b2a831541b2e15d70f6b8593457e540c186b29d50460720a63062d8596c1716084b060d8352c15b643410af285d14168a16d1067050d063da637bf0fa987bcc13e60a8cbaa0c359417ba1dc33a20979041a7a0a9b05c58232c18b616d1063185794fd015e4185ee879f41786167d06b287b4c6136259d06a98234c2bca09450b688f41c119608a304f982e2c18360a8cba20c2f741b2e6b810f3e85f0c17861ed70b268324418620a7b0b3d878ec1a7608270b13896743eea0bd70b0685c742eda2b30b5c0c359417ba0d3d054d82e2c3c960c5b06319fa042e8a0b4506705560618020d650bee8acfc132a0b95043e8267c1b3e085f044597a02fd032c93189957a0610020d650f698c26c8e021723061a8df5c7aee0c6305da856d478c20c5b052d8a07c4ebe1f4105c585e2c3d021deb060d82a6c2f3609db05cd820ec2c42340f0bba89b5c120628d7067a828cc12a60ae504b951c061aca0bdd12df9e004759a3c610bdb9d80414c60c5b052d8596c1716178b0425877ac153609db05cd827ac681e0d3d0ada8a35c18aa09450f0f822bc2c9a2658bb00c35943da67c0104518defc128a08af132c859343c3e33ab2100c7f0c14657c019beb8318c4ebe15b5062d82bd417161deb0bba5e00610020bdd04da828d4106a171f18bf8df5c7aee0c630f408f18418b60a5b06a082d042e8217b705c585e2c2eda082b0ef58786c153609db061d858ac10360d1b044d82e6c3e9a0d3d13bf85f0c2cfa1e1f04e689b442c9a0d1f14088ba624eff0d651a0785df451ae315304a985b8c2bca176505728fb1c2fe5317f84008359411460b0d13df87a0478c20d410bdb8defc128a08af14438996414c6164d052d8787c2f16081b0b7a4defe64ce396693dfc7b4c1b161f8b177b82e2c10963f0f1adfc776c146525bf9e5f8228c6d7e0bdd151482ed4476e24869b5fc20d44cee0d6514438913c128a39669e5fc200417ba37d71ebb8318c2f6a0bb5062d828d417161e81054d825541a792b3f86b282f743da6335f0fa18230c19860ac3061782efc107a0c3d05e987f4c3f46088b062d8296c2cb60b8b0bc58212c1b16175b040d82d6c13d60adb067c89f7a6fbf33df040049f7e4dbe17b516ef82ed267bf27291d168330413a12ddf840083594146a08350f40879543fc60d53046982514132526df84008f18412ee275f04da87884106a1e81049f835042eda16f50b6f85c941922164d1a9849d7e100215b50fa08adea66bf0d6505ee87b4c62ee088b158788b3c733e09db0eed82e2c10961f9b062d8356c11b61e9b06318de7c1a7a32670f3e82f0c2cfa094506a987bcc4b3a3d069bcfc2f743da61fdd14cf8200c3ffa0d530fd987f8c6aee08229ccfca07c7bdd299f86b2835145d3e39091e304ba7e10021e0906b282f743da60d45104b8b24c721228d71a498574c3f660b8b17c2880b411a6082b05d5831ac18c60cdb0b6d8200c18061ffd0bc58312c1a56086b0af5856d43e821e81040c8288473da32d30fbc85ac42d0a09a505444907e14421f410f404a07e10020c350b918df5c18c615b5062d87d0417162b7b0ef58d1827bdf080105ee87b4c6ade37d71ebb8318c18b60a5b0b2d82e2c2f16084b0f0d82a6c1a360adb069e879f41786167d0ada828cc1aa61e2104498fbdc3d020b4104e6820fc147e16cf1f6d85aba6adf1ed306918c0bc7d9e080105ee87b4c1a7a0a9b0b4d87a6c1b360b8b0bc58212c2c9616eb048d8236c14360c2b0bf58292c78c225af04da878843d020b411a9987b4c3f660a730ee6496be10021ed30ada87d0410aa1e810bba82084184235330f0487b4c2f661fb31f878354c4aca0b13157d822341b3a1e9d054482d24465e3b2f8f5b85ddc1aee31129197c5934625e392f15ec8e04456b9392f9c14884bc6c5d312f9fa88cc42425f1faf043285c9473e5362f84e982ecc3cca0c0113298342c3c760997053d834ec1862093b1de44c0be10020d6505ee8873c1a7a2ecf054d8eb341716257117c28f1842dd628d70ada835143e82343a90e7c7b4c7d9f0bc31a994bb3e17ba0d3d054d82e2c1ab608db15a748b3e17ba23b7122789e3c469e0d3d054d82e2c2dd60c5b06ad8236c176a0c6315a7cc2dc106a3f0e91a7c2f743da63e4f1beb8318c176a0a5b0b2d8280c706d3e4f85ee87b4c10061ffd059182ed4146615eb0fd98312c2db60d529227c276c3bb60b8b042585bac18b61e9b1bc7cbb6c18c5)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db1193a5b32617ba1ed304e9834f415360b8b062d87c9418c608950f7982994cae160c984008300417ba17dd0fff85ff43ffa0a033978831f46fae15b53fb887a043f2a1e770410885a43c820b190fe05b52618ca3f9ca6a4c2f743da66309069e82a6c2d360b8b0bc58316c3eb60a63063187bcca4927309392487b4c13a60a330bd985c946f025a498b9d82d1c3e2e3468b924d7a84195d52498f698274c93120a090fbd823ec19f61e3b069d85cec3df6098706238769c162e1e970bc382d1c18ce730904c9878b4eb120a330bd982eccb71208f9358456e26a7120a6506a483174bae1538984e985a24db120bb305328dea2db1309d30b1989762eb131ed304e9828cc2f661fc305d995fc4a5114989b4449cc243da60a330bd987f0cd9125a890f7d857ec3c76173b0f038359cde115a89860094a242ee208f129b854a26155e0bb1062685c946c4a0d48b644c2cec2e7615fb368482abc17620c4d17e883522d11316090fbd82bec3c7608bb0b1d8799c160e6f09860085f74bbe20c7d10388790c3fb21ea1126c5ac262e4a0a1905025cc261aca094533d858c262ffa0a932e845f42616321e40ae84d5bc48a116d0984e9857ec168e1f172ff882eca8a1317dd0f698324c2e260a330bd9937c4f7e25e0935f882822bc130c013604928243d5e08f10bb8879043b821db114188b38a94130c0125b8833c42bf61e410b9d8770459c56c0984e9858ec16761e3b0b9d8251c3f4e15fb0f8b82eccbfe21eaf0fce87dc478f21edcaff8c5dc414ca0d4904e482252afe30a65042285fe411297bf18bee85824d7e31f7b057d878ec11761e6705839f7c618fa5df186a18346410714df186008274c195e165f0578828243ef61e3b062385b1c194e0b1705d987e7414ca1dad052283684196956f18b5a97a82cde309d305a38319c3e2e08951ec887b72e5e3080105ee87ff4140637d70ada87d0417694cf1853d8c42c3c761e671be0513c62c1278f1a5b882822b1e3080506695a3c618020d4904f8876c416f632f30f205fdc63ffe0c3704af8f1841769777185ee8292c7aee164b0ffe8d2e2b6e3177134385adc64f520a9aa5b8c300419e27870a9b8da1c43c81637184858797286e332510f6e5f5c617620d48aeb8c7b4c13a60d230f798342ccae338e10519515c613a616090504821c43b620d490f94822a4112a1edd2f38c33cc2d396e7185ee8276c3bb60b8b04258316c3d36392d06315a9c63c9a2740a538c293469d97271860082c5c3e2e0c970f1d85cec15761f7b059d82fec2c120a093c38c79043ee268718ed88352290e32705056c5c1c63c120d650492881042fc6170504d2827e42d620a88abd8c2144191967b1854995cc28f6308710b6a858642c121fc11ba4823eaa763163b059d878ec2e761f7b0afd936c62c120a090bd887dc41a9145b1840083584176a17b50b868330415a151b18400878243ffe16310f18824c41a621f090fbb85c3c111e168f05c78780416020d090b8492944101e16ed05629ecc474020b170f8b878ec2e761f7b0504982c4ae625f312858cc26c3ea560b186b2825146f020af6af98c2a4c19260af705788343aae6372110f6959cc619261f131bdf5ecc617ba54d106318316c2cb6095b05c58212c2c960c6b060d82c6c19360a9b04ed830ec1a960adb0565834f4cba215f12d1887934196e0d650fa985794168a0945057082bdcf8a21ed0ad18c7b4cf7a215d32a188343c1aca2b1b0bb2825142fe60af70f4e8d4a2a8630c0105ee87b4c115a1f2d0fea8780c3d3a0bf30aee890843d0a0c670b0482bdc2e760bc712a082f042ce97bd18f69828cc1aca0d530f7187d4c3c1e0945063882bdc6e8a3781068e85cec75a165d185ee87b4c14061713051985ecc19261fff068785e742d1a0b913d6885cec19f60a09057882a4c15ed7ad184e9857ec2c0e0b47063387c5c17661e650fce8a984112a3e0306a45d3463c761e66aa68c2f743da64d510ffe87bcc1a7a0a9b0f4d82e2c1096091b062d8776c14c60a330ee187f0ce4a20a0f0f0783134d6a31e1d0faa877743f4e08670f1d834ec104e1627118453546dca20a632ca882f74700a2d370f695654617ba1ed30fd985c8c1a7a0a9b05c58236c1aa55e518fd485b42dca30bdd062d82e2c15363804b328c30043eaa08710b3a9a94613421e40a528c5ad4bf2172518f69829cc3f661ecca128c228c84017c5185c893142b8a30ca73628c78ec3ef54c518432859645682173b0f4382d1c112a0ca516c0889c2e0a317dd12c58df043bfa16d2bfc8cba443db95f9185ee87b4cc4225f1123c89c584412d479186b285d14128a0b4506a28c26c3da652910fd99aa4414660b231beb8318c18b60a5b0b2d82e2c2f16084b0595877ac18360c9b054d85e6c1a360b5b06a587f8c186a0bb51abb833842eea5ee0b548c276c17160c5b198d54a4617ba1ed306a987ff4140617131beb8318c2b6a0c5b052d82e2c2f1609db05758346c14661fc3053987b342ea95f1186b282f743da60d3d054d87a6c1716084b0ba58232c19d616eb048d8316c11b61ddb06319fa042bca6e1135c0978441aa61ef3051987f0c14e61ecd048885d542da2170d0ada57846ec221ed2b708c7b4cac2276118fd98d4caac231ed306a987bcc14661fc3053987b3471b572119bdf8574ce641621185ee8298c18b60a5b0b2d82e2c2f16084b0595877ac18360c9b054d85e6c13b60d1b06a5832ac13d60adb069e85ff4f7c216450fa982a4c6aa57be18bee977841a2a3a010f8b85cec1ace0c7d068c89a02bbc30d6531b085d14128a0b45057b9c78493c20ce1061a8a8a293c30cd128f05c786186a15b4a8f0d738410aa1775061a97b863da66ae10f718254c14660b23048187e642ca20c8cb570c2f743ffe0d531cd687ff42e26179d0f86573863c1e0ced3c708de0414ca173b05a38fe72f1c309d30676831c46f0240e10b04543862e760b471bcc503862e761f7b047d857ec100e0b4704938319c3e2e1e3b069d82ecc1a4e0cc70b9388c9ac6c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79b8a602d5014fff174059bc78298aa80b09ef3adc87f24cde2480504c8835ba900b2a73046982b8c15e6173906825ffe610021e0905ee87b4c83f20cc30561858dc151e39292b788316c12b60d5f05c58592cd4e20c4d06c5820ac18360acb04bb85b7c15122729052885b44191a1ed105089dae283f30bdd04e991be43e3a0bb30b798defc3fba66b8a37cc2f743f921edd3378820443d3a17b31f49924e43fba23891bdf8fe4c17161deb060d91de491f21ed70bba983e291f30bf5057982b8c622d60f98f048283cade20a89062f9a9c410ee08a3052882a328ef31fff0be18298c14b6178b184d8206c113608d304fa8578c2c396d79b53c8587ceb721e090fe499bc4102217b31f4982a24ecf21dc3057982b8c3e2208d305db89ca48cf17679853185bd470920a5aa33cc2b6c10960ccb321c5a9e6189a171d060f87f24cde215b505fa85ecc5a6637d705718e41aa8f3080106009d6e43f920811054887c443c820b77041089ca43d0209d105a085d04543977b984e99eee416ed67b984e9825dcf7731e650f888c562d7730bdd0f6982a6c13b60c3b1d04834f2fb7375b90fe487c4413220876badcc274c3e3a2a50b2dcc278c3bc64938bcdcc359411b60adb05c58212c10561f6b139487f92fd730d650fff82de46fda1e76bb5cc78843d0156b98b9d9eae2cd7351b120ec942c2f5731e7b064382d1c3ba21f390fdc82252c573178b041d50ae63c121ed3285c8318c18b60b8b04158276c18760a8939ec828cad1730c632cec8b52418b550b993bd87b4ac1730c0104e9858243ef608fb067d878ec1a76173b0b1d856ec3b4e0b170ffd82d1c18ce08950f3287ee417720bb30f8e9b6243f920a910f2085cd419e20ba0b49cc350c57914939904b95cc2e27309d30fbd833ec48421e3b0b9d8242c162e3ea2bb1cc274c947267d9221c8334c2ee6397327ec528e6102a5e290b94930e42e760cfb0f0b963c42c114c398f43821e2e8730a891394990e614a216d0a21cd00e42e760cfb050487ca4115208951a1287b7280730b470633822542d521edca7ecc274c168e1f1718c959f663c2e0d170b9d82aec168e16fb14c55cf661aca17a52aec58f66162e7cd90b8b5f76618c637d71ebb8e8b478c238b8aaecc2e742fe565d99695835928bb30c010f50827c2b3b30c630bf98be6418b571d98b1d87bec5cda0d48a0ecc5f7413a61fff058987b14dce27b5905de85b0c3d8615c304d9878dc137e77713a6c9cc24175d7cd98f1d834ec3f4e0ba7196c5d366160a68d9326cc5c946f02173b06438b18ad1b31ed30b7685db419da0b5f069f820fc561e1f1313c7828cc78c21fc31897835daf6b346690b0a83454add26358b9acc5824da320a08b1acc274c3ffe7771282c857b43bda1fd70ee787cfc8952730904d79f9641926163f05789856614125c5104d65f9661aca0bdd0f69834f4ae620a9b0af282e2c655208cb062d8de0414c60c630b9d8770c3de60c87051987f0c19be0a190b26831342d7216770f2f8204478c209d0a82cc30042fba1fff35cc85ba413d217cf1d0085c5ce6120d3b06278291c3f096b99a68c9e664e7333a01058b87c5c192e1e3b0b9d82aec3ef60b3b05fd996662c12459997369f5c2f3330bdd0f6987ffce61215af3e4c834f415360b8b062d8de0414c60c630b9d8770c3de60c87051987f0c15be0a190b5c826445b0231b0be4cc30042fba1ed304e987ffc2ffa0c930b89878fc14660af10bd9828243ef608fb0f1d834ec2c760c4706938329c3cce0b170bc38291418fa0bb30605826b43b5a08cd06d08244c18e22758b68cd6dc44a814d1985ee8594ce61244190ffe8280c19260c631beb8316c14b6165b05c585e2c10961deb054d82e6c15b67c191d0085bb42eda17170f8b87abc1a76173b052397ba2f8331fff061b878fc3eda0d6d04af986a42fbd441986b282f743da609d30fff834f4ae620a9b0af282e2c11960c5b05318318c3b861ef3051985ecc3f8641e9056f856bc79da0a190b9d857ec2c0e0c870f8b85ae41766081106488264418161e7706a485b442ee20b910f54507a674022aed0f8b57ba69dd208f11dd453ba6148a0d5911ae55ba62fba1ed304e987ffc3f7a1763067185acc2e6e1dbf3bb89cc243f5e57690b7685db419da0cdd0faf85cfc561e1f131167828cc78c21fc30bbb8577c19224c69061888e942f0d5769a5b48324c2e7e0af105048f4a410894b6985ee87b4c1a7a0a9b05c58316c6f020a63063185cec3b861ef30afd8321c14661fc30aef8286498d216b905c385e1c13221e3b069d835242c7608fb1736519a62fba09d30fff9e1a43f7a16b30edf951a4e6121faf1bc09b1a62e4a50e0a634c28642e4a1604aa34c5bb43dda56f10faf5e1a63ffe6d29225497ea418ae17cf0b7687bb4567e1f4eafd4c7ffceee25aa9061b82f743ffe73090ad79faa43ffa0a0306498318c6fae1e3f062d8296c2cb61f6d06b682e2c2f16084b04af85f7c3bd60a9b05cd82b6cc3530bb5140f8d03afd530bdd0f698274c1a7a0a9b05c58316c18c61ef3265456aa63da609d30b7685db43dda56f13984832bc2cbe1f132654c28cc2f6617252d248f3b289530bdd0f6987ffc3fae1dcf0f9f85bb42eda0ced0f2f858fc17be1f130649828cc1a7a0a9b1eaa82e2c2cee0c5b053187f0c19be3ced06488593441516d2984e987ffcc25209ed0af68773c3e7e1edd063385cece612378104d7584a6a4527a2939848313abc530a09057d822ec160e2bd8ab14c2ecc162e1e3b10595e8a657b22d810f928d56294530a091e9483112a45317dd0fff8594c9a920c373bb89cc242b5e5dc9050487dec19f60afb0f1d85cec11761efb06238799c162e0b47058390f24cf9217fd3ef859f262fba6cc906a483194108a0a45044a82fe416b238e2a1e4c7ffce392095eaee4c7ffc2ee20af10f1f8324c6f02173b0afd82d1c3e2e6cc906a45c72610020c01050487dec11f60cfb0f1d834ec2e76163b0f7d8799c162e1ebb05a39b5241a926cc93978983243d02) (ReplayFast.packedGroup 6 0xd7b0f7d82a1c3b4e0cfb0b339cd6414121edd04f8881ac3cb94a3584e982c5cc7b21e3b04a387e9c86e15c35844a9b0d6c86a31bca61ac35d42cea0cfd0bea590d613a61f7b067d878ec2e761da706339b62454a16035849f85eb43fbd7fd58f0785eb41a1d6fd586008274c3ffe1ebf0adf830dc111e0bcf0b778327c3c7e1fad0bd68257c2fbe17b10b0487dec11f60cfb0f1d834ec2e76163b069382c5c2e4e1e7b05a383334112a50d5056f82634b5aa1e410b6a820b4193a2a50ad6ac35943ffe7cd505bc879dc16a21f110ee85f35613a664d5053282ecc193a1e130616593563ffe15af0b498799413a60bb30bd990ae2a1ab1f55044e820b281ab0c010fff9c894e5ca5c95067882bc4a8aa089529aa905543c82479529d893892a6ab09d334aa876c42c120cfb0b9d8319cf2aa1f1d05d98582ce72979558f6e82ab4e729695584e99e494f8ca0bb30f8e9e99282ab1db10b0487dec11f60afb0f1d834ec117608170ffd82c1c13a61fff0f3282eccd0aa699504af97b9410da1fc9064e85f7aa8ab0b472a9285cec3b625855867d85822d0ab47950ed8858243ef608fb0f1d834ec130e1ffb0bc395e52ef2b16910fe455e56152249850fe451e5613a679252f3282eccb9ca7c64b9cac799413a60bb33e3287c743b6216090fbd823ec3c760d3b04c387fec11f233dcb4cac274c3ffe0bb33e32876c42c1208fb067d82bec1a76173b045d87fec2e4e1697049382c1c852a095f240a821b42fbd4295b89c87c7475b15c9584e98268c14121f7b047d833ec15f61e3b069d85cec11760d2706538769c102e1ffb0b9385a5c168e0927058385f1c112a6215389c91854ea2a0bb33e3287c743b621fc90b4883444d22a0d4cba8ac274c2c66090b3378826b41a3a08ccb48ac300413a60bb33e3287c743b621fc90ae082704cc2a15ad1f2582332cc2b0c75041c5185613a6160b0bee949942fba0b3d20f254856d1721ed2b10ac5f7413a61fff3bf28257c10da17df0bd89a0542c160bb3064e9c992d02b1e65240ac30042fba09d305d99f194193a1fc92252827046c5177e5b2f291f94f24a7c64a3f2c274c3b6273e50ed68242c2cb973e58bee82cd418fa1e6504e982ecc2cba09ad046683274894965e584e98582c17665ce50ed899b94119a7ee5059a9079610ca0a52bf72c59743d595ee586008270440e215d906c28294acdcb17dd064e912942daa0c7d059a92992e5cb0b173938878ec19e21f7b050457396180217dd04d19959414121f7b047d833ec15f61e3b069d85cec1176163b0add8349c194e1da70b938249c2f8e1e410b9a859743d5a08cd0bd883274894a0c7d05818320c12ea0d7505d082d443eaa0b4cb2b2c300419e20af10f20858ec12761e3b069d8781c182e5f2505295799618020a970b4b878ec1a76163b047d8bd02f4cb0c01067882ab4c0494a658581825d2e4cb44a52932c31f416060c830fec5f196180209d32892828243ef608fb067d82bec3c760d3b0b9d822ec2c76082706538769c162e1ffb0bc38331c2c4e17270b4b879ec124e0b070be387904176617dd0fff96294d34a095f043685f7c2f620c9d2252831f4116a165d0ed65a696180217dd04d187c74e2725aa50fe485ec4ac4a08b50b50831f43ba22e713a9283532b54b17dd0f649b294ac4a08b5063e8584c15e609fd06825b296894a1e130b1682bcc3fea1dd4a252cb9c41426162cac52c5cd4ac4a1dad064e85f742cba4f25063e97c9612b238c0b792c2cd418f94f258bee8b9c412ea08fd0fbe8b4caf64b17dd063e85f543c860974b992c2b3c10da174eb192c30fc10da175ebe92c5dbc10da1e6eb692c357c10da1fdeba92c308c77b1552586008251c51820b46bc92d449414120cfb0b9d82d1c457951258600833c43c82163b0f1d87dec63794e258bef821b412bd56258600858ec1a4e0ca70f208233419e215acb912c799c1ace0b670f1d85cec15761f7b0afd832ec89e1542585e3825d2c84b22f905ee510964e620a62bc12c20044e0a1e810ef485b62e04b51c52c6254096133a59d8b012c79043dba34e10b1d57f162c760cbb0f1d82aec3c0e161738e251f16d8a21608bde2c30043c82308904f852f1618021f3b0583879042eb21fd8bee2c2f742c7a0d5f1fd6825daeb8b0d0706b399b12cb8b089522e2c251c168e59c58f1d85cec3cce56c4b8e2c2d9c998951c585d896b12c38b15bb05d0507163e56166b15d557b163c120ccb06159d0e2ed8b46c50f6955b161a0e66c58f0b933128d8b1f8b1a9b8f5dab58b16093562c7dec15f616fb0f1d822ec15761e6705838345c998b17dd1be09c14415a61fd90641831f2b18b0d650fff82ec42c121f7b047d833ec15f61e3b069d85cec1176163b04c38799c162e1ffb044385e1c2fce169705a38319c160e08950f529a91413ca09453ca2821942b5d7945b89c87a341aca09453f229051410ca17aea0a2cdbf4dc897e45843282cbabc8b08b505d05b916ec8a08650f975d916b48a464504329c9228c8b60b911895e916166a15acad22cfb6c15ed6a45840082f743ffe44450474833a410ae0a4f05e787f3c2c5e09010b808d98a888b1fff234287afc2b7e16ef064f97a14870a098d056f95e143f92089105c6879daaf0b17dd04e982a74113a0bb30532823e43c0a0a050efe8344a870b09d30f3282ecc2f66493911c4926143ffe1fc9040891de413220adea4c2c274c3cca086505d9823e42ee61e04af42c35943ffe0b790f3b87c4414327ab8a342c3594e2721e8d318282de4fb7267b93bdc94c14eb721fc92a4287c442b6d74858f888365aa90b1fc90f6e99bc43d3a17b32f828234c15c60af30bee85ce414463628af82c7b4c11b60adb05c58212c13b6165b051992c1411460ba2a582c5f0c3b466bb8a982ccc04176d6305840082f74b20a0a950b4a87a542eae1df7043785a7c173e6d78ac82c2f743da64c050f3182d8c10660b3706c78774c11a608db066d82b6c1716178b04258362c1056096b06659d6e43f921f112a3c82ddc164a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1617048b878ec11761e67058387f641072741d8f2c82564bc19641d9d0282eda883b21a304e95e07679162568ac0ec359416f22bd90f5b832943e2256b906835ffb6134615fb0f438779c1a921ea30b32831e28fdb17dd0fff9abb42cde089f054f8367c10be08bd0f5e8594c17ba1fff04499976416a6702d2cec9cf64d29a1e9d2bc68778c2cda0d3d0b5a91d34153246ed0b9d87c5c740258cca376c268c1a0e08e710cc5abb63c120d650bee8274cc6da626d0f618570c136615b3069f9c0b4112665d905a996764e7b2694d36a682be41512578d0ff282d24107e272929d8960341aee0cfb0b9d96db62bf61e8706a4859942ea21678b1b6c5f7413a61f63047185acc3d66173f38168200418020bdd044982d4cb3b273d934a687a74af1a1de3051f834f4a762474d0bcc960343d021f7b04a0878ec3c820ca70678826b2c4db0bdd04e98268cb65a1615068a99eb4144a089305a99cf64e05a694d0ef1834f42ffa474d054c9e0b42e761e870ef38e662ef5b258b1be09b832cf5b0d6528169aeb4ce595badb9728e802d75b08010600878241aca0bdd0bee8274c3ffe09a304499976416a659d939ec9a534da9a1e9d054495e343bc60af905a4859b41a7a1fe5061a85ff48e9a27290fa482324fcea0a990f408d59c12820c8d0bba8295413ea1dc321a6827b42cee782d0b9d8321c3d0e0c670ef385b743d461e790ae882d442d721e410f0c9dcb619763169063e59cb617ba17dd0fff90cb2b65b0bdd0bee87ffcfb9a702d3b1690cb63e7e1e3f39128224c16a673d934a695e343bc617df069e94ec42ffa474d2c06831f415320afb045d87864160e15d8bb16c782417ba09d3044982d4cb3b273d934a687a7415121de305a4834f42ffa474d054c8c44c13da1edd17489e0b62fba0d0706b38df4c2bb1702d86b2940b66ee240cd0ff2878241aca0bdd04499976416a60c6d39ec82a243c4a17790ff19b6344a061fdd04b882162fb9b09d30fff8268c3f8a0825051287bbc2f120cef044a8224ccbb2094705a387d1cb3b273d90f1d85cec15761e9d0b1d87eec150e09e7067d8341c2cce15dd2666829b412de1e4d2f9287a8cee694ccdb4a696034af1a1f6eb266c7b743f4e59c5063356336cf1a16651ac9523361b0e1f87047c85812c19b4cf10ee85033617ba590d2fa6c2b64ee9a2f8aa7a6c22a43cb9774d840082b645c52750ca3a6c20042d0a09030f90835c2969b082b362682e2c2f8631a2a1a6dce6462257d4d8f499753611465024b6a6c20043c124f8d044285c843c52092d06b856536e7b2694d840085de49f1a08850b90835c2829b1efb0afd878ec2e761e070b0b8359c9989664dbfea946c28c9b3b8b0bd883522b49b0acb17bc8592c1646095b0631589361002487113828a73414b16c4d85ee820ac18560b8b04258316c3d36344aac26c2c8c1a79684d9a2082252909b08010f048359411ca17a5054487b8413c216d0a7c6c35942b4a0c84abc6c2f8c16a5678d84e9857ec18ce1f1706a48fea43db9738d862d8596c1716084b18a982b6c16a56d8d86b282f74112615a50642831ac17160c5b046d8298c2cfa0b52a8c6c296cc5720972a0c6d07a495197e8d8595831ac10b21f04a746c2f743da61f530469859f462a61ef305d15aa3611aa0b74a546d7ad46225728d860085f7416760d0705e38359c18fa33c50f21835d43e6a0a830f2085f042fb1688dae868274a911b17b10438942361a920b710f2050236881a163abf86c7cd43c815f0d8b04828242f626e74bb86c22a41a91570d8aee85c746791470d84e98799c1ace1e3b0b9d87e9c2bf61f17138885774ba1b171d058e8ea441a91750d84cc87a02aa1b0bdd0fa98234c19263868ac86c200418c20b610f405c4362d261752a886c30042fba0b5906ac97836fa120c7cb706c5f7412320d193f5a55836171a1fb6b306c307c3f5a0b1ebd06d90341a915a0d8bee85e4c1a1608830ed6548362e460c350b465083614c60c630fe1942e2d81b175f0fd682cfae81b0d5f0fd6824fac81b1efb2206c78ecf01b1f7b26ba560364b820c00b406c200417ba1ed3054a85a5410de169f060f856d46fae16eb04f5857ac1716084b06258276c2cb616db1e1154fd613e60a32b1fad81d4112943f58ed789594127d5df5869c82252dbeb0d6505bc8a4b48b620c62b2faca8042bb145f58f698234c3ea639b304f19c7d63e263048a8fac20d42b6961f585f18234c11b60cdb0b6d82e2c2f160c4b06c582eac18d61e1b054d821ac1a360b4b0af5877e413f21f79307a913d411be1f4d042a8273289eb0801151c85a4c2e821e810510858842d0960f58400858041a020bd706708a8e29eeb673128585ddd63f864938abbac29f418f967758f269a9c44ad231c70b9d82cec19f623ed1385829ec6c4a36d0aebac5cecdaeb0cfb26bac31c42c1175758bee8341c1ace2ce32f928df4ab2eb0801243889c1413323378a8bac318c40926bb8a0bac5eb47e597e75854985e6412056e758600821c477161e4106a4826843df616750f1d85f347a657275860085f743c8209a1261a5f1d61802098105e08cf142cea0ab50fb882bc496e236531da25a1d61466089305a95c1d613a6169d1301581d6c6e209d2a03ac5994435608950f6e93ed6bce209d2bbdac5f742ffa0c93063e82d4c15aa0ae3051652ed63c120d650fe18298c18b60a5b0f2d82e2c2f160c4b04158206c107608eb0544825cc3fca0ae30fa4828b43f2a09f4bf5ad2f1418f95eb586b285a241692088b3f9a55ad62fba1f7d04fe820e2f56b1609047d833ec1a76173b0ffd8319c7c061fc8be5acf1846bb15cb5840082f7440662f85069e82b642db20b9917e9562d617ba7825243889c14173216d905f4834f2fe6b1f252b9a57cd6149a0c30b79ac5c6c7e361f1abb9ace32c18015735b8129471481aa533537ea56cd6e66a165f04368777ae66b1fad1ae254cd6ca6a15c90b0487dec19f61e3b0b9d82c5c168e5c34b29ac274c946a6c35044a8251c168e1f470f1d85cec1576) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec904045188e100209d304f6857b43bda0bdf042a856d43faa1e213d8182d042e825ec30b0a9608c2eda08350b1f5608e1aca0bdd0f69820d4186a163f22e19083413ca7943069e82a6c3d360b8b04258236c3bb61f53046982c4c3dc616ad051985a9c11260abb04d78791c2cb20af105225170e17ba0c5b052d82e2c2f161e1b054d8346c3e9a7ec39f14834f2bd874cc30f6e87e9c18ce1e3b0b9d8329c19f64ac305045ab0eca860d64a561c20043faa1e21041a9ec0c2c7e09413d3285ab29987176d0b1f9130cf17a51f4a261c359413ca7a7d28fa5a30e180217dd057485ba43dd21dcf0517834bc197a09bd237685cec2bf61e870f8b8e804bd42581d06a4859942ea20878a1a1c262c3dda75c522e290534bf8a44033abe5950ef17a09e53d3e5e50e2f865482aca1c35944ae27cbd04f29cc0aa2870c013a0e85f72828709d30fe282094184a0a2505ab857dc129e166f05f78207c16661db70bb49610c131609c5044a8251c168e17470f1d85cec11761e6706839deb2b0870d650bee8222ccd06164504f282514f17a172f32c1833b418e216090fbd823ec15f61e3b069d822ec188e1e670bc3828143c0a1dfd3706827646ba65583858187e12cb071f6f042a856d4d90637810b9d8321c3dce17dd04d182864117209233a8185bf4affa0906b341c2004f4fa4b030fb7821542b6a1e210f62857c4f606094132419b20e2eda083506775d20e2f867774aa41c578c429164838600820d419de6f030f20858ec19761e3b055d8781c3e0e0b6711895bc0e16a21e590678821e414126c5105435ec0e10020ce11abc87a0296071ec531815cc0e4ae253bd303e58c0e19da440d34815f40e18fa09590fec8340c18f1750384d195ad41245650384d1821e42cf209590f515a40e1802163b0543935d411f60d3b04439d80c3c820b5114895d80e2c320b110f9c5980e1aca6d7d05f282794c0056a038f1d85cec2c766202a901c33b4e1396203867d9603284073a01220682c5ab8070d07047385d0c3bb1740384e987f14104a0894a201c274c13da15ed0ee78227c197e16bf32665800ef4fa6abca001cbd8c3ba17ffd864396db4194a1f11055c5dff62e760c86abfec34ec2f0e4c68a3fec30041412160922b892c7297fb170305d05cff613a62bd92c0e8781c1a0e1e3b0b9d87becffda5b6d06a48282cec7179fd8afd82d1c2b4e17a7063393bf4bdfa0d490b32886aabdfb1689065298fd29dfb09d32c6687b742c661e651d1185a72b5fb1e090f698274c3d5a15ad042e87e7416260d4905d982d242f660a8905198228cabb178fd84008359416f27cbd1e309ddf4f17a427d0bda82ed414aa4f7d859087a02eefb0d650bf28c16413b617db05c58592c119616eb051582744176a161105088f782dafb30f7355e535f610aa17b4babec5cec2b4e0c67353e515f610024a8d067685db418ee0a77042a856d43c421635329e8a34c10ca09b713c28959441a60858bd3ed5cf417b95a7d846085df2d4fb0c012d5e97ad4141245712846509f6f0fa27290415830ac1716084b0b758316c3d367404bc3edda743da1587d84c887f22d0fb08010bda82ed419822598b03ec2f741b161f8b052582e2c1096164b062d8236c3bb60d9b0fa9974f41a794bbdbb6282f0c5ded53bd85ee87b4c3fba51bd05c585bac18b608db046985b8c2cfa0d7d05d185ed41146295312b8546f61b162571335e827ac2bd6084b06258596c2db64e8cb35ec20042f6a3fb705da56af63dda6ac4b55ec200417ba17b505da8315414aa713cbe5ecbbdc3f861ed30fc5990947aee084b05918d6faf17b0bdd0f6985bac13d637d705c58212c153609db0b2d9bcf614c617c30fe18d36aae7b16eb04f5857ac1716084b062582a6c13b6165b0b6d87d4c927a5d3d85ee87b4c3ffa1713210082e8aca7b080122fa987d411b61eb11638524f69d1a0d3cb89ec28d4186a3cc0b09ec5f743df615fb0f1d85cec3c0e0d671be08962c3fb21e19134a568f610021e0906b287ffc3e020881064085b843dc209e10af0832242f2e0c5704ab87d5c3fae0c370f1b85cdcff3a0b7905f285b9413ca0d970bb482b1487ba65dd1d008cacc2c9a0cdd0f6b97d743f5a72e505eb50f7615ae2a493aba85cec3cf62b5d3a42830c2cbbb49dd0b2687b5cbeba0bad254652776656636f33a2e85f74beba1ed71299832442e760c3106838359c14f6167b1885878ec1a761efb041387a5c2c4e1f75226e8788c2c46288b063e82ce440e144dd8bee8274c2c1a0a0d058e9a23419fa0bb3063e879945ba15f5d85ee87b4cc2ba1da30be187f0cd2ba0b8b046d87d4ceaba0d3d0b4d87a6c2f16084b050d8776ca7ea0a8cbaaec7b4c186a17130646828cc6de20a1ab4aec2f7418360a9b1b3b83232c2bb0bdd202e85c8c11465c5d252e82e2c15363153069e8234c6dc23849066d529763da61feb046d8db8411a6087318995717643921ef516208c54ae8bb0bad04368777462260d1d0aeb5617613a60bb31ac982a942cca605dab0e8352280bb791d05d15fe76c53a559d05d695e742dda0ad6abcec5ad4158a1eed20f498082b73b5fc520a69ab14cb31739d8635829ac1716178b062d85a6c2bb6284aa6cece8049519759daf2883592ab3b489d32cec7b149519459d8bee9ca341a860bfd05ba5267611960acb05c58592c153609db04ad8a12add3b1fc32d26828caed3b08cb066582b2c60720b8b04258592c153609eb04ad8de3ac53b09a90bb48365c2da208cb056582e2c2c960a9b04ed8256c7095589d8b91830d41919489d8b8a9ce62e13b464d0b0454276171609db182c5027611960ccb056582e2c1096164b054d832ac12b63904bd8eda2342bb95b1d8f1d8289c14194b1d8bd894232e63b0c7d06c982ecac63b0c5b0b2d82e2c10960a9b0655972d2ea3b17b70f268287aca3b2799045751476a21a1fd8bc8ec2f7418b60a5b05c585e2c18360a9b040d83234186a0d3d0be18db82ec3b086504db5587618021f113d5c877442c322f62b50ec30042fba) (ReplayFast.packedGroup 6 0xa5b0b2d8796c1716178b04258312c1056086b056d823ace0e20b52ae45c5f74d2724c8b860085f7416ea0d75046a83354b1177f0d063e5a22e16ea0d75056a9bc92a11717350f205822e10563e9305c58b24abe1715fb063387c5cf63a2710ab85da42c3c9a781d33ba5ec2e3da60c1b050d82e2c2f160c5b0aed9142a86170a6d06b285d141886680ca685c9d04ea17173b2a85c2f1cca17459d16715142e18c6425105315642e2dda0c1eb485dc42c183d490b8b9d9d5d2e2170c4325465442e194a0d48b085d107475a1410b8400878243da209d10508858444a09560b8b6c8200417ba09d12cba962d4c49a08c10fee83062c41717dd050c881c4107215d9063e8596411fa48ccb205c78ec1a76173b0f0387c1c15ce1687059d9d40c80170c010bee91a8c80a61e40a7f9c7dec17f65202abf9c5fcc3d3a58cca3f9c2f74186a23f321065afce3c120d650f6982364cf661dc505e285f141aae16f704fb8793c18de0aef0af785fbc161217d3213982de499e617c3062a95bcc78c23adb13d48362aade7080106b2941cc2f6a17e50b75827ac1716084b06c58332cf9e709d10f68828444a714cf386b29edcc11c21fa92c7987794c0e558f384009aaf42dd609eb0af582e2c10960c4b06c58332c2f9638b104e882fc4142231c8bdb9c2f7416d21ec52ab98f1841b160a4b05c58592c18b60d9b069e8eb6c6635557386b2929cc11160bdd2e3985ed4176a0855052a8a9cc3ea608d30501834f415360b8b0b65824ac3f560d5b0ad8820645e114a73a0f483594128a28030597509ce2b6e7c738bb495ecab8e70bdd0b75827ac2bd60b8b04258312c1536165b0b6d834f468120c62a839c31547891607385ee9aaf42dd63c7304f55bece951a37813bd9cf564740157b38f628e98acf6708010f0497ccc14621631069887e5c3eee1ef705fb85c3c2d1e0b8f0f0082c041a1215f106b282da43d8a52b305bc8359417ba418d067685db43c1e0d0f042a8222cd58615b50b1a92acc1a7a5f1135b852ace2f8644251f1454ace1aca0bdd20c6833b42eda088b35618783c1a1e08550bda856d419c216350f258252c1716178b054d8346cfd855f33bc7e9980c82860d65289982adc1aee17770b3b82e5c2f6e1eb724998222cd586594305b487b14aa667533a0f495602aa670d6504bc87d942dca09e520f4915f2926709c505b490d0aa2670c010bb49e8ccfc670b310b9887cc43d8a08092b19c23ec1a76178735845e8ce1aca57d305f28c164f97a09db0aed8776c4ae20b8b0bc58212c2dd61feb062d8286c3d36080105ee8d75c1a7a0c350b91856d43f460a55057a9ec0c1842589cabe9c2b142fba09d3267182b34b6a617bd0fde85d8c3ec608e3067185acc116e1f3d0b5e8594cd5860ced30e95e74e14f61e7b0f1d85cec3df60cfb384e5874ef5a676d338698229c1576084726345db4e13460d1d046e9634c56b97ad3a8699c34c1a3a44d304ae9734c2b6a1f950638828b2b9a71fd5041a85cfca76216ad2e289603289a709a31f209634e5016173b047385d0ae1a70c711ba55434e164e17270f93878ec1a76173b0b1d87bec11f60d4704338569c8ff95b5386009654c3bc20be10ee8879ec2e760cfb0676935d2daa74553063e8256414f26553868187f628aa71e192b5a832e2b2a709d33bc9827b43bda1dcf044f832fce4a57e53867685b74dca71fa706338299c3c76173b045d858ec19f6097b194585822e4a717dd0676831c42c121f7b047d82bec3c760d3b045d8799c198e17270583820b4185a15fd063e8f9c43ba940538f2c82d44f05a1fd90681879e2ef270c010bee8274c2be20ced2b49876f4177a16c30f618570cfffa173b059d85dec19f63b8b0b0482824b01a464d0438827ec4a821e41069d9176416a216871fd557a4e914608713ffe8ff442c115693a101820041aca0bdd0f699b78c2ca65ea10fb285b9413ca6ac32c8987884186a7b0305a0835042e825d13318985f0c3f860d3d054d87a6c13360b8b04258312c3f560d5b046d8776c2f561f530469828cc3fc60893136985be2c6270ba3058685c34c2b95d13862d8596c1716084b056d87d4c11a6766318a95644e10020bdd0ada8315414aa7b030610828842c426a13062d82e2c1536179b069e85c8cfcea651cb509c2f74cfc677e3069e82a6c2d36099b05c585e2c189608db05358286c3eb617ab0fa98234cdfc6401305d182bd41919401398998228c13c63a28b7f1d17d44f0a651cbbf1c5c8cba7a3988b3f1c2f742bb61ddb0bc58212c14361e9b069e85c8cb13a0af505d15778e2d5a171eb6f1c30042fba6ce321a182ba42dd21ee904de8af64e7fa1e070583908343c7608bb062d87bec15f60b8b0b04828243c360b1b0bd8879c42e9a0d490fb89d8e4139e0b13041a822b2d9c768c325465338e180217dd0af89818c132a0d9505ca85e5410fa0cd7044f8367c10be08bd0f5e8347c10aa4762bbb1c20ac13b60c3b2d7e51d8e10020d650b299ab0c2b6a1e213d8185d04bd0209e53ca19d58c106a171ebab1c2f743da6176d3331830d41a7a0a9b0f4d82e2c109608db0eed87d4c11a61ee305199d98e4f32089304575998e15163a01058b85c5c3e2e0c970f1d834ec2e760abb053d87dec154e0c17237682fec141216590fb88294c1a9216ad0f8882d741861606386008594cd5866ea304208778417c217e10f24834dc116e09890eeb8774410aa0a7b0b3d879ec12f615b50f1d834ec2e7608bb0f3382c5c110e09a706838299c740208350beb85db4e0ea0aa511895ba8ed18646233551828fc107e3a62a351c5864162216b8ad51c24644d016aa3840085f7413a608550ada87884f606094105a085d04fe463a630b6187b0c2b86173d055e9228e18027ffd0b9d82cec709a46ecbf91c5f7413a61f63067191c8c2eda08350b9f51c8e106a173f06b282f743da60c3522e19083413ca7943069e82a6c3d360b8b04258236c3bb61f53046987b8c146608930fd78596415e24a28bf11c30041862083106a8832841a92))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3305b482b141aca088b235d8594cdd7679bb06bb54eee18021f7b067d878ec2e761efb0f3d830c4106208910b888ec02f3771eb9129985cec16760cfb1b89917acafd679d332f5834fadd770cd12d559026c4e5253db301d51aeea976163b059d878ec2e760a271999820fc18da608b1bb894cec4a660d76ba5dc5a843c8154bba04d8ddc4de760d771b898fccc14f6167b0f1d834ec3df60a870b139dbaade770cd1299d820fc3eaa1e1d04068589c1a7608672f1d858543bb9533b86369b4ec867708d30f718578c92716d3b846d82b6ca2760b8b042582ac419620d8b066588c144ce21ed0a89dc236c7f120b8b06c5899c2bc771f550f0e82034144e16270f1d834ec3f760a870433859e42dba0aa93b9a588ee13a6583b04f6857b4c87657cb0b6e85c54ca55643b8f8a82c54ca560adcac1dd14ac162a542b13105c0ee16d21ec50504580ee2fba09d339d587b142d861ec304e18570c1366173d055e824cc3e660a0912209986aa7b717dd04e99ceac3d8a1ec30ae1826ccc3b6163b049d878ec1a761fa7043d85a1ca1361615270d5876e2fba09d339d585b0c3d8609c30ae185cf4157a09330f999986ab5b7094f0ee7828bc1a5e0ccf249587b1472e57cdb8bee8274cbcb61fc504128289417de081f05b787b14aa16173b064387a1cd2b60a090b049cd6c2c760cbb0f1d82aec3c0e15c705b397c9418fa0d4335465cd6e8ab60cef36ad87dbc10e2712b33285b56e1802417506318348c583a595aa2adc300419e2595b96e287902d2b71f7b057d878ec1176163b0f3385f1cb9155e5ba72d85afcf6354e5b860085f7413a67b1b0bb187d8c11c60ce305598577c3d8a569b2fcd828243ef608fb0f1d834ec194e172721c5828fcb736173f0ad6826b42e6a085d0f208335493355f9bbacd85cfcd73608fb069d85c9c87160a3f2dcdc5eb49ee96b9b860085824bb360a3f11c09a26c3f5d7d9b8b8e87772bb37665121c5893843b8d759b8600833c43ee21e41066a9266c5b71699b85f19b6aa93371f7b047d878ec1a761efb04138589c1a92171d0b48892c2ad37163b049d82cec3c760d3b0b9d87dec164e1fa70523857ec14121609284d8585487160a3f138987ebcd1361f713eb85a26e2e7e17ad384dcc26c4ac9509b8aee822a47989409b8415830ac14560b8b04258592c18b61e9b0bed8a12af63717dd04e989ca4f75616c30f618270c2b8609b30b9e82af412661f330f6f87b14cc36791b8b1d824ec3c760d3b0fbd821ec2d0e0a09270d858542cca3cc4a70dc59e4583a172904685986e8bd6095b0b2582b2c8fd61615320d828242c1257eb3935834fc2e76417505e399944107d641b860087dec11f61e3b069d82a1c2c4e1679063c82e44154216d10f208204419aa0a0cabf5c2824acd61608a3f5d77ac2e760cfb05e397c3414121609041f959ac82ea0d3eaef5c319ccf161ddd069f87874cbd74175041f517ae18c60a63367587dec11f60cfb0f1d834ec2e761efb05438589c18ce76ebb575877742bba171d06a485aa473156aeb8600858542cf20c7905508790419aa1e9105065b3ae17ba1ed3050485824e8d61615393585cec178e1fe7050b999441a26083f2b35834fc18a617ad053f99cc43ea61e7f046d8336c2ffe0b8b0bc582aac3bd6085b051c85dd43f7e087f04bf835fc16fe177f0fbf823fc19fe0aff0b7f87bfc13fe15ff0eff82ffc2cfe167d0fd98208aacd70c01067892dc43c821efb066a87b04b639726b8afd87a1c96e21679160e831e42e52165934785d1ae90d6173b0afd8319c3bba15dd0b8e9dc3290d7177b04e382f1cbe1a083f06009f1d4114617230f208defc19e217ad069f5eeaee7560cdf35d5c7b1497577f8b25465ceae13a61ec52215827b42bda652b0b6e5b6aeed16698aa6d5c359411160b453cd589ca4f99579ab8415830ac14560b8b04258592c11560c5b0fc587a6c2fb6305906318298c17ba2a051b02921c2b55774ab0fa1824dc3d1e0c2f0ef78267c117e0bbf0b6f831348a5574ab86b28222c8056482b139498cacf05670aaa455c23e498d170ab840085944154616d106a09db2c3c42162138e5876e418720aab0b5582e2c10960c5b0f4d8bacc18c5632b8f0487b4454421f9105449b92c78422eb31fa4594aeea160c66a295dd62c9256173b05e390b2a92571f173a155c4ae180217dd0ae385f1c3f8e1e3b045d82aec2c761e67057d85c1c3c820a090f509a4e43fb1722bbb9687902a4573169065d588ae2cea15c705e3878ec2e760b173a15ce804be15542b8f7d93e2c2bf5442bbac59572af057270505258cc1451c1482b8465886c4a0570b8b054d8baca80570c2b24e58bd82bf9709d304a78773c1a5e5628abe5c274c13da15ed0ee7832fc2d7e0cdf0f6e831343f4e0c670f1d85cec2c761e672ce55d72e156a1674aae5dfe2cbe16470d0b9d9672e178e5c8ab4e5c30ac9397217117595c72e2b561dab0bc58592c17d6161b0bba95ec29d972f6113945db2e10021e811abc82b828d970afb27455eb2e4c421efb0afd878ec2e7615c7059d90b2e1ace5c8abe65c200417ba454b2ca5827443da24b4b052882144dc963cb93ba585c8c60960d3d10028596c3d02084b06558b8a2ee97080106318f5dc2cb61e810425823044aa54b4b84ed8576c3bb60b8b0bc58212c125608ab0b9587e2c3d363cb92b055152e1196509d204e5652e3da21e09151087e44dc963cb912dc8fd2478420a88b725c20043c121e9b06cd8212c2c960c2b052582a2478421e80b925da12c5d66624b8fff82d3c14de0c9f0f4f85e7c2c3e0c430f628307c189a7f8b2dc55a12e3ffe2eb330258327aa0972e630ba95812e1886590aa025c5c54ff173a01058b87c5c9f171e3b0b9d8571cca15678b8afd8319cae1a1ddcadc5c31348e1a5f0b3ac585cec178e4c8aa1c5c78743eaa1fccaec5c274c2d160c8b05d95d62e167627490b9d857ec3e2e688d13885a62e3da60c5b0b2d82e2c109609db056d9a1d2bd171f551be29ad429d1716c532cc5da2e18b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62578f34831a41a917c578bee92e5c142a09150f34831a41a921efb04fd857ecc27a1e3b069d85cec3c0e1f070b4382cec1ace400b2c0b87df46ba61f030681881c412720c78a5cbdd05c192248970b0a834548b2e163b0f1d829ec3c0e1f07050c997d28b2f09a3394b87744c19a0a7b0b3d879ec62161e3b069d85cec150e1e6704438341c11ce4167200595ad42e86093910385ca5e1802175105a8879042c3247170b9d857ec100e0c873f73835242d721df50ed887f22912f0c01388b9645caa2e175105a8879042c3247170b9d857eca2167ab8a38bc5f7413760d0706b3820e42bb220710bdc831f450e20cfd0f8387f043b6236d0aa8bc774412f608bb0ba38fe72b22f08150f329881cb82d711784e9858ec16761e3b0b9d829ec3e0e09470afd87c5c3ba2175106a483294112a1e650fdc82ecc3c460ab8a10bc21e43c7215d8ae0bc79ec2bf61f172c2e5d05e13461ec5380b8253455da0926ac0bc7f64a2860838a40bc5ecc14657017a00b8c38c55da1e7aa00bc2cec7c8a173b0b448ad729fcf17692ef387a342c9a5a3d35f993b9c3c3e15df066782dbc3dbe0cdf04eb95ecabbcf56e727739151c808e1e1f0aef8333c16de1edf066f8275c158a61e6a8f3c21946b3161e7bf7385c94c40d7ee78f3d8ad743e220c30a773c5e5c808e160eab73c23d4f1cd66e78bee858ec12760cbb0f1d834ec15761e0705c38291c16ce54e7063e82d64ab061fd8aa73d6b1c2fb964e7860083284106178e786009fd9cf4ce0b310b9883244615240e78f6282022fecf0c010420831043bc20be10bf087f842c921e49069b822dc3fa20a7b0b3d878ec1a760a870f3382c5c110e16270bee8274ca2ce0bb33333831f43cca0959043c5459e163a1e230b065059e2fba6667063e8256410f20a79060a9954acccf16230f0c832e2f4cf0c010bee94e9c132a0b95043e859bc113e0d9f042f822f44da2253306188ba642e760a7b058e85c743c3a0d870fc387f9c3c761efb060382c5c1a92688d0b3285d443d5216530f6285dc41a2648aab9d3c8174176553a7860085f748b4e0ae90b748253c3b9e0cbd04de92b1c4a6545a78bee8274cf84e42a70b6187b0c138615c30ad985cf47ea27ffd0b9d82b1c1862167b069d8221c2c4e0cb90b06828342c321e1d05ea50a9eb94e4e0726535729e180254a704e95329e65663a0127935529e3f8a08250512832cc19220c31053d859ec3c760d3b0b1d82a1c13ce0887311353c9e6de632b3129985cec16760d0706b38dc4c99f60a7b0b3d878ec1a761efb041387fec2c4e1f7504e983244bc4e0b1d0b8e9a23417660d490f3285d44514a0ac51dd85789e180209d30606827742c1a1e2305d9831741a920ca50fe482f04179a5946b113d940cec062f62be13c30042fba09d304f6857b417da0cbf0b5f8324418620a7b0b3d879ec12f61e3b069d85cec1176163b05438799c2c4e0d0705338583413ba16230b8a831f47762310b1038825643c820d03049c82d4414f155c7b6639b51acb8f0b17064b8e0a43c760abb053d82fecb20d51c7858b8325c3c760abb053d87dec17f67e231c1455b1e2e2208710618880c42c115ac7868c88b8c10714ac78b9d8341c11ce09a315ec82f64138a1742b663c359411165246ba63c2ed4cd7a3676b263c7e9c14ce1e3b045d825ecf08d48c78f0e877743f4e08670533878ec1a7608bb0b13825ec101a160d04ea82244e08e0830b5a3d4d1caa8e1ec5290154d1e180217dd04ca82e5419220c0cb6a3c3634e80e424712df5551e1a5e4ffab2a3cd74c10714547ad1e85e343dad59478448830c414f6167b0f1d834ec104e0cc70b1387dd42fba171d044891e1c5531464786769811af48f1ed3046987d4caa1a1ee338fa5491e1b1a5c07146b5091e17ba1fdd061a971cc17694c478bee8799c2ece7786b223c263454e6433abc23c20c41862171104489c11e72160c00a823c29f41a796047ae038783a808f178d35f95fe1e2cb208650fc25be1e1b1a30f725035de1e2d060c7cabc3c26348419678784c693dd28f0f0bd50f7e85832b70f668719995ae1e3eaa79870b1d82cec19761e3b0b9d82aec2b8e0a27061382d9c6f8a1f7519995e61e180209a30f208dc4c16a20a7b0f3d878ec2e760a8704f382f1c2cf233c50f5159a1e2c4e4687983087772f50f09d33c43894cc1766173b058e82cec6e260a7b0b3d878ec1a7608270b13832443c462b24bc43c7994180217dd129985cec16760d670f208dc4c16a21e59053d859ec3c760d3b05438221c3cf216a33aba8324418fa1e150b11878642d715d078eee8ba243f4e0a670f1d822ec3df6097b2c83c20c418620d5115785c41e2e760b3b06838359c4b1637c13703d450c3fb14e078bee8274c2ec60ce3129985cec158a1f8726345281e1b1a0a3505da5481ef57262078b9d8341cf80f0d6731055701ee80e0d8d219d5301eeffa1f38ba03c36346135540786c6968f2c80f08f50bc6968f4d7e55807b2dc8234ad00f1fc7055d85c1ae00f09d304f6857b43e1e1dcf05ef87b14fca54ffb860094fec2fb957fb850785e34101d47fb8b7687b14e07672752351834548ae153fb8b7488ca2c7f7084d0fc68317afbf71fff227d85eb4139e171f058785f5c3c7e0d3f0b1f85cfc19de0b692ace547ee3d8a7574b0fdc5c547402256905048fc2c162d4efb84e9857ec18ce262104f6857b415b95afb85ee87b4c11b60adb05c58212c153609db0b2d9bcf418c54cfba3bd8fccc6e267d9b1185513ee6136433abc7dc274c13da0bed05ef877743eaa1fa70433878ec1a761e670b138df146665577bad559026cf9b5477b9b898fd4c79162b30b5bddc5ec2fba09d3311d87b0c2b8615ef0bdf9d1ec2c8a0b6906b282514175e37810b9d87a1c10ca3194b8bdc35942fba09d305bc988ec1aee16c30f618570c13660c910bb497cd414f6167b0f1d834ec150e0887055c83454102a0ca517a8859e2e8f717dd04e9988ec3e8616c30f618270c2b8609b30f1b85a3c105e1e9f0b9e82af41266) (ReplayFast.packedGroup 6 0x73af0f4682e349e5e57aebbd7dc2bc2fb957afafe591ebacf5f1ec9114551ebeff1635b938db9aebecb8e098d062f5cebe17ba1ed33b578798c12c6083306c7824bc3f3e0d53056d85b6c10960c4b06658596c2bd65eaf05bb9c6dc936e175eaf57db7d42ebe4eafa03b9605aed5f4c0f235755abe2c321e193f5a51abe17ba1ed33a578230c19860c2f04cf82e8c2cb6084b056d9cb94e6b243f4ba57c3594ae5e0b7927979bcbca15e64d70f5b9882ae15f08fd0689542be3e9e1fb719599002c2c9a7502b797caf64865d4f2f860096cbc2fb9572f860085f74ba5e532f2d97c26541b2a17b738db9d9daa65f5fcb274558cbe1a061ea2a197cb38c80ee6e06ae97dd4bc3c9e0c6f27455d4beac9e6a2f2f179c73cfc5e2bd939729cd64d7560c4d05579c26c11bd7e2f8fa793a2abc5f0c010bee826541b2a0b95043e8787cf19e5e81050f5a8bef1fa5afb2fe59966418020d650bee836542f2a637705ae9a0bc128a08af0b2c960be143215d8b417c7d4ccf0e0b132ef1540be18020d650bee935dccc1e450f3f679967415d21ee90fbb8793c185e0b810f5b82de4a39e69cf047a9f73e3d8a2bd936e7c241c9b9f0d3b05dd8221c2e4a355906c887ce2b39f3973227b5a73ee39e49cfa6fb96b6ae39f6af71e305473ee71e5adb3547937dafd9f0c0106b285f74132a0d9505fb831bc133e17b705bc8c3dcd5ee7ccf050f9633c859f78cf0f0f5f33e1aca3c6137c392fdce09e4ef73b4e876a4dc9578cf8626988aab19f0d650f6296d3ce19f0945328e5433e168609750be387f1c11760abb057d8245c2e0e16090b698301410715b4f86b28222c54e61f532e3b99e1c162608af0b8f85c942cb20af12fbb5553e9d96640eb2a7c2a6c63f20b8b04288f38ad29f5e4f05c58232c18b61ed12a078214463f15e4f86c582a6cd9ee3a492a075593ee09e499d377b8200417ba1ed1042882944dc96584f05c58316c18c6304b0b9185f6c1a7a164b25de828ac971d584f84008362c10564b8eb827c20041aca1f0b0bf28c164ed8a09db0bed82e2c2c9608cb05159ee3e3da20851052892e3eaeee1e80b9c7c3594f97a458f0bf28c16413b617db05c58592c11960a2b20855163e3da655f713949a63e10560a2b25a682e2c2c960c5b0bed8d62abd1f2bc105e1946329d1f08010f0485844159216d13cdb83084ed956a8fbe479cfdced3a688f13948c3dcfe1d7c8f86b285f9460b209db0eed82e2c10961f8b046585bacfe1d688f8415830ac1716084b0b7587a6c97ed7f0f8bda9683c17696f0f85ee87b4c11860cc30547825dc3f460c5b0b2d8256c745a0b8b04258592c1ac2082b04f582b2c6fbe17b4aa87c35941116295aa287c7a34f6ee173b059d82f1c1ace0b8d0bdb87adc6b72098d2e45821da9c1f0bb11a205d83e2e3a0ca50fe45983e125e1f9f32ce5e83e2f627ab4ad07c200413a240f70f685c83e10020ccb061587b4410a21e813e5a95dda981f1f7705fb90632a81f387305ee5903e10021e0906b282a8c5ec221b10b2885b442c220a1105449db2c3b4a16211d455dfded5ee2670abfbc5bcc112608a32bf95efde16923b2eadfbc5c74194a587ca5fbdd31c17b973f786c58292c1716164b0b758316c1b367404a6fbc7d3c189a0cceaafbc7b4cf97a7ef705c58232c18b6410b0531828ac969a1fc31f785fbde105609db2dbb5bbde81362728a77bc2f74d0fa66bd05da82744186a32b104655abde1b161f8b05258f5dc1716084b0b258316c71ed6cf7be798200299ef1e6705839605aa9ef1e3b0593593deea1644f785a38319c4e2215dd04e99842c75a2090b1111503de19824f7cbfbbc9ca482155f77843282914112a2191062355dde3c120a8905c68f082f6ef492b15ac56dde3da6410b374e8c0e2e6ef0c1304099cc72c6ef0c010bee826541b2a1675050f535de19a271b720bb87d3cd4e2173b068382b1457b14977a538832442cf638610f9c505de180217dd333b826541b2a7677ba8e8ca64143d6677856293eda8cef5f4d05ee5e9de16ea0d75293b85f0417fa588aa93bc3004f0ee0bd906d087902b8ef578704c68a9cc18b665d9046982e2c96ad78778bee901dc16ea0d7505ec87b54c0ef0a83063e501ded27217dcbfdbc7774bf6f15dd37dbc247459314fb7988985c9414321f11290351ede18b6165b05c58212c15360cab175c54edea762580d0fbd878ec3df60c0706a4859942ea2085d392b516de3c3a5d06bcdbc20043e820d4104fa526de3c9a4d0ab8dbc2f743da61fff0b5a9935c2cc61e6304b18358c166e1f3706c785e3c125e1fef0fcf82afc2f7e15bf0bb4972daf96f164d2495572de1aca5e370b22877949a6e6f37254685db4167e0d53046d85b6c17160c4b06c582c6c2bd675d6b79bc30041a2a3a01244e83374162e1f17064b878ec2e760abb053d87dec16760bfb3f1196a8c3c814d37a0c6835943dda0ced061f8354c128a16db0bd78312c2bd64dd704ef859348aad5e37bbeb82c2c2e2a3a01058b87c5c192e1e3b0b9d82aec11a61f7b059d82fec11b616db05c58312c1b160b1b0af597f5ce06e61fb397287a344f620b3eb81bc3374a40651c7061f9375c13bd5fd7baeb82cfc2eda72e4bbebc3594111608d3046d85b6c17160c4b06c582c6c2bd6659d0bb682cfcebae0d8d13d85375e2f1a4d7cbaebc20041b1a08350ada8907c115959d78f3d857ec168e5b6d06a485d442cca5df50ee857b5e100208db05c582cac18d60ac5050c85c94b9ae3a0111f1821942f5e3979064285c8410b15cd7858b87c5c3c76173b0f039f01ac9af1fff2fab87d0c126e1e8f0617877bc133e08bf05df9f1cc3d7d5f578fff93f9c137e1dbf051b8323c2f9e1eef054f87cfca4ad4b5785498224c62a553578600835643c821fb105028261410114d57860085f741a32091939155155e4a6638110bee894cc2cb2173b0fec857643b760d671dd482bf411e20b5125fe831f2ccaf5d8b388387c5af4af173b2d2bc2cec1a0e0d672c0b5c95e3ee21ea8a92bc2b14f8ad))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f871ba5953dc188dda81a7f385ddb3503b28136069d035e5028a81b8e79593be5031fad06876ca063f5a08eee940c58dc166e5a3cf140c5f7413a61dbd0b618270c1aee164d246367206180209910f488c3541a918c81931487b73e90317dd04e985d8c19c6d880f240d4ec4b019a481c24083003890346870b936120616ea17c1041c6e2063cb21e78ec40c7b15ce029f015440c5825210223ed053d878ec3df64e8ac840c58ec16761e3b0b9d829ec2bf6083133d7830c33e031f7b067d878ec2e761e7b0418830c4c9ce172910b479c06141257fd047d71c0618020b7506ba85704e975db018600858ec3df6508cd580c30043ffe163b0f7d8799c80ee58170583822ec15f60a090b0492dc4fbf6488d0bef7b406af0e098d15399d5bc18b60a5b0b2d8796c83de499d39ce9bcd4f6160b8b0bc58212c18961f4b04e5878ac16560bab0ef58786c1536179b0bad8276c18761ecb04b58206c1a360b9b05ad820ec195608eb056283594cb7e1fe50b1298bfc3e9a82017a0087ffc1ad20b690434859a43e7e1e7706a49147c2bf6095f0b9d947eb04030bad356f9601ce9063493228f9a53c9cde4e8f05927d00618020d650bee87b4c13a6577f0af6877b41166163f36ff942e4146647ed04d782bc4141261590fbd823ec162608530f1d834ec3ea60b53215c858ec194e1e670bc382b8c3c4a1ead063e829f43e321fe30682821b43f62508b0f2f5b7fe1aca0bdd0f6987ffc3f86092506928d24c18e61e7305a982c4cc2b20af104d782a4c1a7a0a7d357f859b42d6a451f274f82864ee3d6aff8400835542b9a63bf0bbe58bfe10021e0906b282f743da667872e1f828cc3f860d250639879cc15120b5306ce8324c1a5a0b29069e879443d020b552d3e827d2aeff1e090f6987ffc3e9a559d0f1f9cb94e44a587f0ad78219415e20a090fbd833ec3c76173b0f7d8301c188e0b47044a9f1fca1720a332d3f85fcc85721e9d05a4833241a921ea905c885d442da21e76ad3fc2f742fba0b133e4c829141a7a1f592bba5f1fe3da609d30ae985ecc18e60bb305a987e4cf9320992ac3fc20041aca0bdd0f6987ffcb8ee6dbf0b5a987bc2cda43bf0fe18349418e61e7305a982a4c1a7a0d550ae6887dcc77f0ac104d850efe3da650b93396828cadb7f1fff04af9147c10da6ebeb2dfc359413521ee513949ab7cad7e16b52ae3821b43f5a76bf275f9bafeab3a705ea75fd9d7c99bd76bf97c29e87aad7f1fff395f87cfc2cee1e5f2e4f87934dca572bf8fff956743cee095f3a5f99e1c3c7e722520ef5d2fe3da61fff361f878b42f5a459f0bef856bc10ca5c3f051985ecc3f86453f047885dc4c81a0d491bc0831c43e4a173b0b048201c3ef608fb0f1d834ec1a4e1e6710b485c9c199a1fc93bda947ba8a7f09d3050487dec11f60cfb0f1d834ec2e760c4706938799c162e1727066682eccd47e0a0b0ff997ad4b3ad6a3f85ee85f74148a0c710fac9ded4a08e0c7cae1fc7c4cba996c3f8f6987ffc3e9a1e3f0b3682b34f7be50b9051999cb42b5e08650578828243ef61e3b0f7d8301c1a4e0ca70ed382334b7bd7bdf8fe195dbab7bf1e090f6985bcc2ba64ddf054490ae410520b130b2e826b29bbf1e0905a485d2411920d490ba887aa43d3a521528ba8794c1aaa15cca0efc7ffc11b2407733af856bc2cb20af10fec82824f5bf0b07045d82bead5bf0bad219d99e1cab8e2f290fff8257c2fbe096d0f1f5337e3ffe1f3f0b3b826bc2cb270df05d685db4cf0e163eb86fd357c2d6a40470fd6858fc15e2703b057d822ec160e582eb3afc274c3ffe5c7705d693a7cc8be1ded0f9f822cc2cee4d5f0fd69957c2c7d4d5f8f2f9727c3c9a652ab2afc5ad410da0bdf2f2f9c97c164e17270f1d834ec2c7608fb2c065797e17ba17230451942e41a7a31530fe1829f418aa177d0af49dc7ae4bf1e090f6995c7c151208c9262f8574c8fd94c5f8f69828cc18e24bb4b22fd2e7c2d6a086d0fd69c17ccc3e4a8cb82fc7ffc13461e770bef878fcf3a653b12c0687dec19f61e3b0b9d87bec124e094d1bf652e7e2fba1fff22cf859b4fbf672e53912936749b3f095f203b9567ebe4a37d3041c5167e2d2617ad3ea69ce34cede1723069a85de4fcea0c851ab3824b42d194e9f8f038341c160e1e3b0b9d822ec2c761efb063382bec141216092c4f93a2cb93f09d30fff827b42bda1f3f0b3b8797c3c9a16dcac4fc5ad410da1fad204f858fcb01a0bdea04fc7ffc96e21e3f2d9a925bc9519771f90389951aae3f08010f04858a414520c290b46948343d6a47f3051a9fa34838a17c30f4085de43ca671eeaa8fc5f741346632ea28fdce3cf97a3c60ac8fc7a34c23e3a0106c69aebcac19611f86c695834131a0c5f22db91fbcb669761f861589ca4e41d661fb4b7925bcb6697a1faff787b4caf0e7b0b062d8296c2cb6631d05c585e2c10960b2b054d85d6c13b60d2b05ad832ac8cee0ad90b6c98fbcb9de15d304c99ce32bfdf47b719785bfbe2bf60b470ad38319c80ea0d48a3f7c274c62e664c72e8392fbe2bba0b1d164c54fbe2c9a28f2b1f7c200417ba0c030f0182e647aee37d70eda85b043d0145efbe5e89c14e71d59ef8b8a8e8047ab27574b8f7c7fa42ef951ef98a98ebb2c3df66ef2bc3507bed31e1ed2bf77d147410715eef86838359c59c64077228e55bbe1a0e42eeb377da66ccedd46ef8b8a8e804162e1f172577c78ec2e761e07059d90bbe1ace4eaebe77c9c14feed5cef840087b4ca1720a33247787a0414b217e90b8987f8c16a548ef840082f743da60a010690822841832168d05be827cc16a5576f8ff6891c2cedf0d650f6987ffcde6a57870b368316c2d260b8b05a98276c13c60a330ad297532eadf0d8b052582e2c2c960c5b06cd9503ad2df17152dd6525be2e2a3a01058b87c5c192e1e3b0b9d82aec9fe54e6f85c69abdc4e0a4daab337d40bc16161615068a85c5474020a8b0f4582c5c2e2e1f17064b878ec1a76173b055d87dec3c0e1f070ae382b9c2d0e0aa7059d8359c17f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x907058387a8c3c760d3b045d82cf411061e67066382bec9aea7b24daf0c58643f62dce0caf0c2e4411a216d1041082844ed95f9e1db30820043c1217dd04d1b59842e7617bb063d857ec190e1e8705a38569c2f4e0c670f738779c3e2e9d6134e5ab3841a2a0a8b0f458e8043e7a16bd04918bacc1b36164b05259042c3d46916161708352410520a890b0885b44184276cb04a08364505c1c2e1fe70a0b86143216b8fe70c78e43d92dce1841c9eb7c2c11ece18bd6b6a8359c308016fb08bacc3d360d9b04258592c14961725044a821942cca0bb906a487f6416921e07058397b143c7608bb0508858ec15f61e81381d8582410424b71347877d87b6c29f619fce8782413a61e650b3282eccb19a0d490f8e981d4169290a105449ead414a2fe60edb0c5f7413a609a30f9e85af43c6617330f518248c5d66d561733087a6c2cca084b06a482d24bd899d618bee8274c2d861ec30ae1a45852cc2d5618600859e418f208953b9a82e4415420ca50b9482aa42da20a090f6e820443ef64fb523d88fe8322c31615068a859e41572816185c8bf986102216d0df30c7825ccc216d105c8829442cf20a890b328c0136cc3502b0465759867fe60c00cb30c205458c5e6618f04820442c220ab905448205410527734cd30f8f042c1290a13cfe91ff5e4c3163b065d878ec15761e0705b3a7c8384c309a305af8797c143e16d70faf9695c2e7609270f8b8e8041a9a44f6ea30dfe2cc9ed94618f5c9695c2e7617bb0afd8321c168e1f17625087ffc2ca60c43175985e0c12be0a9b0b4d87a6c15da1f6d05c585e2c109617df0f1f85d2c11961e6b0bb587e6c18b608db0fed82dac14760c2b0eedaae843fb208392f92bae863cb24d56d5d0c781c120e0b070f1d834ec1176163b04c385e1c2fce0afb0600878241aca1ed304e9828642e4ab6a10f5282d94112ac1a1048482d25a3420a330b79877cc1766086305b9835cc104616b90682823d44f15d1a18f698574c3dc6710d0fd27068610021e090f698f884909a0929051985b443da27bdf06a0824436d431e0906b287f95b94208290484835241762eaa1040476a863da60be368507aa86180217dd067c82864d6120b250682823e42f660d130b7e823c42d720a910f20772861aca1ed31f108349414661f137a50c228c133a17f2ea50c5a4c11f217530571931a3894308690b3483523f143d8a171e085823b1430bb1050c820e43c0e0b070f1d822ec15f671d8e850c81cca09590a1b912a7c843c0e0b070f1d822ec2c760afb3c7867c86ab3e17dcf790c5f743ffeeb214d9085ec42fbe7dfb3912b6c8412be40775580878ec3c0e559eed90c21b4aa1d9b21de9083523d6431fff0f7d857ec3c76173b0fbd947ec12be550f0436a64842fbee4810f1f6f486180217dd0fffba4843ee20b710f1f9f7ec2fbe08710f20b6c0419761e3b055d8781c16ce4d9f4c90c7eb4aa1de9218fff828243ef61e3b5580a2a0412bdd1218ae29995cb739e121860082dd41aea0bc135287f88618021fc7389582aec3b821707041c7388614a2b140c710c3594da4a088b06219f7132c43fa21055fba884c64aedc0c310c32d43d59fa21caa0a2a037443166305df8310d1501ea218566a288594430c4369406288613a6f3c10ee287f14104a0a250f7b8593c3bde0bef0ff782ccc18861ec55a106b086168e55250b9d821c4b0a9b421c540876ddfa821fad0677a9f0411ea780d0f1d858ec2b761e672c06823ec19f60afb069d85cec117608870b73879ec160e75031871830042fba7603045c82ae43c821e190ae8833c418fa17592f2269f0616de164d2b63baf042c761e3b053d8d3b3d7830c0137818790397831fa735018319be783b5c124b7a4f03a7830d8b3b0f64f063d8a710af1e0c7dec15f61e3b045d858ec99edbdc18f0ea9603bb8315fb0633a3203db830c4333376b706123a095d27ec820543d51b5c18bee87d0c2d1e082f0af785efc2e7a0abd0b29b0703b383451f1a1c82a6c3d360d9b05c58212c2c9608cb06158292c78c27f76e0e0c359411160c4363a087b7c8a3e6bf32d7d835dc3f5a0d3f04d187b14f3a653b1724087dec11f60cfb057d878ec1a76173b045d87bec180e0ca70ffd8331c2e4e0c6705838339c2e86dcc1068e94edbb983cf410b0a83455a98208310b6e82aa463160d48ea60c2d7511820c0106b2820e43fb2ef410b16b8304123209450f2083564175d88c18bd8821c496e20d49382387aa3c1830c01057182d4c12320b130f20833c41b421dacf7a0c30042f821dd4e7a0c7b7410ba1fd906a485ec43e4a1fc90f2c885a38e8308f50f0ebcd051502e28106bb85c542c9a53b129ddb9203e6830d3f68a087eb42c2a171541a08faac77698341a7f3835dbfa834fe70edb6f506192a1f5706a7859bc113e0d9f0b8f8310c3f5a666eeaa0d3d34141195419a1c82a6c3d360d9b05c58212c2c9608cb06158292c4e523c610f689f2d56283085137257450613a6d2816d20857b42e1e15cf0ee782bbc3e3e089f045f832fc157e16bf0b1f87b7418ce173b05e3ae9043cbe8a814c20859db74830c4d3c7d7690618029c410ef087f843f2e0a5706ab8235c126e1f370bebaf1042dae1f5506268894378838a814c2082e5b3883e0410ee287bdc2c9e094f0537859bc3bde0bef0ff78207c19dee84104b7a2a043b6e98418fd69c6dbd0830c4d0eee87e9c18ce1e3b0b9d8799c178e5e8af020c30042fba9b8153c0abe05cf02099506cabbe06859e0a1ed7c0c5f7413a61763047187d7c87160c4d624079e06939e659cd3c0c5f7413a616c304e182d7c189a5b86cdc0c5f742d6ac38105de87d0c2d1e082f0af787a7c2f7e8a81714070e07bb021f6906a7878bccb39dd8186b2b1604192a0b4f05cf85e7c163e4a8d0b228222c3f5a680cd2c0c5934ba0dc581d0c0999bd35023e250b269f2dc3bba173b0fd38219c19f61e3b069d87bec2c4e6b46d0c0c5f7413a616630fb18338c171e17ef05df85cfc1aca088b0fd6b6a047d56550f0fd78591418e2) (ReplayFast.packedGroup 6 0xc010beebf88582620d750f1d826843c0e1fd9041c82a0c9aadabb18bee8274c3ffe1ec30ae1826cc2b661f3304df82da56d620d7776d882e34d6f60c7ef6d8c7a0c3d8a85b105ba835d419aa791b0600879041342e1110504616c62b8e0bc70be3b06c43c76173b045d858542c760afb05049c9ac2c1191b18f1d822ec2c7646cae0d8c571c178e17c70f1d85cec11761da7063399e2c15f6d5410aee6dac63d8adab129dd9c0ec2c1223ed053d878ec3df64598ed58c58ecd8a20a09484085823956316dd0f8a82b73e563c2b10ee2827dc3c9e0c6f05b4914ab8563acb10ffb859bd782263770f8a8f2649df5acb186b2a82c42c8a094552588300414820c494f88692c709620b692d6d612c73e220c0104e987f14104a0c250b979a56c16d2703b0b04823c43f6266e70f20682c77e62178f049787fbdaba1bf3184e9b38c43f8a082506128289412ae1ef70afb8253c3bde17890599832cc16d29e316598876dc2be20b8d2bbd831fb9663695b7f1885c54aa16173b0f3d97cd4106217117498878ec3c0e0b870ae382f9cd70e1609050488fb4c9ce54e7065d99b9c1a260abb3de28581416ce4d57203b8d1e3d2630c010b1d8799d82621e41203b87f1c15420abb0b8387f638263163b0f339722bfc630ac53a018fa44aa159e3186b282de4b94e1db6e718c30041acaec3105bcb68c414820ab70bb4b18c694e21e7b0b9d82b14eae9da31860085f75b862758b249585cec1a0e0bc706b39722c15d216e90f7487adc92ee1e150aec770c62ed21eb738bd7b0c6180217dd6c1882ba42dd20cf7621887c54162a3973277d710c69256173b068382b142bb1d8318600b574414621e8f0fc0ad7442ed290311d00b7f4320630b170f8b878ec2e7615c706b3901ddc7a1dfd1cde88799c12ce0d670f1d834ec2e760a7b0f038571c3d8e27115ce8830c42fea0ac52f929d72b37a317dd203bb8f443f8e0abb0b8382b15a7a35f2514b4820e3c7a317dd05ba835d411aa0c7d054182b143fb20d070b9d879ec4e2217f506186d74752a20ab6eae8deb2cab3995d18600b274410820c4142e8c77842fc2a9d0dce8c274c18ce1f1725f789c4353a31ec57b8872746180217dd05c6b7544132a0d950bca821f43d7a0b692167823d483de1ec57368859d42b8e0bc70f1d85cec162e3a01227b79b46af0e0c5b05c5878ad85a2420336ba85cec18e21609047d834ec2e4e082d04ae82475bb82172527ec70b461a3e7dfb626882a2c74020b5d058b85c5c3c760d3b0fbd82a9c182e0a090b5682bc414a5c4d1d0689c0ec3ef60cfb0f1d85cec3df60ca7058b82d1c18ce6fef3bb18f80c3d4a0894d068c79c43ee20af10457828642e4af75137f7835242e76b3512a127dd463c120d6505a482ec41512160904d28294411f60cfb0594834ec2e761e9d04d382d1c18ce4efcd9a8c7bec2bf61e3b0b9d82f9c919a0ae33bd785eccd315dd51f2a8831355aa1ed51a485857eb5aa30c010bee82da4ab3a0ae90f7482e04fb9de55185b4956743d8a59cf7ca8c2a2c3d165fcaeca8c7c54162ad3112a856a54618020a410b2082cc42e620849062487e3d6ca20bad40a8c2da43d8a0c096f28c7dec15f61e3b045d8799c160e40774f906d94616d28c50eb28c2c544c42e6518f7d92bbc2bf5c6518fff8325411ae1df70bfb82d3c14de1f1f064f87a7c2f3e0b69492874946cc3e659cc928e3144175a559cd128d735c7401c251a03bbb44459c5fc5184e9969252621dc518f8b8225dd8a3173b045d8359dcb218c51c22887da418ae0cf705a7a7644ccdec4518b7687d3b08a3b85105c6b4a0370a38851064a85fdd90a216ed2ace72146c83a680cc428c2b15a0a1f0518b7685db42cbdd051860085f75a7221641059885cc4116208f74ec88303c2dda0c090fbd823ec3c760d3b06538799c2e4e0b8d6ec890cec3ea608d3048782c4cce620ae3051682b54161e7a45063e74e47db22666f4ac8a76442eda2f290b2f9e91dbb230b8d184d67646109a550ef6c8c200417ba08e906748353c1202170142c8656462dda666ef2c8cb38c80ee6e0ce2c8fe6450b231ec51b317e6461aca164504a28213c6f866fb2d4c8dc6dc2f6dc991e9409151c3d1a084d2b738365b232371b7065b786462fba0b3b067d8341c2c8e0d671dd4b5a44fdde08f106ac82c0c40e23f09040475a462fba0b3b06838359c77527eef063e835646081da91bd2b913db352308010b008340415c226e0c548c9ca5b021f291c608a384365230865044a8f80c1a921751414870a461886ff10c148c21743de2adc10f6e772479c421ed0ce48c77143fde564f0edb73246101e084d7510821b43c1dd4918426ba88329230d57049b85b5c172e84918426a2a03f1230c0104e982cc42e620c0f0b048dd144a525de70fbd821b43f5a1e3b048782c3c162e6fb6ff88d9674cc3e666eef88d01dcfddd9f1185b4830052e221de10bf0bdc461432172526038b38b2e230c0125d582cc43e6256330b047ec463cce0d6705b3878ec2e760abb053d857ec197637ecd988c5da4936dd3118b9d93beb26230b3b2f7778c461b160a4b05c58592c11b60d9b2a867744616be0c4d0f6f7b446ad5e17dcd688c99c4f71dcd11ea888baccf97a26712afb7544615361e9b06cd82e2c1096164b0465830ac1496267120857a44698d20b870bc3878ec1a76163b0f7d823ec9d15e111860087dec15f61e3b045d858ec160e17c70feca92047099ce11dd1087d7b1c23ca11062f947ece496173b054d87a6c2bf60b470bd387c5c1716084b0465830ad3ec1ca11eb3085cec2bf6080705a385c94112a166506a4826441762760ede08c30042fba099506ca8227c1b3eef80c608c30042fba08f56130b6044132a0d9504ba87f1c157617071a74760461802e0110ef085f841a6e08b728fd85cec190e17251d4c7804613a6f9e104f6857b4197e16bf0fc4822ccb4ae173b063d87a1c18ce1de70f6e858545d660a9b32a782e2c119695e17930ad784180217dd04d19c4ac3c821e590fec879e43c0e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7602dc14c7b1558427402cc14c35942fba09d37724825e41af20b790fb282795df92ebc90bde87ef42ec60ce3045b87e3dec11efc98bee8274c3b7a0bbd0b6187b0c2b860d3704c785cf4157a0d7741a0bb424175a1ec52f497af26180217dd04e9ba7241b2a1795066b87fdc117a1ebd54c885edc175a086d0f62af504ccc60d1f40f8afbc50b9295c9048e9ce9b2b931edd042e9e8343e227a0ec2e4c2c5c192e1e3b055d87ded83e1e9c9eda4a8725c39291c968e4b49449fcdd1c986cbbd323239316e17a647872618aef4c8d0e4c3004166217310458836043f020ab7207393f9d1c921ec50fbd823ec19f61fad0436859343c760d3b0b9d82c3c121e16c7065382c5c3d2e0cc70b9385a5c168e3a015e64820546b261f9d2d06a1883799309d3044a879941766091d2252877541059f4c9860085f75119216e90b2b832f4137a666f0f6287eb410da2bd923768273d8fe216cec464c30042fbaff110ef082f842fc20b970f628774414f6167b0f3d878ec1a76173b05438799c110e0d0736a975d262c2a0d150f458e804162e17170f8b94fbcc815db4985d6b26449fce9191055b82e5c2b6e1eb70f62833b42eda0c77053b9e91dc62208db066d85b6c1716178b062582cac3c360a9b068d857ac1b1a0801151ca792512920c930b1a856d43caa1e810b10bf4231293080105ee834f42caa15e30ada878d43d02085905a0827347deefd08cf24c345544a1ee498600bd924fc668c48c724c7b15f121f649860085b843bc20be10fcb8355c1b1a8a4905d6833b42eda4fe70eeb85f5dd2120b96c524f492410da92490eeb749269fce9490c924e892515020b96d124c7b143ba25d750f3d7f12613a60a7b04bd878ec11760b1705339fedb1893e1096684af62548920bf70637b76234893b7890b7b8793c2bdeb049042685e342b6e0d6f27f382eb5fb127d24d824e2e242b6ec0493337ba884fa49c04985d6833b42eda176f04778c5945eaa25650b2282cbdef138b091f6d6de261acadd890fbb85a3da7128b89065baa5c4ccde16c523238251415ee8b0951b862e2619a24fe705d6b3a23a713084d2bfd832dd23220bad4e84bf626cc3ebdc0dec4c3635a501dd89eac48367d092217b754c8821b41a3e1ec515f9756261b1ab68905d6821b50312d9c14cc4ba884107e9620ccc4c30042fba09a3057485ba4145e0cbd04de8333c3d8a492b0b9d9700b03130c010bee87b151d12ce890b74828bc4c21ce89f510a74231d130c770f5ba28836d134fe74444829f43d8ab7093337833b42edac4890f5b9901c10ee2b3f0b0a8e8041aba1f5d058b85c5c3e2e0c970f1d834ec2e760abb0f038231c144e0a07059d82fed39022b0f3b8f8770c2c320bd50486712261aca9d9104a2aa2250e1236155484a3c23511316cf74848273b11131ec55b84bfc24ccde1eb7067685db42d9ed30904e77fc276e12666f0676a1c25e6120c771f55a3c262d5e8b0966b86dc261aca0d774ec882514175e08651dda61c261aca666f0bb6829dd3b2209450f578acfd161377b370c87cc27a61283413a9974c2617ba361518e68f554fbb2584d1d967f42619f228d319c29d8733a13c2917684c20fc10da8340e684c5f742f7a1fbd0b9b82e3c2fde0d8d688482eb419da176d6d40828fc2e7ee90998b2aa426639a3d553eec8ecb47d5a0a62e884f3845e9021776f084c5f7413a61e8d6f38a58242f7a1fbd0bb18338c171e17ef4540bd827b5020bad6b04c7b15d2219609fe04b50242e2a3a01066e82c5c192e666f0f1d82aec3f5a086d0fbd82fed24124203068f648278412f3c126d88273b84135b350b679a5bbf81317dd0ede82ef42d1e15ef4540a0d04175a086d7510820fba81390090b7b8793c18dec29105d6833b42eda4fe70bb7823bc2b6e316517aa895942c8a3edb059764026180217dd4df882ba42dd21f77065e826f515021eb727f382eb43f5a086d04e785b3c3d8a15d92376b1fc6160e173b045d857ec15f64db0cdf8c30042fba96f104ca836542f2a0bf7477882eb410dabd41068fa2a042f6e164d0f0f96bec3d8abef140f88359418e216090fbd823ec19f61e3b069d85cec3df60c07065382c5c2e4eb2910516820b4115e0ae304ae8251416a60b130b56707c617f64db0c0f8c251d3de20b46df78c7e9c18ce9ef18f1d85cec3df60cfb26d863bc6ccdea991067685db45d5996f1e14882eb419da176d0f628acfc3c1e0d0f187b820d42b6a1655332662bc61aca080f056b82d7c181e1f4f050f87d7c12de16d70f3782da561e20b7942788359549e2164504a2b43c4195e957131fd693c710a2c4f185d69967309e317151d0087c5c2e76c8f1442882eb4cc3dc8f186b282515c3220caed878d5ecc3f6dd0f186b282515fee20caed078ca22c6ec62e8b06a47fdc613a6f37104f6857b43fae170f0ae787c7c117e0abf4db88797c18860b694540859dc9fce0bad3fc8b864336e3931175b8c5cec18ce0b690b7687b73e6e3ee7105b4a8dc3a6e30bad3992821b51441a371b634b864386e3fe7106a98236c15b6292d05c58212c1ac2d3c0e6b8f25c4196ea97132038283d2ae3e1910b9d857ec100e0b470b92a65c49c1e0894ccb8c5c94b7ee684cd4b8c2eb59921c971cf388acfb12e30bdd0b1e878f41abe8e2106219bc3c159a0bad45107f9c6175aea213192779c794420ad6cf38c2eb58521ee71c98885cec2bf60b471310ad9c62e4a3798eb38eaec43dbd96718626ac1c3cce377f72b27699c6709a0878e338c300416a217510f20bc9c41a919a718fc6917bbd4e30abb05b3901db94e30ac56938629c63d06f8a0f938c22742ce27794e938f09c4aa16173b0afdb128384e3695b0b049542c2e7615fb5c38878ec3c0e15c74a3882d9c1576d471865d93a2b28e317dd203b82dd41aea1fd9046a981db70e31e676098901ddfc41e871d4408282350e3f071311da21c614deb070f838c593cc475b071b11d8274c12921fc5041282da5bf62098b0ae299713bf630d650445bcac43d061ec534ad858241412) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1210b1d832ec3c760abb0f0382d9c10725f25598c609663c9a1db7328189ca52bc2654ef62ce59c416ddac59860085f743cf615a70633820c418620b511d34834ec11f61dc70b04828243d820c7111f687dbc2d3a163b3efdb2ac43c760cad0463930d380b30b696ccc60166158ab118ffccc7a4de941bf998562b5183bf330c010bee87ffc132a0d950b378227c153e0a1f1d6d82da51b321ec55e08833443f1ab11906b28262c74024203058b8347c3c761f7b0ae39c0ec12ea1e833337be9a42f5a27290b8fa574415e209450457636662f6e17693b3b6d66613a609ed0af6859dc2ed21e4d424ca26642db9b999eb28b6666ab3a1e830562b49a56231c999859d95bbb13331fa778ccdd34480edb19986b282de417ca1f652cf7afa6503330b1576a8898837d33559d0f4182b15cbd1ee9984e9827b42bdacab0c74cc2ae41172161906c875a67e532163b049dbc9843c760d3b0b8a87a9c3f4e0ba70aee877743cbad2990b4e7ca6661c63a516f8c74a662fba163b065d878ec157615c705b39a22b793309a30462a4c442cb2173b0f3d87a1c3bce0c790f519547cbe4ac3191c208781b09331e4d655887e9c18ce1e3b0b9d858edbe31c8999959bec447402407705628dbcc75e65a570b9d879ec2bf68a68df8cd1bbd9c31df19860085f741a0e0bc706b39e9db1e33173b7b8cc31ec2bf60c870f43af983ce331fff0b2b833dc129e1dcf0be7828bc1a5ecb190f62a2c6396338669622862c67f2a20b69588c6cc6617fa0c7ce98cc24ddd4d193198f1d82aec3ef6d470e18cc30c4106233d33403b1c03ba331f7b057d878ec1176163b0f3382c1dbe21b5198618820c50a3216090504a420447d985198fbd82bec3c7608bb0b1d8799c2f8e40776380624663ffe866904af6c4662ca6ce18e88cc7e35eed191198bee9cddc13a5a11984008320522d18119840082a050cd2080eef0cdce3c5d661e9b74b49953b9c330c010beeba86415d21ee905a782e050cd21f4f15ec9673c120e1e4d06269373bd433f21906a792a343d06db68f90ceefa50fd28219510c93edc176da219c33493edc3f6d821986b28334416f20d650445affa43f52c01943348357c15ae080f0baf879bd1032e671175982a6c1b360b8b0b258232c149626716e48620663d1a7b770b9db29a4b23e666ef00cc7a0dda220838e00cc2e7cc83a430b060f6ffa6d216866906af82b5c101e175f0f37a34a43d060a431759b6a443d361e8d4cb461fa6192a8669050f6efa62d6aebe90637adba3d7d3cbe905fbadba397d30c0106b285f756dd20c9504ca836543eae099f0fcfaf044111696e966f485edcea3a3298e6f4c359416f21f8d0fd4b3443abd3d2815b309d673cbd31e090f698274c5d66169b0f4d85e2c10960a3b06158776d66225a570b9d857ec168e1f173dfb82a2410520d4906528225410ca1e6504db82eccafee4816fb74c23d550e1b6e9a54687a0d46d196e985eeaaba42c7a0c2f04cf82efc951a86690f41a8da41abdaae98bee8274d92d29669060085f7569d21f69057487ba418ae1f7705a782e043d6ef4e92ce78af64189a6dcefa74f89a43e9db4e98600835942fbaa769064a826541b2a1f5705fb8353c2f6e0b794474b89a4143d88e98b5aaf0443f1af7696fb4be9a44e5250cf06b28222ce19ec9d0efb4c7a0c5d661e9b0425830ac4e528c10fbb4e69c479720a9b0f4db0da41b35a769a54687a0db6d2cb690f46b6a43b6d308010b40a19a546d2174ee5b4f8da4e216624b060f9695c11eaad68f1b4f55a546d35b8b76b470da61716084b0b258232c18560a4b3e777b5a6b4aead698b9d857ec168e15a70633a6983aad30d656f38823650cd21fb7040782de45d661e9b4cb4fca45d2d3084b061589ca392d30cd15b34b85a4192a0b4f2b85645a70cd20ad6f0b4c30042fba9e690b74a19a43e9e1e4d1308679a674c60c010bee826541b2a86693b3b6d9a62fba09d34b34c5ef43f7a17630671ba4430cd316b541347e9a6145641ef0b2585f6c60b1ea6986b282de5f441ca698f419695b14d30c3115ae8772541e1d2699d009e95c3e2de26986b282de4109afa20c134c20041aca0bdd0fff8594c11160c437dd487da411d20ce9042b8295c11ee0a4f0b278353c2b9e0bcf0fe7820bc2c5e1e2f048085c0416d20d65403485adc16f2084d69b8b164300d397a977d482eb50b2216451d317bea61b1a0d6569b8a16442c8a094537d98213b2f530d6504f287b146cc6d74962787eea617ba1ed30fffbd6a42cc61e6304b1820cc166e1f3706c785e3c125e1fef0fcf82afc2f7e15bf05b4ab6a5e3520b76d6d4c359416f2084d61b87d6a63da61fff60d487d0c18661637049b87a3c185e1def04cf822fc177e1ebf05b4b46a5e35371b705d6bfc43a3530d6504bb82de4109a8970e0d4c7ffdda52bd297754829251a520c8ef754c359413a61fff7854827b42bda1fd7041b8773c113e1f3f065f85afc1a6608b305b4b2aa56a521676e554dc6dc175a1fad0436858fc17be88a90f62b2f043dba1615068a902341802580d0fbd823ec15f61e3b069d822ec150e1e6704f38221c2dce0b073a819605c8d46551f0f2082d45710188a98b269c01be1531fff4694826fc3b7e0c37051b85f3c3dde0a9f7e94879dce36e0d6905d687eb410da1e3f0bef87b14a76279d3724087dec11f60cfb0f1d834ec2e761efb0ffd8249c134637ed04a6832443ba217516338835241a2a5eb4fe94ed4a41ac9bd298fff82bbd1a5216eef694c7ffc2e1e088f4694e2bc416d2d528da94c2de50921d52986b28274d30521dc50fe282094144a095705ab87bdc2bee094f0b3782fbc103ede2905d6833b42edafd410fb7833bc16f2084d7484778a61aca9a290fb7821b5fa820b790426b6c84fbb2164504a28348c2e5e1659063c87a1c2e763780cd14c359514521db705bcb524314534fe70fd6833bc2fbab8290b8a9bc0dc852163b049d832ec3c760d3b055d8781c3e0e168705b39f40c3c3256b5045c790a61802580d0f20823ec70c2) (ReplayFast.packedGroup 6 0xfd05433485bb42dadfd05c334b8fe42daddd058b76b7e633a0bad0504077b416181ead058b76b8fe39a0b16ed5cec634162fba09d35e02b8fe42b7a16c30f618570c16d288055d0282b15e8099905845b85bb51bf1a9058fff85f3c153e0d650445a2464b5f6860506b287ffc175a1f6d0576878fc2fbe433b0bb282b943da65787539c970fc14b60a330bc5820ecf7bd8605c48c85ad5c409ba058bee8274da40a15bd0b6187b0c2b860b5f7402835dba40bb9d971fc87d7bc40b1fff04df876fc3e7e8df904af6f0163ffe1eef05f78207d38f1ac058600879ec2bf62c8afa02fa1c43ef60cfb0f1d85cec3cf60c3104188bd143e227046ec02c79ec2bf637ecf402c3345a2321f8d5002620163d1add110626879341aeed1195002fa8e43d8a165365fcbcfe43d06499d2bc3907bd37f2f7190b9d82cec19f616096dfc82ebc2e4a0a1922cc831c566a1dbf98b2c8ad0337f30d6504a299364175dcbf99394a9365f4d1f3f9fcf0b5984933a41ef478c78fe62fba09d30fffa37e42ec60ce30f59822dc3f1e1dbf05b4b58231bf31fff623cb17e43b8a0d5704fbb51e42dddc5f98fffba7e43e6e178f0ff7b51e42b7de9f98fffb47e4126e1e8f0ef7ae6643d7dd1f986b28222c1aca1fff6f3c82de52df20a37064787bbc3ceedc790b9d879ec2bf66257200b9fae32df30c016ebcb93e43bc20be10bf085924172e17d12cf785da414f6167b0f3d825ec3c760d3b0b9d822ec150e1e6704f38221c178e75750533901dc1aea0b75060a878558ef2a2790aee793e7d6f2f8f90bb482add0331f8f9dfcc87a2417120ab72cf782b14eaea173b0f3d8321c168e15a70bd38319c4e2208310aeebbde5aef260751fce7bde613a64fb50b4e8225411e61fb9163175de613a60c670f8b97edc4e21c7798bee831e43db20959045c87bf418f9eb7984e9857dc1b1217890599832cc3b6edc790bb485cedad321e7b203b948ac61c5dd79847aa35e416ae15f70b27a21c31af385790bb48365c196e0bb70b5b82e5c156eb198c2bcf65e5edd2c631055b765e618021de105f085f84172e4a71053d859ec3cf61e3b069d85cec150e1e6704438341c82cdde798600a17443ffecc79793c8223c191e0bcf0f778327db8f2173b0f3d857ec158aca710fff82b7d8942b5190f3b87e35b871f2798600b89e41662173140a8789e738f2d478d13cc5f7413a609a30f058220c3d45dc79859da91e338f31ef70b27829bd73b1cc798fff85e5c12ae0c376a3cf654480968058f23cccd8c4e51a47986b3a076388f30c010fff87a3590f20b31064782da43d8adcd8e43cc30041aca09d30fffbc0e5d1720b795c5c828dc3dde1e77052682b152e720a190b929735ceaea84b9312b85cec3cf60c870f4382d1c3dce1de751dc8774416221f110f20835243cb216650f3c82254101696b946dc68ee61802175105a8857441a921e4168dca0ae414e21ed51f44636e6180209d30ee882c443e221e4106a48796569721e790f038241c10161e3b069d82ecc130e178706b9922aba37316bb0f5d826ec3c760d3b0b9d8799c120e0c87203b8a80417b1aeb984e9877443cf251e70405834e5f8a196b9860085f7413a609a305d996174154a0b73565c91a8c1a921e410ba8ad2e42de21e790f0387a8c3c76088330e260ae613a609a30652ab2e4ac3a0b7304916b2e618020ca50f8891a8c8005b4b98600859942ea21dd105888e134842d84b9865dba9c5e4c1b8b98f2682e5c3b6ea938f45cc7ffd61721dc506abaa4e42dddb0b98fffa2ce556720a370f77879dc1ad216c54b9cbaf6480ee8f390f03a46c4160d8f39e9e885f73ee7308a30449bfe64b29997398afdbb1443bf5a73984ed8776c1716084b062d87a6c5d665786f59cc202c3cf1ab398f2682e5d97b18b398fffb8ce43e6e1fef549c856fbc6731fff5e9c8295c2c9ea93905e76f4e610021e09441cae4e419021ee104f0858dda502d5e905218bacc15360b8b0f258232d3521b9398fffa24e414de0c9f549cc2da43d8abf18c49cc7ffd2c721def0f5f82da43d8ace191d009a5bc92de0b170f8b980d43c76173b33378781c16760d670f419605b2c731fff431c87bdd7332088ec31cc35943ffeb9d90f778222db871ea398400835943f52e671175982a6c3d360d9b05c58212c2c9608cb06158292d5a21dc3986b287ffc3d8aa43904a2856bd2622dd190b9d857ed89423498d21cfa0e58873c4a10afd877ec2e7608bb06b3b0943d0738a715580bbc848f898839c2e883003e0730c01501c877842fc209c57b88680e61aca09d30fffb8f643b8a1fc5041283094144a09570f7b8593c14de1eef0ef787fbc1b1217890599832cd96b21e4d05bc876dbd7b31e67498c82d9b97b316b705db8365c196e0b7704bbae763c7b309c5689087c5416865fc53ae285cec3e2e6a1d0b6982b4c13a6911904098799c17661e3b06c98781c1072eba10fec6e76613a68f5904f6857b43b661e5f7f6cbba643f4e0c670f1d85cec2c761e6740ecd01ddbe31fed986b287a343c9a0c4d0b3b8337da23215f105b487b15b1b2088b57acb78641acaa4d92bc3b7645f4d2499d2aa78316c14b62729768082e2c2f160b6504ed858ac10769cd905ef831c5b9b3de510b04673663da67bdf219d828cc2be6484d05a985844103a16cd0b64693663d062eb30f4d8212c18568a90ec6cc30041acaaf5904a2826bdfee2dd190b0a83454e0761609047887ec43c82163b3373878ec3ff2098510296bd661316eb713ae263d6613a6c0590fe282094184a0a2506c485e2416660cb304b7b2d643d1a098d583882dbb96b30d65046c8222c2be20b690f62bb16411eade597d34b95643c9a9c910edb89ca4933a75750b9d831ec3d0e1de74af09940bcab30d652a8585cec2f760c870f73ac565e2b21db75e4c85cbc128aac58f8acc33451d31b1598bee8268cea0609230b8387df43dfa0abb0fe382dd3bcb317dd0f418baccb4ae0a9b0f4d85cec1716084b063d87a1c3bce08cb0615a0965c222703b0b04bf88416ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30e30b3d834ec110e3c62fdb2c359416f2ab250b768310c16bdab6586b285f7413a61fff5dd2b59942b7a1dbd05de87d0c2d861ec30ae1826cc2b660d3704c787a7c2f7e09bf0af882da5f2ca0b790f62b89a5038a0b5efcb2c35dd0cd20b5f0f26b59c411ea1ec56d589fff461c636f30b9d829ec2cf6097b3ce9833ec158e0bc70f1d834ec11761efb04438269c2e8e47faeb32c35943ffeca65041b87c3c3b9e1f1f044f87cfc2d7e8da505bcbce9394cbf2654532c2d3dce31f2658600b89942c8217f766d2789963ffefc65064fb4e9304cb16b5448c7f1961acaffa56432a31942f3e0bb705bcb169318cb0d650beebe1942f7a166305df85ddc16f2e26969027e1961acac5a505bc85edd0cd2e3f90fdb721961aca08d7049b87cdc116e0b9705bca0195390a16d6c032c2135cb49ffa58600833442ed2cfa506208235d4609cfa5860085f75274acb2553d2829bc2f3ecba4d3d2e1e950cd2096ec3d2c2b150cd2bda4ddd2c315c3eae1fd70f1bb2c954231cba58562b5d256231f3a5daccace970cd21e5ee9d2c2a7d0c0993a584ca836542cde085f46cc85ad50fd1bda58b2987d7c3f6e17696ba4b38639b4b866952d2636963ffe08370f8787cfc2d7ec5a4f2d2f4c650349a5a5f1fc8303b8b4be9a50ae787c7c113e08bf055fb4493d34b080178d285a041a9ef224f8d2c2f75034a093d0fcfb06950cd2175ee0d2c5ad55a0981a58400a7a9419021f57611267a9617bab6a50b1e8267d0cd2ad0506af6da970d4a0a6f0b37a19a412de16ed5e0261a97554a16b5408ca19a4192a0c4363926aa97154a0bf74e8262a97278ae7250f41a7214183e8f5905d683595e0a22f290f7682da45d66088b0f6282a6c3d360b8b0425879ac2ed60c2b1d31b6c144e52d0a51d0082c5c3e2e08970f1d85cec11761e0706b3b8063a14b0d6504e99695c2e7615fb0f8bad21451a61ea50432879942cca0caf05d983524128a17b305a48e54bce4bab254e428307b8e4b0d650b29a2c94128a16450f9782da5ef11ab25d992b4c93964b16b571fc62c961aca088b4a126cc963c928704e992ceb6c3ffedd2505fb85c3c111e168f4334a7413ba4b0c010fffb54942c820a4906478263d0cd2ed04ea92c5f7413a689250ade876f41366082f433482d7db44a164506b285d156d898925c8928573c113ed125c334b5713224b1fff6d12859157c4a0d4f791282f3b7c4bf625571287d5ca80e8224d712e38950cd2f704c712c5ad53909f6258fff876fc153e89190b5aa98962be2eac4e312c7ffc179e86690f2685d3bb44b1fff6912bf0941a9e0bcf0417bc8970cd2ad050ba7748963ffe1f57061b878dd844b86694112eb4154231fc25ee1282fdd2849dc258fffa3095c84a94250b768223b184b94250b47a19a5c7f2e424ca12c594d8849e4258b29a0465884b1fff73e2832542fee0a6f0f8f8327c3d3e179f4be285da5af8a16b55fe287a34d01a0bad330f87b14ae15bfc5dbe282eb410da660d048f8c94ccc3efc4918716df161b1a680cebe2eb414183d97c5d04282edbcf8b866949e2b6f14131e0b5f0f62a9713b78b1fff65e28257c3cbe8af0e5e2c7ffd390a0c8f0f9f857c5078993c58fff82a7c1b3ef485050f60f163ffee3f96f62a7214175a1eef0f6282bb43eda17df5a62878fbab8b16bf59628797bcb8b0b6d644c697163ffe15f148e2ba7143e8608bf568287afbd38b1fff40e285d5c3bee086f064f87a7d390991c58fff82afc2f7ead050adf6071613a61fff4b62b7b1613a61fff055985cdc171e17ef4e42876fb6d8b09d30fffa5b17d58a09b30f1b85a3c2bde09bf0b76b021475b68f04f562c7ffd658ae3f90b7687bbdc589b2c58feb85c3c15deef04f162c35943ffee3f905d685bb415da1f6d061b8223c2dde17df0f1f8222d698bbc85621caae1419a297396e28828642e4a3ced0b9d85eec18f608070b038321c3d0e0b4706138789c2f4ea1450f418bacc10720a9b0f4d8781c120e0b0705c58212c3c760d3b045d8236c3fb60c2b0eed858ec130e0c470bc382bec4e52b1455b3894d5c2c2ae54506b287b4c13a61fff056f87e3528c20ae53def828cc2de60bb306b982dcc1a0a16b90fd882ec41b21e54584e9ba51410161ff30f3c8291411e2177104687a51613a60bb3052e8788d390216b8d8a2c35943ffe15af04a2b2a13428b09d36f82a02150972d645044a879942cca0bb306a482a7413220bb10fe4759163ffe16154322856bdbb222564c322c35943da609d30b2c857643c0e1e3b0f33901dd708a0b8b06c58276c3eea0b8d184d9e91c2eca0ae55422970fc1466d7850bd987b8c3f6a0bb306a98302c3fe64d194e4097a3c2fda0c0cdc22c232c18b6165905c6bbe13508b1e8d043a829d410726af7184d92674b87e1e070f1d85965af0a09db05c58316ddf0b0a6306318770c1a4616b940b0879e3af0b1ed304e9828cc2f661ee305d98354c10161ff3268c829f4988dab8586b28274c3ffe1e77253882b7c19f297396e28828642e4a3ced0b9d8321c3d0e0b470f738779db30a09450ad7ad9c42c2a84b90b2c8dfb52d72a3b90b19abae3b30b09d3322387a0c5d660839054d85a6c3d36099b0f038241c160e0b8b0bc58212c18961e3b069d822ec11b615cb0535828ec3bb617ab0b1d8261c2f0e0afb5602bca142c2aca8529aba8ee5d67296b8e542c7ffda94215aef942c7b4c3ffe08955b3887a94c0ba15af7b9c9205c9fb1bc85853dbc66462159c858b76bd215e10ae3f90f8fb8213e90b0c9558426d2161aca0d4568288bacc15361e9b04cd82e2c10960c4b049587eac11b61ddb0bd5bb383e10b1e494c826c21619ae1ff7042fb7413c10b16bf7782682162ca6c650e042f7445ace180858fff82b7c3f1aa904ef82c35942bcae478f782c7ffc3e1ecd050f9f63c1611ea8d04fb82c7ffc12be0a1f05af8797c181e1f5f7d8261c161a6ef304fd82e6c151eb1bb05c334879bbb60b86690fdb66c170cd20d5f06b287bb411168d28f982c30043ffe08410620828dd460b) (ReplayFast.packedGroup 4 0x80f71fc8793411da0b6d7372624563ffefe150f27821bc18de0aef0b77857bd834abb04ff0aead94175a8a65670a8792411ae8704e70ac7ffdcc2a17f7064785bb50cd20c0ef30ac35943ffe92150f8f8227c3e7e0cbf0b5fa369416f216770bb482b15674a1e4d6b72648563ffe8215054f85bb50fd1821586b282f743da61fff7872b20542cc61e6304b182d8c3fde0a3d0adfb169412f20d7905bc82f943eca09e505bb85da4bdae1752e40ac7ffd8bca1ebf0edf87bbc193e1fff41328257c158a0c0106b287ffd4c4a0b795af2879dd0972c9995e42b5b942e764a710afd8321c3d0e0b470f738779c3e2ec3e52e0b87994112a0ca506a485d443ba20b11069ca99c387cb1615068aa379413a616594b5c858cc1432a3b9575c637961432a3b946dc6d7961aca1fff05bc879ddcca26256e2f2c359553ca0a6f0bcfb169416f2e4e505db6a7961aca81e50b9bb169416f20d970bb4a19a415ae2a495b72607961aca84e5040fb169416f21db70bb4a19a412de1e4d5b72c2b15adcbbc85425c8c38bcdcb32b37d88901dc180217dd61729005c2c321e196c029ea1c3c820c7d0b9d87cd4158e0bc70bea879d385cb0c010bee9005db00a173b06838271c178e0bd904ac8796418fa1e410f6a895cbc9cb17690562b5d249f6d84e586b285bb416d2866906af87d7d154a0b792bd9b6c13e1cb17dd04e987ffc3e8616c30f618570c2b661e9f0bdf826fdf6ca0d770bb49fff42e760b3b433482d7c3c9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e2f433485d3d8b4a0b790b5bb8fe58c4a176972e268c5610021e0906b287ffd122a0a810518822243f2e1f770f7b82fdc2e1e088f0b4782e3d8b4a0b79065ba19a42ed2) (ReplayFast.packedGroup 0 0x20041aca1fff518a85a043ed20a57047b8293c2c9e0d4f0ae782f3c105e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 79, 90, 113, 121, 136, 153, 155, 169, 173, 175, 176, 181, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 173 ||| 2 ^ 175 ||| 2 ^ 176 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h79, h90, h113, h121, h136, h153, h155, h169, h173, h175, h176, h181, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b39 b45 b56 b60 b68 b76 b77 b84 b86 b87 b88 b90 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xf5e0f1e838f018f60a3c023d0e1e061ee043c083d001e0feec1fb80fba03ddc3bb81bba05dc09dd807707b741dbb036e056e87370137600dc1f5d07aef03ae0dae82d700d761d5c0d5d02ae04aee015c1e5d072e032ec14b804ba1c5dc08b810ba005c1f9d83e701e74373b05ce01ce876703676059c099d07fef806707a741d380d3b0d4e054e80a707277064e044e87c703c76071c1b1d058ee031c1d1d068e028ec12383c3a0e1d8187008743838183b020e000e81ff786ff02ff407f83bfb06fe02fe827f601fc1efd077e037ec35f815fa02fdc3fd81fda07ec0bed80fb077b40bdb00f60f7681bb00bb60cec08ed0076fc3ed81eda076c0b6d80db073f419f81adb815b025b43cd81cdb03360d36829b70e360236801b03eb61bac0bad0ed6c03583d5a0eac04fd823f01ab4155bc0558395a0cac04ad822b002b41e580e5b86cb02cb43a581a5b0296007e824b707160516808b070b6042c082d0016c3f981f9a0bcc1dcd8273007341d9be06cc1acd0e660fbec1ef80efa08cc00cdc0e98169a1b7c1d4d835301534029b8393019341498049b0e26062681136004c1f8d03c605c6c07183b1a058de018c1e8d07460d46c1518391a0c8d81230223401183e1b0786038686c3705860186874303436090c1e0d0706c0c1816fa0a0c020d8303000343febf83fd01fd417e807eb06fa02fa827d07bd7037a0d7a82bd00bd61cf40cf5027ae00f41f750dba05bac06e83aea037d875f035f402e83ceb073a0d3a829d7871d031d408e800eb0fda07da81ed06ed705da01da876d036d605b409b500dae1eb40eb5035a0d5ac1568056a1cb5832d012d411683e6b039a059a80cd7c3a680a6a09340135878d038d40c68046b870d030d40868006b0fea07ea86f5705ea01ea87750375605d409d500eac3da81daa06d41ad582b50735419abc09a811aa00d41f5583d501d5436ab05aa06aa81550255601540e55032ae0a5402550e2a022ac10a800aa1f9583e501e543728172b0eca02ca82657e0e9406950d4a014ac3928112a0f141d15c1a28022a1e140e15818503f940fcb86f902f943bc813cb00f20f7283b9606e41ae505720172c39c819ca04e5e00e40f6503b20db2c06c83aca0d658159015f40cc804cb0e320632811970432003287e901e961ba41da502d2c1348034a0ea406a586a900a94394be0d24052504920092c0448384a0c240425c10483f8a0fc40bc580f1037140b8b807103b143588158b0e6206628131608c400c50fa207a2c0e88168a0345e1d44097d00be04a2c1c880c8a0a458091071141888088b0422002287e1703c20dc282e100e161d840d8504c2c03083d0a0e84068586a102a14390bfc1908090a00841f0583c1079f41cf83a0b8341014141208020b0f0207028181705020102870103016040408050002c1ff00ff2067c1bf982fe069f407f3c3bf00bf209f81ef983be01be415f005f3829f009f439f019f3027c047c803e70fbc03bc86de02de603781d7906bcc0af012f201781e79839e069e414f3e02781c79063c043cc3f701f721bb803b9c3b701b7205b801b981ae06ae43973832e012e438f81173005c0f9c82ce603381d39069c029cc127002720639e00381fd903ec0decc17b007b21dd983760276403b01db3036c0d6c82b67016c0e6c83360136608d800d90facc18f836b20b5803598756035640ab3f04ac023e8796021f60a580459002c07cce07981b9905cc01ccc3b301b320599c133003321e981a9982a6032640933044c004c87c603c6607180b190e8cf048c008c87860386606180a19010cc383018320418001987fa03fa40fd386fa02fa43bd01bd302f404f4807a606e81ae901740e74c19d009d208e9f007407b4801f06da61fbc0b690eb406b4e0568096900b40f34c1cd00cd21a69c04d01f7a0c68006987ea01ea4375301d40ed4836a016a609a801a90f54f03540d5482aa00aa61ca80ca90254c115001521f2807bd83ca01ca41653874a034a40a50125307140314828a602281c2906140fe4c1f9037920bc9fc07903b9205c801c981b200b243990199381320232401903e930da406a48252700a40f248392019260a4802490e24c08903f120f88078980e2076240b13c0310377a0c8804898222002243e101e1381c2074241a100a130484008487827070403048282008261c08080905dec3fe017e20df005f1827c007c43de3e03bc1dbd0d780578c39e011e207701b71c16e006e21d700571825c005c43ce3839c009c438e01b7b00d80f5883ac606b01ab105580158c3e6036620b31e03301d3106980498c10600fa21bd182f40274415a039a30668006887d4707a803a88254005460e5002510e28c18a010a200501f9181e400e443b23f04c800c887a401a461a900a9101480e48e04901f1107880188c142004220fe1c0fc037c20be01de187b803b8415c301700e7083380138608e0076105b0f01b00eb08358015860960066105d0c0740134201a01ea183a801a84354382a800a8439401943025004508028607200b210e900690c0b78137a01bdf0f1005108708010861fc00fc103e00de0e0bc01dc106e004e0c03803d820ec1c0d80158202c00cc18230003043e8303a005a080d0075060d40054104a0f00a00f20809001106084000410fc0c1f000f021b800b8180e0076041b03816007a040d00350305400140872060c8003010e800500c180010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165889f2c38c41b220a888af2c2cb4394a0d6305b18128c15860bad0e72c2b2c17960933075983c2c15661b658bd086ee226cb0dab07d5811ac12660f330259838cc15960a6b069583a2c2f4212788832c38cc1ce60473074584e961a0217a108b483a941b820e508f52c2f44136116a5823c839641d460d628e52c36ac08d609330259838cc15960e8b0bd084ae23a4b0a0107a883a6c15d60ceb07ed83c041c620a888e12c794417d60d5b06d882c241a12092d05fc87716098e0a1b047d467161e5a0e650d6282fb419d91ac5879683e941cba0e648a62c3b7c16ea09de8862c33ac1bd60aeb05f58396c128e0adb05d885de41a591e4585d8858c43fc11a45850083fd417620db104968250415620db507d246e1608020ba10c7c476161f62047906718376417a60cf88b42c396c1ab60f5b057582fac14360ac706d382d1c134e1b788982c4ce41a011d0586fe82eb22a0b096b09ac4641608020acb05e5824cc1d660fb305598254415c20d008802c38cc16660ab3049983ccc1d660e2b04b582f2c26b21d508b7cc2cb41f661d390499835f42f6118f985508340221f30e330499826ca2ef309f106b846de61e5a0bf50696824b43b320a3d069e833b22cf30bd105d8469e6150a09a4893cc2cb43e72135904d283a941d060eed085c46ee6080209a5075284ae4150a0bc50ce047ae61dda0e9d05d646ae6150a0d00895cc2cb4134a0ea50242842e61b8a0bac8f9cc2cb417ba09dd05d644ce61a220a708e9cc3ecc14e609330759829ac1e5616d88d1cc35941a291239850083cb41c9209490494440e626120f0a8fecc3c441ca117d985268776237b304d505f58241a3bb30fcd0516457661c060ff107f0813523db310590ff045b6626b20e828d6cc2fac1f4d12d984e882ec421b215a104ad4436614020f2d07248352408311359823c8338c13a61ea08cacc37241f51115984e2834023cb304d307e64596614760dc7025e812a238b318a905cd451663e820fa5082cc2fac17f51f9987668384a2f330b9505628526415051d9985718238c1ec60e9305a98384a2d330d7104c883d4225330bf904f483a6229330e2b04998262c0896171984b282a5236330fab06b144c66176216310fa04546614020ceb046d878661e0209e106b84686608320e1902648388a28330a01077582eec1e02044107c08106227d30a4d0709477a614720bf88af4c28041e5a0e0306f58356c1c760fbb05e383c041e920bd10554861c4125209b1025e82a641fda091888b4c3ec408f209890744829c224d30e5b0575811ea28d30a010d80836c412520e5b07a48668227530b2d067183af4137a0f0288d4c2b0c08691ea98c38833b22d530933078546aa62ea20e828954c2aa430e20f3d0676462a61fd60f468854c28041b4e0fa7057582fac1d360deb0268844a61bc20f008f14c24f419d916298675837ac15d60beb04a383e9c36411029867182f8c13460e6b0699826aa3b930b6306f682eac1a660fca8f64c269436a20e828d64c24cc1c5512c98596827b41dda18c985b1842c41d051f4986b183e741b5609330215475261e920b408aa4c28043fc20beb06f583c041bc204d1074d82e6c15d60feb06d383d1c37c11b8986f482e6227130d65020a4762619c60e330599824cc1e660dab0c44825ac29e11c8985f18348c1aa518898596838ac1b560f03054e8358a2613093305354742619c60e2b0695824cc1e660a6b07d582f8c1a460d628a04c338c1c660b33049983ccc1c560dab04b583c0c33e30d63022982f8a3de30be30759835aa35e30b630978c2bb417591cf185f0835c229e30d6305b18348c3ee30d1305f145dc6080204a106d0834023ae30b4305f1455c61e6609ca8cb8c3d2430e1117187968387438e11671820082c841d420d008e38c34741725147184d483ea230e30f2d055482574125117b1856582eb237630f2d0b58833b41f9204a9022e87ac6135204688b58c3cb41c8a0ac9070a82fb4155118b1849982b2a2163195107d547cc61e860b628b98c24cc1b551b3185cd856441fd60f8d0c98c3d1c1a59113185f582b6c1ae1163185f58356a34630ae30675837ac15d60beb04a383e9c28221fe08de8c3cb414ba045d07694574615c608db04ed82bac14360d7b04a38119c17f20d2d049683e343a211751875286d461a560f33054547546175a155186be83a0a32a30f330695445463b820d708f28c2b8c15b60f7b05a383e9c3fc20d710496812241b9a0bf906c98384a3b230be107a74564615c60e9b05cd82bac1fd608db06d383d1c1ae20e1306e6824b23e230bb9070945c4615a60bf88d88c34b424c20a148e88c2b4c1c25151185718373409120e1305fc8369c15d60d7a8e08c2fac168d1411849683e3420230dcd070947f86168e0fa70df0c50041a5913e1850083cb41c920ce7051b83fdc1e1e1f4104948738617d60e3a8a70c10041f6204790680829c41b820e89072847586080609c504e4836a222c3040107d88398412c204508930c76841c0d1c6185758251a28c309130709461861e720da88830c34c41f720a888bd0c10041e42102089d0c239412c91da184f58351a2b4309eb05dd4668615d60ceb078047a861ba60be28b50c11e413120ce104a8472861cb60d5b057582fac1b4e0b470d90c500412591321879682cf41c7a0cec8c90c11e41ba6097d0741458861b620bb10798870861fa20f008a10c26841d0a09a48810c26841a011fc1820082f14136a0ac107524770615d608da8ae0c2eb433830d0105e583acc156516c1849e812a235830aeb05f5833ac1ab60f010798836c23e830fa70a008510236830a0106ad838ec3c820bb10720824a23c830a0106f58356c1e020b3106d8451061b360adb05a3813441ea2092d069683c241be20d708cc0c2bac19d51181850e824a23d03047907ec8296419f112818500837ac1ab60db105d882cc42e030bd1078046c061476093b057583fac11b60b5b06b8824c41b611a01821483c0224030d71054883c0228030ae307e9810cc1c25) (ReplayFast.packedGroup 6 0xbb1072d8256c15d609eb067582b1c1c360f01067683b2416811aab85968338c1ffe0bad058283bb413da0e830495834ac1a660f3307a583dac1f560963022982f8c13460a930fe082c34151a0b4d05b8828b4128e0b47057582fac11b60e3b06b8848e428051ccb820082cb419c609b30685838ac09560dab07d083a0c150609c1055283bb4130a0b7d04e18258c08a60a9d0fc5c504c17c5178b87c8841ca37170b2d04d287ae41d49158b85d68662e13fa0be288c5c43cc1342148b0499839cc22d2170a8a45c3c2c1c5616ed0a10879f22e170b2d067182b2c2fe609a5054583a2c1e6604b30695811ac15060d6305b18114c153a159c8bf9c1004165a12c905c082eb412a20473053983ccc1d660a8b079583a941d3a0a828879c2cb419c61bd50b6a82d8c1d060a83068982bb433b91e7386d583eac12660f330565829ac1a5619028839c11e41e5a0ae306fa8428c3ea608ed05218250c17a617d306b88500c1b720beb05a3844cc125a0a2d04c68738c12620d310869836ba22670b0904e6836c41cfe0e5b09b282bac2d4a047b06cc836ba2fa70a01046d82b6c15d60beb072d837ac1b620bb107e8879041e020daf07988434e25c60e7e8fa9c704c26a6098f0e0144d4e1e5a0ae30a29836e428060beb04dd82d1c3ca214a304964514e14020ae306b88431411b60cdb04ed82bac13d60a1b072d8251c1d76046706d882ec41a5a092d07e8836341e020a2105e08784c1c260bb90889c134c29191e13879682b8c1f7a0a7d05344704e086210e28a09c2cb414d6096b049983ccc1c5609cb0ea84778e1c0613a305164678e1e5a0e0306e683c2413521b6c8971c4d942d491ce38701836c437b20d5a8871c2ec41cb6095b06ad82bac13d60beb046d82aec1a0e0da7024383dec120e0b4706b8836e41c060bf90ed184e8e131a04d48ed1c3cb415c60a2d06e68273417aa0b3504c98384c29470fbd053e857f221470a01079682b8c1c060e7105c68374417620e5b04ad8356c16b60aeb04f582fac1fd60ceb078d82aec1a0e0da706ed833ec090e090705a3824ec1f8e0a2d06968710c3f060b6d07de829f408da0e6d025e8590c32870e69023483f0417211643850082be42bb215148e21c3cb415c60443072182cd23f070ae3070184a0c17aa0ecd0f968384c1fe204d504f286a0e144604b48941c28041e5a0b35069a8347414720ff10520827941a891d0385d6827f41505190385418440e165a0ce305fe84c523407098d0522834d2380711bd0f284500e14020deb06ad836c417620e310e1044ff635fa0be28efec4c84155115fd8784839a233fb090906b8447f615e2115c8f7ec2bac1d36120c8d7ec2df41d0512fd898c836c41de2120d087ec2b8c1736159107f58364c32611d7d86758236c2401197d8218837d426311e7d8cee82a0a2cfb09a9055d8289c36d91c7d84a3866043c79187d852385ef413d60eea8bdec111c148e0aeb04f583a6c19b6190c88dec2fac1c7612388b5ec72f416591abd859686274397b0ddd076e82eb2317b0da707d38119c15d60beb050d83a6c1bd609db0c86444f6147612388f1ec251c1e8e0aeb07f58236c1736190c8c1ec3614131a04148feec251c1a5917dd849c84c7237bb0bfd05f144f761b36124d05f08134233bb0b2d067185d7417c60a6b04b5824cc1e660dab04e585f541ac5175d85968338c13fa045305d6849741ac5115d84f8847d409a1165d823c825641ac5125d8b9882b2a38bb04c30774451761d52196c8c2ec3d1c1259105d8ab68266c366209eb022682f842159159d85968338c15960a6b0a4e45a7638c208da8d4ec2b8c1b4e0e670bd6452763ae20bac8c4ec2cb416c60d6307618348c1759131d852682e4a3a3b0ce30715836ac16c60d6306a18114c17260e7d0781450761c260fb905fc4407622a20d7a8ff6c338c1ce60d73049983acc1c560dab06b5867c4150516ed89d68338a35db0ce3024982c4c319114ed86718394c12a60d63085882a0a36db0e6907d482d741405156d8b368280232db0ce30579829ac3be9166d87a8813441d2211288e36c6b241505146d87d98394230db0f2d071d83b1c255117ad87698384a375b0b2305f144eb61c560dab07418344c16c511ad871583a0a3d5b0fa70b56c4fa43fc11aad85f882fe2255b0e8305b18358c08a61f708856c376c1fe11f2d857182fc412721f990516474b61ae208db056d82bac17d60e5b06f585e32245b0479072c83bdc1b921b41055c82fac15b60f3b04dd835c41262147106c8851a22d9b0a0104d4839a41f8204688a66c28e42e9918cd84e882ec2219b0bb905fc47d3628320ff08ba6c11e41cb20ef7055c82fe41ef60beb06ad84a041fea1f0c8926c366c15b616988a26c28041bd60d5b0f5283c022f1b1679078046e3619c60ac5055283c2c151609330799829ac1a560be305fe82a0a291b0a01051082f0412d11f0d823c839641dee09d10af482cc41361190d850083d4409a20e9104c887862241b0a0107a88134417820f81078047fd608f20959026183f6415d11df585f1811e41ffa186088fac2e6c31520d2c8b7ac28041b620bb1071885c0229eb0ae3068483ee41b620e5b06ad82bac17d60da705a38384c1b1a0a2c8b3ac338c1bc60497073b84ea41d7e0d2b0b6a83ccc13420a850545826922b6b1b350596466d6165a0be7025b83ebc1d3e0d9f09b286e5439ca0a830741858d4366b0b2304fe84bc412c515358695875541e660b230d8c458d6165a0ce30e728715417c60f430c908258c2fab0a9d05d646f5608020dab07d5811ac12660f330259841922dab04010715834ac1e560933079983acc1c660e730545829cc27491d558671838ac1a5609330799829ac1f561f3105f14715614d6096b049983ccc1e160b330db246e561c560d2b049983ccc1c660a8b0db247a56165a0e330559824cc1d660f0b071582f2c154a0e83077682eb2262b0be30c90874122a2b04a905e483c02222b0f2d05718380c1f7a0a7d0236839b41d5e0dc9023482aec15d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d890bd04be8608020fb1023c82cb419c609590f5b85bb43b12198f0d7683b8c1a2609330dc28755416c60e73077982fcc15060bab023583a74133a0a9d0699812cc1ee60df3074582a941b020d0105a482b043fea1c5d047482b441e320b3905384948608020ec506fe8553c15060aa507158360412661a9b04c584e826443040105968fb042a9e1c1f0541838ac12560d2b0499834cc1e660e4b05658352c1f560bad077682bb4154a096304e085a7c1a020e81021a8133a7d830ce3077e8e2046202040105968338c175a0acb07658272c17960933069983ccc1d660f0b04a5836ac1496097306c582acc2f422e410252827041a020e810dee8338c1a260f13051a4b90608020ce30552836041a0a0d0104b283d0409821bdd07d88338c12260d130c1f8258c12460f4f024a83d34169a0a7105b88295c1aaa0bcf18c0848e439c2124c98c0c42a4085e0ae3070982ee414021a9d076982bac12ce0e9b04f5813441dd611289c40c100408f20b2d148082eb442020acb0f4a824cc2ee21b850bd083c2c331e0aa504ac836043995290186718c40612fa1bdc9080c2cb4175a0acb0499812ac1b5613fe9500c2cb424de167f0bdf857fc175a0acb049983c2c1c5604ab06d583a94150613ff8d9782b14307d15ff85968338c31fe154f054183a9412560d2b06ce8433a31ff0b2d067183a74153a09fd075282f8c1d160d130259811ac12c5167f8535825ac12660f330785838ac13961fbf8dc582a0a2f7f0b2d0671852fc1d4a0f0b07458553c126604b30565811ac28be0bac8a5fc1004165a153f07e283a742a9e1c1f0d5c826922a7f0401059682eb415960bcb049983acc1e160ab30d0f460fe08f20ce3077185bb41cb219ba89efc6a7c1d060e2b0495834ac12660d3307998262c15960a6b07e582a2c1f5611ef026782cb419c6179f055283414150a048504b282eb43536145f84fe82a7417c60f4304b145e7e08020b2d0252827041a0209810cf782b0c1bd9169f875a82752353f0e330599824cc1e660e2b0a8283a0a3e3f096b05e58440a363f0f0b05458553c12660f330565829ac1a5611028d0fc2694150a11588e0fc38cc2c5e0b328c0fc2df41a0a0aa50f7d8553a37df0fd50bc58713c2ade11ee8cf7c3b14175911ef8200811e4165a0bd3074186aa43d920e2b0499838cc15960ec505d683a1422b1156f823c82cb419c6102f05e985ebc24df0b2d04be83bb415da09a50a9d8553a2f5f0bad05658272c12660f330785838ac09560dab04b583a9415061b2f077185bb41cb20ac50cdd46cbe08f20ce305f18677408a6095904e18258a2c5f09330799838ac12d6124e8a17c3ccc12d61bdc8817c2cb419c614cf0481827f4153a0e9d075283c2c1d1609330259829ac08d6183a8a67c553c1d8a0ea48867c34cc1e660aab07d58258c2cba1cda8aa7c3c2c151609330799829ac1a56124f89ac82a0a389f1ee70cc74513e08020d7d05828120c154a0f1504e08339415020d008cc7c100408f20b2d067182f4c2d6e04ad0ec487adc1dc61aed0b76824cc19e60af305058112c099616f7074e82a741ac60bab07d5811ac1a660f33025982c2c1a560e8b074182a9416fa0d8104c245bde08020b2d0541834ac16560f33025982a2c1f56090b06b18367409460b9d055182a941b020d01026086edc1f620ea905d4812e41c1209948ddbc3ec408f20fff067c8265414120acc8f5bc74243cf916b785968338c202e15170771853b4266e1f3785d68677438da0aca899bc2cb425921e370576844de3ce60b628f1bc100419c60e830a04838ac12560d2b059586e1412660d330799812cc176608f3067982bcc1316044b05658102c1f160f4b054583eac12161abd05528358c13820453052983c8c1a0209c9054087a5c2b2e0ae504b283a5428ba0fb10248811c40871159787d883ffc11e20e8c8f4bc3ec408f20fff067c83aa43ac21317074a8259415ca0f71074644c5e1f62040902484545e165a0ce305f185bb412660acb0ace82eb416c610b10c904405e165a0a6b04b5824cc1e660e2b06d58272c35e20e828f73c11e415c60d7905bc829e41cf2185b04ac83964224e045707eb8375c1cae0df5021884a0417620beb072d8256c15b60bdb07bd8241c168e0fa70575827ac1a0e0cfb024387c9c1c2609b905fc828e43ca20d7106e68778a3e4f0d8d071c828b43c8a0bf9075c87e0c1ae11127820082cb43f0e0e830715824ac1a560933069983ccc1ce60acb047582dcc1f160f4b07e582a2c36360a8106c083a0413020aa5076282eb41bda0b430731856742c8e0bfd06a94451e2882163106d84591e1f620fff0266829c419e2048d058a833923f0f040105968338c2a0e0d81077686c6c1e16048b0545824cc1a660f330565829ac16160d2b05d68261415060b7d0cc54541e19c61a7b06be82df431f61efb0541838ac12560d2b0499834cc1e660a6b055583eac17c609c306918258a3df70b2d067183a7413fa0aa5081c82f8a31f70b2d06718504c175a0be30565824cc1c5604ab06d582a0c1386143a8d3dc2cb420761e7306fe82ff433761b8d0562825f4154a0bad0c5883c2a33770b2d067185cec175a0ecb04e5834cc1e6609ab04b58268c3075173b8596825f415da102904b1454ee19c60f0b0745824cc09660a6b023582f8c2877045304b1460ee3ee20962881dc2a0c1c560d2b049983ccc1316044b0565829ac15160fab04b28536c15491cdb86898270a29b70b2d067183b14175a097d057682f8c12c60a53074a824441bea0f4f06aa826341a5a1c5907a84616e2ee20e33059982acc12660f330759838ac12d60bcb0c8147a6e1bfa0bfd0fc546a6e08020a830715824cc1c66044b06808130415291b1b8200811e412b20e5906ac8732c12660e3304c58112c1c960b4b0565810ac1d560a6b068083b54138204c1076082a9424d60a830495834cc16160f6b0fb582c142e311f6b85968338c175a098507ce8398c1a460be305be82a4c1eca0a948935c37d41bfa1aaa8a35c28041e5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5b05ad82bac13d60beb07f5833ac1b760d0707438111c158e0da7068d8376c17760cfb02438109c1a4e0a6707bd8241c168e093b05fc834e465b20979072c8bce415720aae979ccd1a41b2a0479072c8a4e46a722d39055c826ba5a7314cd129c4d4e615720a2e929cc98e415720e2e949cc2b8c149a0b8d0709826e419d21a18931cc2b8c1fe20a2d1fe882b4c77b20e3714188c0e408220b5505a74c0e614020b0102208506419d2049904944ef6614020f2d06aa825541fc20be507e687e0c1e0217dd021183cc41baa0ced0492839d41f460d3718444cb6619ee3189023c8d1a41b2a3f9905b48e3a41b9e0fcf05b28253c41d20a4f07968380c1fe20a2d1fe882d3412263a5905b18350c17260a57057e85464123a0bc904944e96619c60dab07d5824cc1e660a6b069582f8c60b20bfd05814c1661afa0d0319744fe66129e0fcf05278ee624f331fbf07414ee6608020fb105968338c4e3209bd06de8125c1cee13a91418838ac1e560fdf049983acc44a209550719839cc08960a7304eb834fc14e21169078882944152a0e5105708bda24e330b2d057189464149a0e1307c988784095a3768928cc2cb41fe20a2d1fe882384169a09130ff6889a4095a12c910f0874741266098b0225897a440320e1704b28dfa240330be505c98350c226d37e987d8826dc50620a71056f8894411ae0bfd078883a524bd30fff06be83a0c12560d330f3983e2c1e960b63057282b0c1d1932e985968338c15960a6b047587224175938e9907483fc43b220a569074c2b8c149a1f1097b4c27041a013769871b8d4a47e213b699af083b7c13be0adf0a9a855425ad31e9b06714d5a61de20bb104d48396c15d60b3a90b4c3cf43c513e69823c83964250230889334c2b8c168e0fa70808828b244d31eb717884f1a614020a2105344d1a615c60e5b06ad8728415d60beb05698369c2d5937a98538845a41e220a5095d4ca6a417d60d5b06d88342416120bf90ee2828b253530f7b05a382fe409120a2c9754c54447e520beb06ad8500c1b620d0905fc82dec11f609eb050d82e1c098e0d4d05164fca615c60f7b07d3850724e530da7111482e9a56530a830aa78707c2daa2d298bd0869e26a530923066c8c544179e24289894c36c41cb60aeb046d8341c1d0e0d7106ea8273414e922298575827ac128e0a470eec490a652920ef902178ff2260530bb11c64836c27f930ecf050083cb41ffe31c904a483524091e140105d388dc413d609f7053d82662639328c918c48fb2628020da707d38119c15d60beb050d8396c1bd609db1a64c2ec42dea38d09c64cb7443c8128c9853188dc41ffe09cf0a0083fd4174e0fa704f582fac14f6044f12a482cc42bd1254987cc810a4289929498217899241d9e318907fa8103451112649857183ffc40920a0d070683c3c12fe0a2d05a382fac46e212810257481267312238911b8827da6f130a71059c87a0277130e1306d382bac22792389891c86c04147212d89ac4c36c424d20b989cc4c298c4312318987ff8273a43130b2d06718b5c4175a0acb0765824cc1a660e2b04d583a0c1506045310448a22650620b4e9844cd7841a5d2089867182b8c40120db1072d8356c15d60beb046d8111c1b4e0e6707bd82d1c46e209a3055a82f8c12260e1302278f02413720d7106e68a34278130ae307388a0241c2609b90ef44a02615c60fe30bec4802659e22371067182f8c12260b7d17788a7c411b60adb057582fac14760ec717b84a7c61402044f049882cc473a12ef186f582fac15b6297105978274412aa1a3106b84b3c617620e5b05ad82bac1fd60ac7049d88dc45ee30f2d1698833b4127a04a905148113a46e30479072c8aa425ae3049d05518e5c24ae30ac907804e5c65062367094b8c2b8c15b60f7b07d38e2c41c25367187968338c09460d2305f18244c4a623f311c388dcc41b61387185008a6c467620f2f0598824c46f630f01072083b442262186c99d8c28046ba20f31056d83c0417d60e410c364a6c615c60ceb06f582bac17d60d7b04a382b6c1f4e0e131c5883cbc1d9a0d310bbc828b27163093104dc835c41de20bf89f98c3cb417623731872d82d6c15d60feb0563824ec19da2d31879e8132415512531850082b8c1a5e09df0258836c41cb60aeb023d83bec1d0e0da7070983b341372097507cc824841a49283187928d78260630beb06f5848327fa30ae307bd82d1c1f4e0bf90e88828b267a30bb11ae8836c27ba30af105a84b746126233909ae8c28041e623b909ce8cce441e0129d1850082b8c64a2095513a883c041c620f3106b8827c41de20a2d05fc8d34615a60fcc9268c5c44145938d184e8835c251a30ce3057183bf408a60ed30a3082f8a4ea30ae305d8836c41fa20ed106b88342416120bf905168a5461b260d4c98a8c2cb414d6096b049983ccc1c5609cb0bea82a0a64a316851d884894616aa1f409e28c28041b4e0fa7023382bac17d60a1b072d837ac13b60bb106d88ee461e020d3119c8c3b441ae1239185008129c1d4e09a7057583fac14360ceb0563824ec1eb60f010efe8390417612a9185518bc4265230ceb06f582bac17d60e5b056d82ec41b620dd10698835c27e231e7306b14bc467bc20ce29b88c128c164621e09d88c2ec43fc209f10f2848c4615c60adb021d83dec168e0fa7070982ee41d9a106105fc87cb41ae1261184c6836141a5a094706a382bac13d60a07070384e2270230aeb072d4a04615720dc90da082fac1e7609bb0a3849f861e5a1dfd099082c7411c523e18e08828b27bc321e10771897826bc30e4f1cf0497863e6e0b2c9cf0c2b9c1a9e2ee098f0c2df417c521e1880b8545a7dc3096b05f14bb861b9e32e09b70c100422d216d505c08254265c3047905968338c37de0bd309ef8a80470c20a6b04b5824cc1e660a2b0715812ac1b5609cb05418d984175a10170776825f415da0e5904b18114c371a173a9b30c2cb419c604ad143083a74153a096306898270c303e0f7c9c30c948464412861823c825645f42) (ReplayFast.packedGroup 6 0x2f6d820082cb44cda040505028297c1a3e0a9f0717823d425020aa505f58553c15b60efd06b883ae46999266d850082b8c525a0beb056d810ec1ef60f8707d3879441ae234ad1f1a8c22412620eb906d882fe41cb6095b071c82bac13d60e131334833ac08f60e1b06e6892d415120de5077288ab43a920d91078048ab61402129905e886802695b0a010796834c4139a0db118948396c15d60efb068383a1c164e0dd5023a83d744a5a04210692494b6151210611ada4a4b614020deb06ad82ec41b623e691f1a83cc42e012a2d85aa889442632114705f5837ac1ab6120d097e83a6c384a11509fe6c28041a620f310e9649f3617d60d5b1ae64af367d6a0af90cf184f944b9a35cd821882ec24b9b0e5b04ad82d6c15d609eb07f5833ac1a0e0e8705938386c090e0ffb1f3a82f54796934cd86e486d0417d60f3b04dd87ac2419b398d0f2882fac1bd60a5b06ad82bec13f60bfb05d8836c4549a0a0107e88500c1e020d7107108236c1f4a0aeb071a87f72549b0a0114268de341e020e3106b88574417d2186c9426cde3414020f2d07808388469a9378d850082c0412821ac507d282c941a6204b11ae885a743489398d85008255416aa3af505d8836c4591a0d310798835c415b60beb06f58dec2591b0431148682c241a1209091d868c7d4145a09470575833ac2de93b0d879682b8c1c060bf91754835ec1fc60aeb059d859f2521b0a010701835c411b60cdb076d82bac13d60feb051d835ec1b0e0947024d8116c1d760a470713812ec13522df505fc82ae417720ab105e08f1a4650a0a0296fac2b8c15f224b5199a87964145931f5925a85bd433020d86977ac2c2447c21402937acd34415c53af5872d8256c1ab60b5b0575827ac17d60feb06758236c1fb60b3b055d8341c1d0e0a2705938369c1cce0e1b068d8121c170e0f7b05a383fec1ae225b51f3ac280415c60d3104e6828b45f6a0d8d0a7a8384c27ca0f0107e88111440ea0a110a35481d637a2042502324bed615c60dd51894892d41a9a047505fc83f8c084a35b5875c8118a4b6b0bd51b5a4e6d61b7219e305fc892d414593eb5975483634575136b586dc8678c27ca0bf90516892d4796b0a01078083f44716924b594a882b8a716b0445079a83fa414220b409f9ac11e41ce20b7105e98acd2766b17a10fec4acd614723934999ac650c1401233586878277c1ede0a7f05db8a0c2726b2bf91bbc8ad54746a31889f1ac98d413be08f5079f498d61eea14c49d1aca0d413e20bb1072d8356c15d60beb06d383dec79a9283585718db5459aa0bf906bd83dec11f60aeb05f58286c1f3608db055d8111c1ab604c71814836c4145a0ab1088983f326dab0ae306d389ca415d60d7b04a38934279ab0bf9166aca354319934d5853283e94083a0f44946ac2b8c1cb60d5b057582fac088e0b47140487c4256ab3c051ed289a541e6204b1102a82fe463120ae31a2a83b4417620d5b05f582d1c78aa0a4d070983d4c57293c55851682ed45729345585718cc14578a0e1305268a09240ab0f7b138282fac1da20d5b05d84ee561fc20ff095cac2ee415c60e1315e2829341da20bb1072d8256c15d609eb06dd8376c19d21f4c934ac2b8c1c060db1072d8256c1ab60b5b0575827ac17d60feb068383a1c088e0b2706ed8121c14ce0f7b0483824ec1ff60bf910f28d1a45bca321507098af14149a0ed107f883f8413c23815026a4c85615c60fe305698ff4414ea0b8d06ea4e05614020ae307098af14149a0ed107f88290408823de5073a86a0c1ba93de586d282aa25bcb0ae307a983cb46f8a0f2d07d68fe9243cb0f2d057183ffc56ca0bdf047a82afc1ba224e507a98384c129a2fc49272c2ee414020f2d05718384c578a094d07f88e61408821ea895b2c89947aca330515e24f59615c60ed114b2825d415a60bcc94b2c3cb4084a0ced05dc82b8c1c260bcd053a83754129a39849132c2b8c1ea60e1314d283b446f4a0dd517d2810947f4b0ab902314be96179a04749bd2c3cb4129a39850222833b4084a3fc49ed2c369c78a20aeb07988396c1b6129a5850083cb41c06362506d88396c12b60d5b05ad82bac13d60beb07f5833ac12360d0707438111c090e090707fd83c04144a0bcd023a837541ba2094d1cc2833b414ba08dd0232829941a420e9106c282b526c4b0a010798812c41e020ceb077582bac13d60a3b07938ca1408c52825850083cc4176a23f89fe2c297408c92fc59cc28df1619da0a5d046e812a2578b0a010571894141b620e5b04ad8356c16b60aeb04f582fac1fd60ceb050383a1c088e0da706ed82eec19f60e0702438299c1b360907049d83fec1e020e13079683ffc630a214505ef823d4157e0dd104a68e61419da092505e6825d2428b0a0107968380c149a3469182283fc41ba22e0504928108419da0b5108b88dc1409a93045879682bc4470a2e050492833b408460b93048e83462470b39850511812d417260fe506a24e61622e20fc3025a4c616144a2e0504ba825341e5a0bcd1142833b4650b0fc90b6048a161e5a1171023283fb417da17dc9c42c36fc11ea0a3e9842c2dbc11ea0e6e9f82c3f7c11ea0ebe9b82c23f4347127058500835ec35820f7a9982c94141b620d5b05f583dec21992505850083cc41e020ceb05758396c31992e058500833ac1a0e0e870780837541e620e749e02c2b1c1d8e09c7057582fac14360e5b056d8106c67a12ff9880282cb26ff30a01078088e4471f12bf99bbc891e267f30e03026a48fe61e020a2d0e30833aa6bf30ceb020d82bac14360a3b02538bde27df30b2d055683f7c2cea09d69d7cc5aa415492af9871d83b1c7af122f986bd83dec59f30aeb05f582b1c46f138f986758106c15d60a1b051d8bde6138e2a789bbcc27444af1277987d8811cc12e637a899bccb5e419c52379871d8f5e6154e2a7896bcc2ccc285e1c1e92bcc2ec472f30e5b05ad83d6c15d60feb050d82b1c127609a7153cc3cb4264227e107b1812a411ba0cec923cc11e41ffe09d105d88396c12b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c11029812041d0209811e7982f3c78e53cf3879682b8c14860943107983bd4158a0e7e9079c2b141cfe047905968338c1d8a2033157e825e454a60bad05658272c12660f3306d5825ac1ac60b6307a182f8c1e460daf06e4812c46b113c7385008dd4c28020da707d38119c15d60beb050d83a6c1cb60deb04ed83c047b66042d1a644f6ce140204d107a882a4417820d710578826c2436704010571828341c1a090d025f83414154a04c504e08814c1d02098116e983be45e660ef5056283efa5e67047905968338c158a0ec507df880cc55fa0979152982eb4159609cb049983ccc1b56096b06b182d8c12460f4307da82f8c130e0f23050d812bc12f60dc9025883e6240670b2d0715824ac12660d33072582b2c1a9609d508d482eb25ba724d305168251c168e0aeb05f583a1c1ab626d306d84db4e4ca604789369c1004098a09c105628814c1f7e0481141283ed249a70ef507df8834c46c6225c9069c11e412f22c13112e4dd4e08f235e112d1825e41dea2c13026783414154a0ac505674e54e1466040d157c88be4578635f91cc98c84a4ca7236304bc8b04a54a70d7d1e294c94e1402222307964f14e15861dc89629c3a4417920f3107d4836c470220aba9029c10041f4210f906804de4e08f22a1307bc825e44d25339386fa8f48a472714011a7e8369a5b270e3b05e3812f41a5139938571828341c1a0f0f07cf82dfc11fe28229349cb04c45c53a938500836c41762275114914f24e1b7219e29649c37ac35b220129249c100408f20b69147185e844626236315f1826941d4a0f0506e08340246270479047c84d6414d60d6b049983acc1f660f0b06b9825441d4a0ee105708538254271b1f11714c84e17d60f8705a38d04a58273a6305964d04e140232e31f9a836c44ea22e429009c33ac08360aeb050d8129c138e2b6295f1cc78c22d20e7304b9824cc1e660f0b07158272c4f3131e392518394243c72af905f582b6c65c635f91a644eb8e66f2097d0d4f4cb8e081a39789171c1004165a09a5075282c141e0a33a29471c6a7c16fa0ce305998bfe4383e0f3304fe8fb8256c709f509908948a46c70b2d067183c2c1516154f049983ccc15960a6b069583a0c1afa0b7d0ac54e98e1e160a8b0745824cc1e6604b30565829ac1a56046b06b18ae8c165a0ce3054e8348c63c20b0295d1cd30c175933a384e283b142b813da39afc8af0c72f234c892d1cfcd4460539a39191833645a4531a387968dd0c1e7a0f1d07324da8e1f660a73049983acc15960a6b07958640a59470b7d18e182f8a49470fb30239829cc3a720933079983acc15960a8b079587efa56470dfd076282a5246470df91f644f48e73860bb09691cfcd4419935239f21824b24a470f6318918238a52470dd117214c48e1e5a0ae305e18370c19da0da307094e88e16ae0b55058f4c88e5f0604a89111c2f241f922b829611c7ab415c5342388fe84c6248473da50a004e08e7e6a3bc29411c28b4128e2cf905a34ff0e1ce626c30499835f423593bc39f648ce0a578708db056d82bac17d60a3b025383b1c54f139c38a01837441ae131c3853985be41d6609fd079582a0a4d870b2d0739825cc12660f3307158272c3a0534c385968338c1ac60b6305768567408a60b0297a1c288409513743850083cb41bd60e3b05fd83b1c19da1ac5049e829941c4a0cdd0780835041e513e43982182b8a5c870d71071883c024c870e2507804e90e15c60ac7076382bac17d60947056d83e9c3fc2092d1821c11341f1a101106b84be0e14020f2d0514810a45707257106764ce0e419a230306ca8794417d60deb06ad82ec41b622283057c8342451060d71072a829542ba20ade9141cd20c17f21c25080e4d20e25fa0b9507ca83d5a51070af90684835c411b615d1057583a6c241a0f57022a8235a4607047905e9892f419ee20fd18818b3f41ae13103850082b8c28060beb021d8241c168e0fa706b38794479fa3eb5057c8e3f4780a329106988273461fa0a8905168396c1b1a0aeb070983a1c63fa1de30548835441e020fd11b7e4c7f61e5a0ba307698357412e936fd8796833b4128a146a957ec3a0c15060b7d16b44f3f6131a26bc967ec236c69fb0aeb072d8d73271fb0acf07ba82d3a61fb16210500483f608f20fcf155e8d1f41ad2237d05278d2f4169d237d820082cb419c60405050282ebc14be0d1f05528553c1e160a8b0745824cc1e6604b30535834ac08d612ac9a3ec2d3c129e043105d88396c1ab60aeb05f58236c120e1e5106b889af4131a0d8d19fc83e441b9e0f4f04c88a0444622044f05678fb742d4926bd9334838e457512abd823c825e4149e0b4f04a78d2f61c6e2830925ec1004165a0ce3071b8bf74135a0dad06c182e0c1f0609e304cb828fc1b7e388504b1836ac1756046b0499834cc09660e3306a583a2c607a0bd7164e82cfc1a0a043505528269413820e8106804c0f608f20b69169486f525fbb291d067b811e448ba0d6905b48253c149e0b4f198e8f8d41b9e21dd164e8295a43bb275d02674fb76158a04010596836ac08d60933025982b2c1b660e8b055283a941e0a0b0507d082eb41d8204a306fe87d224ebb0acf05738c57416c60d6307a782c8c09460ac506828ebe42b39315d8200811ac09660db3074586ee478ba0fa106c088976158a0aa49e2ec2f14154a0d0507a74917608020b2d06718293c663a3e351d4e81014140a0a5f068f82a7c133e0aa50a9a83c2c1d160e830499812cc14d6046b05b18358c1a261bac9d4ec8cd4613a2c9d1f7c8dc447e212c9d86aa87944228e13190d988c0c2613b39e1076f83f7c15be15351db483a0c16fa2268998ecff341b620e5b05758236c1fb634ad06b84a476140204790571825e41cb2122d17b68279c175e09ef07378c214145e128105f582b6c08760f3b04dd83dec1f0e0fa70f28835c4695a0931075c88cd41b620bf9072d8256c1c720aeb04f58384c4cd20ceb023d8386c1b9a24b5115682a2416ca0de50772824443a921799078083bf42d99) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98305218250c1eee0a1f06ff839fc08f20bd307ba8f99c25c625fb06d7811640862359b0e21885ec08f53e6794dd83f5a5ccf26471a234d99e1fa21a029333c3cb415c60d6d05de811f41bae0d551d2d4d19e7e6a382319718fd2c1b622ef506b84fe9e5e360be297d3c3cb415c6044304a188e9a574f3291187e4ce9e7d36048691d3c3364744e09f913938d29c176236a7090683a6c15d608db1a954da9e19d60deb057582fac1d360adb07a88e51c09a134a7872d8356c15d60beb06cd83d4409a222bb0484854624e4f0db1072d8256c1ab60aeb04f582fac19d60d1b05dd8366c603604d1050c838641e9209d107084e89e228e27c71fe382ec46f8e0bb10906847f417360d7107f582c2430b93fc786ad82fac288137c78f7e8236a4f8f0ceb0e308ebaa578f2f07147185e82478f097308b48a7ea5b8f2ac719638f8d24b8f0adb079d826ec1ef60f8705a38249c736a0d709363c298c73453ac7991182aa2558f0df912114cb1e1bf2140106d383e9c08ce0aeb05f58286c5a9530c790a3837e428020fd302198369c1f4e0467057582fac14360e5b06f58276c528d39478578867f2528f236b06a78d322428f0eb106a782bdc640d36479d7d8e7aa4c8f3b7b0bd04e91e093e09551fb54c91e15961905049982c4428d9344797438da8c4ef6040105968394416220f1112d58c61c12660e2b05418440c1bfa0d6b05d683acc75c60d731f834c61e08020e3307398fc1a5d0f0401023c8374c11f2135919bc829ac1ad60933075983ecc1ae60e51058883c447e0f2c7b06804bc1e08f228e31c83823e426b20a6b06b5824cc1d660fb306b98d32a720f0ce3197d845a41ce60d731fe1824cc1d660e2b06b584ff2640f0cd91ed18e08a780f0b2d067183af4137a0e7704eb8120c1c560d2b079585b5412660f330759826841ce60a8b05398db84134925fb823c82f4c231529fb8200811cc12e60e51058883404766a2c7a9d7dc383c12aa090e997dc338c51c62f7b049983ecc1c5634cb0741835cc7f860b7d0f784bdee1ce60a6b1c3d49dee65d611689dbdc38cc16660ab30e0f824cc1e660eb3071587c7a72f70fb1067182f643b09217b857583c1a7cf70f7b05a387f84125a0ae313658794415a61aac9e3dc45a469952c7b87d8829c41f2a16a09c3dc338c69962ca30e9c481ee74461459058f4beee16aa21ca9bddc3c941f9e2bba9dddc35544cb52bbb86e78a6ec631123bb85f58f6ee1bd60e3b0763812a464a60aa894ddc11244d760d9506aa82b9c4a960f4e935dcb2ec15ce2d9b07a74caee15721958915dc280417820f50965dc3b9c126e0d4f050083cb466760e4904a483fdc1e1e0a6d04b68e56c27b9333b876782f3c1c9e042f0c5e8500414021c7d0c5e861f427ba0beb06f5838ec15f60ec70ab68d46c1d36099b0575827ac11b60b3b055d8281c1c0e042706b28bd6c1c5a29db06f082f841e020d7111cd82f241b722e9a94edc28041e5a0ae3070182854122a0e1d0676833f41f920fe3106d83c044f360e91057a8ba6c1b720fcc906dc28041a82339a97adc2b8c1f1a044d1f218384c1ae20bb904c8874941bc20f590dd84e56e17d60e3b05e38380c24720b29056c812f24cb7372b1a8d4e96e131a0d2d04a38351c1e8e0aeb04f583fac1c0e0b9b020a82454148a0be111cd83d424f370f2d1ccd8285257370df51ecd4ce6e19b2187091cdc75f414013d9b984d836da5b37045512a54d66e1b920ab904cc4e66e168a0e1d048a4c66e307a0e071f4dc76841a592e9b859d82aec28e1269b869685524128e0f47057583fac11b60b9b07a88134415221cf0984dcfc6c172a2dea9f8dc2e543ce52f1b87d8811e409860fd905be82a4c1e1a37889e8dc26dc08aa0eb69a8dc906c3c7a156d1375843f262370ae3050683434097e0d2d06c28251c1a8e0aeb04f582b1c1c0e19c50c1e4906e2ada105d08fe86cc260370a01072d8356c15d60beb046d8366c09a20f5105f08378424012deb85b183d0c158622689cf5c3fdc1e1e098f07c78243c41d60cd908de49bae089a0d2c9d75c24b4161210c49975c39cc12e60d73049983ccc1d660e2b04e5835ac320520eb87d38cdaa7ed70fa506fd82fec15d60beb06d38cdae28023a2a91b5c2b8c1fee0f0f07c78ee224ad70ae30506838341e1e0b7f047f824fc145a095504a382d1c15d60beb067582b1c17f6252a9235c25cc2ae216bc9435c10041a0210f902304feae55f222f915e18cb8c6bf20beb06d882ec41f0e0e4705a38a7424b57040107d88272c17960f330759825cc15660a710b50834025557098d06c2834b41cca105905a34d2ae12aa3a431d158dcac17d60bfb14954fcae131a0d85049a4dcae1bd6162905f582b6c1f4e3e430ff04f4ae1b0a19c513084d4ae11b234c89295c3cb442d2292b850083cb41cca0a6505c283e144c860cec9d15c2b6c168e0fa71a9187f8278570a011ce58347c4b962af9197188be457860beb06d882ec41b360f8705a389d446ff20e3105e08f7441ae125cb87ee8c72a73970b551a118a8b263972d2312d14872e3e820beb05fd8c68c30d926cb9611879427597094705a382bac17d608db1665c356c672534cb820083ec41ca20951057083b8426093f4b846d82b6c13b60aeb05f58286c094e0ec702338ad8a5a970e5b04ed8ce4a4a970e2905278c52a52971ad90a004c52e1c6e24931bc98393c14ae0449049b811e46d160f7909ac8a38c14d60e6b04b585dc412660d33079983c2c17160e2b05258272c08020b2d0a2782eb41d8a0dfd05528120c1e0a08e51029813045645368b87ac8cfcc085e248a9545c3a6c1b360aeb05f58236c1ab63d229245c280476160d6105b082d441b360beb06ad837d46b993b0b85718c02c141a090d078783e7c16fe0f2d06fa810c417620e5b04ad82d6c15d609eb07f582b1c19f60487049d834d4166a0d1d0676865c41a89300b8758837d4179e239306a78afcc15ee395295f9c2bdc704533f387588353c14c636d3077382bdc436604cf020083414154a) (ReplayFast.packedGroup 6 0xf17024783bbc08be2c7f076b8deec17120d7507ba823d408fe0abf066c8ca4455162ba7072d8256c1ab60aeb04f582fac11b60b3b06ed8241c1c06190d07aa8d9fc16a209911e37835c413f23f349b3fc28041bc20be10780826a41ae20db916294b1fe6f7e04789a3fc3ffc19de3fbf05774a1fe1ffe0fb7023b8fefe169e0f8913df4defe16d22d4e93dfc393c08f231bf05b482f3c085e39bf049b83b9c618d39bf86ba8a6ec14ad31bf9f5f824dc7a7d3ebf8500829841ac20b6107b38379c172a20bf06ba837d41dea29bb048b8345c423e0b66905fcdcfc11ea273f048b4dcfe53762b4e939fcacfc5cce0b66959fc336416a227cd06cd4f4fe443e2f1f05738c4fc096e0faf1eaf4c4fe7dbe0b3705fb837bc687e0e55022a8255c1ade29bb06ba88d7c6109343f986f8255c618e0d7506fa83bd416de0f6f0dca872942bca0a830b52811641dfa0a2f16d782fac1e7609bb055c837243d613edf823c8f57c086e097717af8c37c1f2e236f18638236457360e59069b8d27c4ddd30df87c88a6ec1aea399e97afc39547a360f9711d7835d4613e235f96e38d9da7abf3e5f06af8b53c16ae33af047a83a7c19b2197c9f2fc2e54433e0d75047a8ae7c58ee2c5f187b826fc79ed2c5f850083cb41c060e4904a48263c14da096d04878336441d60beb16c94ae7e14020f2d066c8a67c733e094904c784f82733f30f7184f4a67e19ae0457107b4867e53760cd91d4f8c31c1bea249e9d4fc11e41bae2baf072c83abc157211149a4fca52c5b5d249f89ef8a8044c8e0a56984fc96dc137e08f511db4bc7e1e5a0f6d04768365c1eee0a1f05ca8a87c1aea0df5077a8f99c177e0e7f108fc7294372a1ce51594858d42b6a0e82950fcb13c5f4e0fd6910fc365415ce042f140f88fbc085a30c6940fc3cb41ada0b6d04bb837bc5cce23b706ba823d461ee09be91f7c293c43de25ef06ba8f6da4bdf30c719d7837d41dea19b490f7c96dc1aea0cd9071b8bb824ddf0b4f05968338c1fba2b6f04d68360c17060b7705eb8a3be4cde096306d583eac37aa093307998268456ed2b6f84a7838dc7add236f86ba8bd3a7adf326f17704b5be165a0aad075683f7c75ee0fdd1e0383f541aea0cf5107b499be1aea0cf5187b8e21264df0d7512db489be415e3dae9e37c28041d2209910780835c41c9a0a311dca481be1a9e0f89057b89b1a6f5f0fd3021988daa775f0ff507074aebe1caa25fa99d7cdeec16ad23af9bdd83e5a7b5f0ff51c114b6be1e5a0deb06ad838ec1cf60ec70af488abc758e0b3102148297430e21b8904d848abe1e5a0deb071d83b1c2bd23ac70676810a4230120af856e83f744e5e0ff505a749cbe465e0d9507e78253c6a5d232f91dd8f9ea7a5f0e6f1aa78255a6a5f3dbb05f582c6c15360adb021d83cec13760f7b07c382d1c124e0fa706b382d3c6a9e34ab19fb839c41b9e0401023c85af4159609cb05e5824cc1e660eb304d983ecc12e60ab3052b82da45d9e0e0104808118422c12ecf823c82da4799e0a4f07a7838dc22d2278e9e67c11e41af20e59052783d3c1c6e34cb02278ae3c50212f4f875b8395461ee08f506db4ad3e1bce0e97050b82d9c5a9f0e5517334d53e08922fba92a7c853c2d7a28e30b388cbea429f0acb04e582f2c12660f33075983ecc12e60ab30b388d32a589f24f7071f4d13e14020f2d0702824141f3e0d5f108b4fe3e16ca3df706a789e3e1dce0ecf1ac74ae3e12220b91052883d0415c2286a9ac7c10041f620479067182f3c085e3dbb123582fac16360a9b056d810ec1e7609bb07bd83e1c168e092707d38359c135214011fd585af415960ecb04e58372c179632470499834cc1e6604b307598382c16d60ff304b5827cc156633f7073882dc414e227790570834041e820ec1056082e446576044f059c83c6416320f231fd383da267ef0d7115e68971a7bef0e03021f8377c163e0a17071f8f6ec17d6090707d38500409aa3e7a9d7bc11e47e0a0bd307ee8fbe279ef34f707bf896da69ef3b371733493de13060dff07ee8b99a61ef0fd5107bc393c179e32c71f3b83b647596337695bbc38cc478d337796498fd2c59960beb07bd83e1c1f4e2677187e8eedc75253e77866c83f747045367784c68b39a4cef0e5b07ad82bac14360ac704d38ad8a58ef2bc70f9c82b2c13960bcb049983ccc1d660fb304b982acc676d3bb785b282634736d33b78bd08f1ea476f29bb06eb4f6de14de0f9f06af896de1fba30c69cdbcad5c15ba3eb707ee8f85a7d6f0a01155b835841ec20fdd16cb4aade1e5a0ae3159b82db4157a0413050982a5c12ee0a8f06f78397c17fe26671e0b8ecde45ae1f38959bc28041e5a3e3707028241414de0f9f189b83f74163d313784aa87b6417493e3787ee8ab5c746e256b06ef4e8de412e096f16738336414023bd705f5837ac1ab60e3b058382a1c1b620bd51b338bd0c1e013bd7857182a6c15b60f3b04dd83dec1c8e0b470493828b4792626f506b883f3417f204d31ab48ccd255af0e0f1d7d8aaaa45af0acb04e582f2c12660f33075983ecc12e60ab308b485e841ca23b350588896aa56af0ae305738a15c1c1a0fb7058783c3c19de0b9f07cf835fc16fe0f7f047f83efc145a0b4705f582fec70ae0ddf17338c25c15ad385784aa8c46a50af0a0118cb835841ec20f6704738379c1fce0e9705cb8345c732e2d97850b8361412aa1b109ccbcb99c612e0b6698cbc8c5c13b20f3706fb83fdc08de0a6f05f783fbc1c3e091f04778825c12de2e6706ab8c25e1eea37ba904bc25541a5a094705a382bac17d60ac705fd8f4aa462f0a0107968c05c782e3e17110b83814120a21179d2382c7a7c2f0f2d05718110c1c860e3f1f9582554674d22179b238a79a782f0f2d057182ef408fa043f04aa8c66a602f0f2d07928b79c16da0abd04bb82a3c1bde0e5f05ff8b99c4ccd2de798f382924081e0d8f14f3c336468cd31e7823c8d39c1ff20a0f05af83d7c133e3467022c82f4c1eea237c9673c35544d3534e7986383cb415c6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3baea7a0cdebc1f125741853182bdc19ee6b4104a796c02d6830f25023c9c504175e0faf04f78107cea823d2f05b495502ea8362811c115550608f20b5906c489b1c72f616bd0c588382ae2836141025b9b102c2830a01023c83cb4d8820ff907028241417ce095f046f8d13c17a67841312082d5c74461458b120c11e416d20a5506c48953ad883047907588e08c15ba0bd3021e89cbaf0830479059699e04155a0ead07478257c1bfe0a631c1182f4cd602043d113783f7acf037c81021782bdc14020479079692a041ff20e05048282f9c096e040f05ab82da48b024b01058f516061e4a344f052a881bc08f20add02328101c14360d3b025483724125e0bd30b5e8396413960f3304b9845a47f1d4a8190f18e08c19ee6281823c838a4be017c8187c8810bcd1020ff905078eeec73960f1f068f8115478556881850083cb4de02094935808383c16aa13e0af80c2f4c415d6f01850083cb4f6020e0504829ac0440f57b019ce596c06169e6b01879298c029603047905b48395469ed6301823c8298c17a60fdd067b82cb419c60fff25008260c1b060b8304f18265c172e0b77047b82e3c1c3e08df07bf82ffc1dfe0f893d009200417ad7a01823c82da41caa28eea500c338c1ffe2fff055e8378c092e0e9706bb83a3c17de095f06bf837fc19fe0f892800920066f760d7518635400608f209d705b4839545add2fff87ff83ac450fe347f1eff825c47f7e0a769effc3b3c1ffe3fbf057f827fc162e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75c1057f83fd4e38175c1a8e083fd4631165c187fa94704f3830417055b8337c1fea66c0b8e0c2f3ca383042f049b83b9c63120ecf072783e2446460f592ba059b0614020f2d07ff83814120a0a6f07cf8117c163e0f89066c95d0428020da70575837ec08ca0add18635e3061ffe0ce7051b83fdc1e1e048f04c783e3cde820cd927a05bd06d602) (ReplayFast.packedGroup 1 0x57c105079e302af83094f358092f04d7827dc1021f5af0687820b4ea5e0c3ffc08be0d5f3ce082c7a878365c118c45f7061ffe)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = false) (b87 : f 87 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 79, 90, 113, 121, 136, 153, 155, 169, 172, 175, 176, 181, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 86 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 172 ||| 2 ^ 175 ||| 2 ^ 176 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h79, h90, h113, h121, h136, h153, h155, h169, h172, h175, h176, h181, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b39 b45 b56 b60 b68 b76 b77 b84 b86 b87 b88 b90 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 77 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 77) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 77)) (b77 : f 77 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [154] := by
    by_contra hno
    have : (pos 77).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 154).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 154/2=77 by decide, show 154%2=0 by decide] at ek; simp [b77] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b77


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
