import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(31,false,true),(3,false,false),(41,true,false),(55,true,true),(7,false,true),(7,true,false),(22,false,false),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(3,false,false),(41,true,false),(55,true,true),(7,false,true),(7,true,false),(22,false,false),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(59,false,true),(31,false,true),(3,false,false),(41,true,false),(55,true,true),(7,false,true),(7,true,false),(22,false,false),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(31,false,true),(3,false,false),(41,true,false),(55,true,true),(7,false,true),(7,true,false),(22,false,false),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 48932092846103) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 10403078283)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915343))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 1368103))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88859811120682653817520134) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702949702855835786) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 106114751766697) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 134702859460787)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 1515577) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 127007083520135) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (leaf 48933166964745) (.fork (leaf 48933166948361) (leaf 48933703852041)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 59928551710733) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 52232104534087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 134705007206611))) (.fork (leaf 121510330785941) (.fork (leaf 134705007206549) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 103972048137830297584173080))) (.fork (leaf 123709622509781) (.fork (leaf 136904298930391) (leaf 136903762043033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))))) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 6778806307) (leaf 7181492323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037703))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454227529)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 130307497500845) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 149311194236051052899713198))) (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856946225)))) (.fork (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084186217))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 112434528969722038816768052))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4260199))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4407719) (leaf 4473255)))) (.fork (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407731)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440525))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4489711) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4522487) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 116560447045686))) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 117661971955796) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 97) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 4496334851) (leaf 4496351235)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 39035280089091) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 114908697059469) (leaf 114910844559503))) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 17044108140551) (leaf 47832447049751))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48932092846101) (leaf 84628054144109948558278664)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 119307280507029)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (leaf 33537051025429) (.fork (leaf 103914386186381) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 52229017165851) (.fork (leaf 52228882915351) (leaf 1318945))) (.fork (leaf 87046200935750735069642768) (.fork (leaf 54428308889603) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))) (.fork (leaf 130303739076749) (.fork (leaf 129363770408741611181998220) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 33538661834773))) (.fork (leaf 64324987412501) (.fork (leaf 64325255864341) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 65425170161687)) (.fork (leaf 65424633159703) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 132386453901671256282153110))) (.fork (leaf 35737953558581) (.fork (leaf 66524816023605) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 67624059232283))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 4362543137) (leaf 12953575601))) (.fork (leaf 54431396159491) (.fork (leaf 97926681115943860034904130) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 136617030286623793684693124) (leaf 47833655336967))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901034094726) (leaf 57730333745223))) (.fork (leaf 114912455614661) (.fork (leaf 128106595147973) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 42336231399437))) (.fork (leaf 59929625468997) (.fork (leaf 114912724033677) (leaf 130306155323533)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232238784583) (leaf 52232238784527))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232104534031) (leaf 100949364644899552838074382)) (.fork (leaf 114912724066449) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 103367511432038939215151126) (leaf 122609976533143))) (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 119311441764553) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311307448473)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 52232641437727)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 141302345490653)) (.fork (leaf 141302345490641) (.fork (leaf 141302345474257) (leaf 141302345441489)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6913024067))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 16309346531) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 128108474425509) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 131407143526599))) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 66528037642313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 147498100659037338362216648)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 62129856946281)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 67627817787491) (leaf 66528306044981))) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434676543674628493180980) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440148023)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440393817)) (.fork (leaf 66528440393785) (.fork (leaf 66528440295513) (leaf 66528440164409)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 8389615723))))) (.fork (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 16980599027))) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846119099)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727731888189) (leaf 141304224768237))) (.fork (leaf 141304358985951) (.fork (leaf 4227333) (leaf 4243717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4260119) (.fork (leaf 4260121) (leaf 4325659)))) (.fork (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))) (.fork (leaf 4227369) (.fork (leaf 4309289) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4211015) (.fork (leaf 4292939) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 4227445)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4424077))) (.fork (leaf 4440469) (.fork (leaf 4473239) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4538783) (.fork (leaf 4456871) (leaf 4555177))) (.fork (leaf 4473267) (.fork (leaf 4473287) (leaf 4538825)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4473299) (leaf 4522455))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4440549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4456959) (leaf 4555263))) (.fork (leaf 10200743947) (.fork (leaf 12214255627) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 100065759117336) (leaf 136349643374616)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 100067101294636))) (.fork (leaf 12550766636) (.fork (leaf 112161729380396) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 136351119769646) (leaf 12214362166))) (.fork (leaf 112162400469046) (.fork (leaf 14698332214) (leaf 136351656640566)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 14362828886) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 136352864600136) (.fork (leaf 136353133035596) (leaf 136353669906516))) (.fork (leaf 14698594390) (.fork (leaf 136353804124246) (leaf 16644792440)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 192))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4a600a6879341c980c9b0d260526809343898189b811302134009a1f8c0f8d81e306e341718071bc3b181b1a058d0cc604c6c03183d1a0e8c068dc3518151a028d0e460646c0918111a008c1f0df0786038686c341618061b0e860686814343218121b8043078341c1a060c1a0d8283008343818181bc0818101a000d0ffa07fac0fe837ea0bf403f5c3be81bea05f50cfa04fac03e83dea0ef406f5f86bd02bd405ea1cf40cf5813d063d411ea00f41f75c1ee80eea1b7505ba01bac3ae81aea05741975e097401750f3a839d019d61a740a75013a0e3ae0c740475043a801d07ed60fb407b50dda05daf80ed076d41b6a05b419b5826d006d43d681d6b81ad06ad4156a02b41cb5832d012d41168016bc3e681e6a07350d9a059ac06683a6a0d340535c3268126a01350f1a071ac0c68346a0a340235fc3868186a0435041a001ac3fa81faa07d50dea05eae03d41dd506ea81750675609d401d50f6a076af036a0d6a82b5405a839ab066a026a8235003570faa07aa81d5436a816ab01aa0eaa835501557c32a812aa01550f2a072ac0ca834aa0a540255c38a818aa0455042a002ac3f281f2a07941b95e0b9403950eca8365016561994099500ca0f4ae0e9406950d4a82a500a561c940c95024a044afc01283e2a0f15038a0d8ac1628062a1d15068a028ae19140915008a87850385606141a15050a010af0e0a060a810541028002b0ff207f281f906f9705f201f2877941bc80bcb0cf204f2807907b97c1dc80dca1ae505720172c39c819ca04e418e5c11c801ca1f6507b203b2c36c816ca03641d65e0d6405650cb28259005961e640e6503320d32e0a6402650e32831901196086400650fd207d2ff03d20dd282e9407483b4b06d202d2866941348034b87a903a940d4a1aa40aa580a9072941948094bc1148014a1f2507920392c3648164a03241d25c1a480a4a192504920092c3c481c4a06241a25f05120112870941848084b0412001287f103f1703e20de282f1407883b8b06e202e2867102717807107b141d8a06c41ac582b100b143988198b813102314018a1f440f4581d106d141688068bf0ea206a2815143288128b00a20f22839140c88348b829100914388a0c4404458211001143f081f0bc0f08370a0b8501c20ec2c1b080b0a19840985c03083d0a0e8503420d42c1508050a1c840c85f02420442802143e081e0b03820d8282c100c170e820682814143208120b00820f02838101817868102814040a1c040c0581010201400083ff383fe01fe437f20bf803f9877e037e40bf033f3f827e007e43df20ef806f986be02be405f21cf80cf9c09f031f208f9007c0fbcc1ef00ef21b780b79e03781d7906bc815e065e6097801790f3c073ce06781a79053c809e071e60c780479043c003cf87ee03ee40f721bb80bb980ee076e41b700b73866e026e403721eb80eb981ae06ae415700573c3970197204b9045c005cc3e701e7207381b39c167006721d39069c029cc3270127201381e39f838e018e434720a380239870e030e4087208380039c3fb01fb207d90dec05ecc07b03bb20dd805d9e19d809d900ec87b603b6606d81ad9056c016ce1cd80cd9026c8236003661f580f5903ac0dacf82d600d643ab20d58055986560256402b03cb383960196434b20a58025987160316408b010b3c00b03f320f9903cc0dccc173007321d980d99c0b303332099900cc0f4cc1d300d321a980a99ff014c0e4c8326409301133004c0f8c83c640e30363382c600c643a320d18051986460246402303c33c1c300c321a19050c010cc3830183204180819c00303fd20fe903f40df4c17d007d21de80de9f02f40cf4827a403d03dd30774037486ba02ba701740e74833a409d031d30474007487da03da781da06da416d203681d69835a015a432d012d3805a079a41cd206681a69829a009a438d018d3f02340434801a43f501f5303d40dd482ea407503b53836a016a4335209a801a987aa03aa40d503553c155005521ca906540254c115001521f280f29c0e5036520b2901940e94c1a500a5219280929f00940f14838a40c50345305140114870a030a702140414800a43f901f9303e40de482f200f278772037240b9219c809c9807207b241d900d9386b202b2405921cc80cc981320232401903e93f83d201d2436920b4803498752035240a9219480949c02903c920e4903240d24c149004921c480c49e04480849002487e203e2607881b8905c401c4e1d880d8902c486620262601881e8907440344f86a202a2405121c880c8981220222401103e1383c201c2436120b0803098742034240a103213c121002121e0907040304c3410141202081c09c18100812080900040ff8c1fe00fe21bf00bf1f80fc077c41be205f019f1827c007c43de20ef006f1c35e015e202f10e780678c09e031e208f000f1e1f700f7103b886dc02dc603701d7106b802b8e1970097100b8879c039c606701a7105380138f871c031c408e20870007187ec03ec40f60376382ec00ec43b620db005b1866c026c403603d63c1d600d621ab105580158c3960196204b008b1c01603e620f3103980d98c166006621d300d31fe053019310498804c078c60e3006310d18828c008c70e180618810c4106000630fe807e881f406f4782f400f443ba20dd005d186740274403a03da383b401b4435a20ad002d187340334409a011a3e00d01f5107a881d406d460b5003510ea806a8e0550195104a88054079460e5006510d280528f01280e288314408a010a300280fc883e401e470dc805c880e443b201b2302c80cc8826400647e1e900e91034886a402a4602901c91064881240224700480f8883c440e20362305880188874403447814406444122201101e1183840184434201423808407044182204100811800407f841fc00fc3e1be00be101f087780378605e019e104f000f0e1ee00ee1037086b802b8602e01ce106700270f0c700470803843ec01ec303b00db082d800d870eb006b08158432c012c300b00f30839801987f0d3005308098438c018c302300430801843f401f4381e806e84174203a01da183680168433401343c03403d420ea103500d50c154005421ca00ca1c0940114200a10f900790c0e4036420b200321f0e900690814843240124300900f108388018870d100510808843840184302100410800807f0783f001f0437820bc003c18770037040b8033838270007043d820ec006c186b002b0405803983f066002608230401803e8307a003a086d04168006838750035040a82194009418050079041c800c83c3480148202410e200620c0880108200401f81c1f000f021b8105c001c0c3b001b0205801981f04c000c087a041d000d030d40054080a007207064002408220401003e030780038086c002c0780c0074041a02050019018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacd047687db45fe22cc986de87ef43f3924c98fe187e7271930cb31b7883a026193172b050e4832617b217f69fa4c2f642f9d2f49852e82f7414392749867683af4157a0a1c99a4c2c0c165d2349858182aba7a930c010576823a419d20d989ca4cccc42de5294987188204417912149857682f8c2f4608631324c264c3f3a0927040d8251a44930a6d05b64f126103609269624c2f8c56c208ed040d82e1c7ac20deb05e18289c13253789843b85f442fe22d891ee08316a471309cd056685dda5b130c010576823a415d2173894c4c202417c60c490454831b42f2209930b9685c4255130ae507404ca26118a0de305198870259130ab30b754d2266ce209929244c208c10bd388998448202251130dd904574c22618920b5b0bf58226c1b213709846283aa43e6209290ff98202c156609b30fb983acc452216f09484c5c0c106531098566898224213089507404f8262e9a085e9704c32241b21360986c8831424c133481076a8206c13f53209853d835ec16f60deb050d8246c1ab60d9b06238ec0240131fad04c94ffc617860ae297f8c2f8c13c61ee305298afc617a6099299f8c2324111123f18bf88844469012df1840c87e726be3086505a28264a73e338b1045a4a7c6115a099298f8c36c4189121f199988310a7de30bf918b04bbc669e208009b78c200419da0de30f85838ac143a3ec10bbe8d3c66c620ad89278c33b41bc6097d06be82e0a41e30b2d06244fdc6128e1f9c97b8cf84418853771862c8824418fa1f9c95b8c286c108d33718f968f44246e317bd0fce4f5c63eda2d718436831226ae3080905f183514168a0c4904c98236c12360b269b38c37ac144d26718400833b416d2176905d38a64416063f210f79491c63fe208c50b7987c2c1c5608891f60831145ca127b18559826cc1ad60c4b0709827f413c92db187098340c678125b184008d4841d0129b184f587fac1bd6081b05c38249c588126b196e88384a756309b30fd54aac63ffe1ee7057a8385a79631f750f7e8d2c619aa2e1106214e2c613661f4a9458c2c0c11b130b186f18340c7d82372107094dcc63e160e2b1f6082b6256630d4505544ccc615660aaa9198ca6443de13d318fc283ac42de135318400833b4152a09a1050e85bc41c562e31855987dca6c630aa1046c498c619da0a1d1f60820f411b122318462829141a060b830555836ac156617b30b7987e2c53220d249be8c342c14b127d18fc285c6277a329910f79826cc1d5624509ee8c30a41a492dd18559835aa6ba30de30555826ac15660bb306b5829ac1c260e2306b149b463fe20ced06f1825f41afa177d068b822dc3dda17af05c182aac1d5609ab0559826cc17660cb30b7987c2c189608f304a588a44532216f10f788e14411120c291728c20a415b13651874087cc474a309d104444a94613660b6a9928c2d8c18ba0a1c9e28c35ac58a30ab3055589146160637909c28c200413a20e8104f2826843ea92f918be08ca426f231775042149e461bc61f73047982bcc15660bb30439835ac1356096b17484a6463fe208c504d483aa411112e9185c18358c16c60e2305c98384a65231775066a48a4610020a61073083a0269230cc30709492463fd220909c48c2bb43eba0cdd0ba94824615da0c59069e836626e230a1d0559838aa76232a1105354ac461566086a9988c2f8c3e0623209e88c366c7bc20a1b0b968e446108e08ec9488c206c2eb60c489088c206c14b53e11846a8b84613560bb304a549846143a1efd06214a846176609aa9908ce604189122118bcf83444179d2c11840482f8c2eb6097b0fc38249c56c20c490fb6832a418da086505a98264a67c3081b04bd821927bc3080905f182a6c1b360deb050d8356c144e084706248264c18da1f6c9d70c2acc1a161f0b19e048b861036099a9e70c7f4c10c92ce1860082bb41aca17650bcf87cb411da20a1075a4bd863fa609929bb0c206c12f52761840d87e1a76c30c6d04c94ad863f0e09271400823b27ac30aed04a387f1c3f3a0ae3071e8278a62c30c010576823a410ce08570b878313c3fb2348106cc8206c18752c618ff8823143ffe17e1069a822241b6a17b50b8a829341d5223a1056287dc4125123a18ff8823141a4a0c290678496863fe20b490ba48214a634308c50fc287de417712ea1863182b8c4d430aed05e38209c1bd60a1b0523828ec3f3a2441044c8216251430ce50b9a4c2866f020e129050c8f042ff53f2184d98222c11b13721869582ecc2ed53b2185e2833e41d8608529190c314c2ff93d218bf58241a5a430d9304c94d48619da0de306598d8844d81312186768378c2de620c11b10c2acc12fa0d7d1c804a88615da095d0bae8278a78430a45046c4b086118a378104218b7041b8a0b6b0fb5826cc2f66088b0b85896027783174505544af06186a0bd499e0c296415b123c18bf585e1a7b8317eb075d4b706118a0ced06f185e0c1086097d10e0c38cc1c253ec186768378c1afa3e409360c231419da0de30659836cc3f660ab305d9821cc1556176b0b9589502418308c506768378c2de609f306f982acc176608730555834ac11d625419bc08384c1c66204104218f9061c060a1c9720c39643eb13641840485ea418d20c489520c910413c532418ff88c1041bc53c4185818210a588328010fb64d1062f861f9c9220c2bb410fa0bbd0fce4c106182608889020c23141c6616fd06214de06118a0a3306818210a57030bf10bf887ec47b030c310ba04b60615560ab304e54960614b208d89cc0c37ac1ab52981850e83a042e5608730fd94ba0618020aed064c834f42e820a21062c48a063dfa0d349e40c3b2411d92c818f7e85e0a6903092714008bc0271030c010ff58296c2e8217b105f84bc061336175b0fc38ec0614a20c51040487db411da08a904e4831224a030ab30ba54e406155617829480c20c42e813101840487f6c14760deb050d8356c1cb60c4906d882fc2440308c505228340c1db134018f8c85d0248030c4904c885d0250030be3059987ccc1325) (ReplayFast.packedGroup 6 0xe2b0b7282872622b080106aa83b046d492e1592528210a6c2b0cb306d982acc17660aab10948310a782b176b0b958f092682b0d850ba9490561496094b18f282acc17660e2b06b5826ac784927e586598cf941b652be58b728842267cb0ab305d982aac2ed63ae49af2c34ac4bcb0bb30bb58f8e253cb1f15046a4c7961496094b055982ecc1ad609ab1d72cca2410852ae5840087bf419ca178306aa82ed411421735046083a0261cb080106f187c541aaa0ec1074082c843e4209750669830f27acb1793072e4b5965e0223f1040d87f443fd60a5b172c8ec127ccb1ff1052c83364128a0e2904ba4a9963fe20e490ff0489966ba22ab89e32c28745c72369907154919619da0de307098be6415660e2b15ac8287416c63b1110204ae9619da0d6b0bb582acc17660aab0435834ac64a20c4298d2cbc0442220bf09f52c280c120634a49b52c200410860aab0559832cc11960e810590829d2694b312507094929619da0cd517a482352614b0a1d06018384a7e4b0ced066a8235413ca0bdd1b888212a664b086b05358f49615660bb30715835ac135622249492c280c108531258676835ac2ed60ab305d982aac1a5626109512c2874180608429112c210c784b0ced06f18240c75d12425842c82fa42f4217409812c2bb46b8a0be29fe2c2024178e39c5190849f1611321f9c9de2c30043fd60a5b05f885fc413623d809ae2c350c16860ae29ce2c20243f8e0c27040d8246c3f0e095b0fb685ca417e12ac5973c8384a658b2441062c48b1614c60ae29e62c20241676173b06f585fac1ab60c5b073d831245e8b2b6905f84dd16790217f093a2c5fe415da0be31f228ce141a860b4305fb822cc139a2f0105718206c3f8d3e45840482bb41d3a099d04fb822cc139a2f01040d87fac14b60bf10bf88c46441f20a9b06cd837ac14360d5b04238a9a418913385840482f8c65f2270505bb8217c11662bf91a408e2e447e2081b0fe88296c3f8e2e5905f8831441a520c4906ad837ac170e08ed0fb6834b43fea099305e982b8a4e0b08b315824ec1662320bf09582cafe46902081b0ff58296c18763605063b87f3c47e20bf10fe88b9646231360586008e014130a367906288294458d209590ba082e841b31380591fc8384441f20a5111f883a6c11ee17eb05968ac6257f3174d04e6823da47f30809157c823dc2e9a2e5919048314410ca1f2906248356c68d20deb18ec8d5c255f309cd15bc4cbe618020aed067482e3c10ee1f4d18b04e3e61a520c48947cc253418c6178c907cc2024199239d897bcc314414a22c6907088900256f308091a4088fc445d2081b06248cea414b60d5b05f8837ac15363118973cc27f41885367985f18366c7bc20a1b05a98e44244f309eb06ad8900258f30c01057682a6c13360deb040d827ac148e0c3b042c831642fd20be90fce832642e813db98400823144522299105aa82b943dea0e810658822342de21f7905514eae66e220aaa955ccb8e4108532b98bf582faa457308ed1f5487db259730e850f9c4d2e610360c3b1ea44e2e6144e0b2706f58246c15360b87046d8ec024e730c43042187bf45251333985a6823da46731f9f05a68267a5a7330d904cb4d4e610021ff104708338415b131398fed8f52242730b851a2c4f8e612060e12971cc33b41bc638390709835ac2ed60ab305d9821ac1a5636e906b14e0e619da0de306018234c143a3ad906b14df66118a0de30f85835ac1c260d03052282b625bb30c7305558914416c139d987648c06414a131d985c38de6243b31f11076c4fb6618020c59042c8208468013ad99588838aa55b31ff1046287f247ba13cd9867682bcc4f22087306ee825ac1ac530d9840087fc412a20d5105784dd66118a17c50478828e256b30ced06f1838ac1ad62c5896acc20043fe2095105a8828e252b3325904004c56617c60a27065388a625cb30d9b1ef08286c1a5a3910952cc5f043de1325984e88232411821ef0962ccd24414393459845685d4a48b30be304bd8249c69320864902cc264c2e8a086497ccca2641bc537998696823b24f33219906f14ee661ab6175b0fad837ac10360a1b0fed82cec128e0d3b072c8ba6243331f0b06b58d0625d33329905764da6666620842934cc2bb4187609471bb84ca661bd23768914cc20cc13253c9984628b2661bb2080e9a4cc36141325249986428e2661bd20b58944cc2aac10d60c4305c982d8a5e330aab06214dc66124e29f115b04ec661b920864958cc336c17913319840482f8c1b920b85100482db24a330bd10ba04e46610ca0e8504c94c46618020c510528836843f821740930cc378c3de60df304d9821cc111608eb1a0cc384c483308c506818f08250330d1105284c0661b362b7104764ffa618020bf10bf8826c452013be986548202417c60b290ba282fc410b60a5b06f58206c144e1f871f74c264c1a5a0b6c9b74c3774143926e99b908287275d30e1310208a4a265d30d210ba048ba610122c11040d8296c17e21729059487db410ca3f6986238246c16f5376990488316474d20b5895b4c2ca410c93369840482f8c12761f3b04bd87e1c124e0e5905ac82194195217450bb68254c13253a6984ae87e7254d317290fb64c9a615da0ed5049e8375258d30c1105284d1a617c60d5b05ad837ac2fd60a7b05c3821ec10ca1f6d0fe987d12575317eb041d4cea6101209eb0ff5837ac10360a9b0bad829441c220c4890d4c5f6418cd3ea992208bfc25d53085b052d8256c1bd6081b048d8291c144e1f8706138eb22495316fb04fd837ec1bd6081b050d8291c144e1f8704138eb2256531f0b074585eac11b20db904dc8340c15620ca29494c280c1439312985d9884a62ed632889f14c2a3c14fa0c010576823a419d20a8f0fcc82b3458531fdb061d828ec1bd6081b050d8289c3f0e2b6104138fb224f930b030fc14ef2619660db30fd982acc17660873055585dac2e56328913084c72619660ab306394fb265fe21f6c9764c5f641d9d36c99c64820024d930c4d04df4eb2615da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b11141c5f4418913c838600820241a42174105e8831241b620bb1059485ca419da3103042182aac15660e2b050e8277452063f7d059185dba5207377d06f14c40e1bc60be304018234c10662d2107094e80e12b62bfd048d836f4184e1ee29601c202417c617f105f8830c417a20c49059485ca410ca0b6d1dfec2d4c1d592bfd85768216c12b60deb048d8291c184e1f9d0fde87b8a63fb0ced06b585dac15660bb30555834ac6dd20842997ec20245d523d5c9e7ec2bb413d60e1b06f58246c178e0b47166487b8a7efb1f230b918aaf26efb0e1306c98d1f276fb0af51a404adf63f8e269d06de87b8a7afb08c50fc283b626afb0c0104048289c124e0b2706f58206c1236085b0ff58236c2fe20bf1113ec5d0417622c7d85e88312268fb0aed05f1829f4477a1ee30b71834cc13260927040d8251c4d320add0fce48ef618020bc704138309c1bd60a1b048d827ac148e0a3b04ad85d04658a0a210bf84aaf619da0de3050e892f41c5608d31b4c492f619da0a1d06518eac4125520bd86918ff727e7b080904f587fac1bd6081b042d85d6c467b17f105f887f446a7b0bb10624494f610021ff10fff8354416a21751058485e5c1a6e1737065b836dc14020d0107048987417ae303d04fc880f2607b0b4d061b480f611662fdc9feeca0d41bc52fdd86768e27410860aab04d582acc17660d0b0f8583a2c119609cb0615838ac1ad608f3050e827744aba2b5d04cb8c7d459ba335d071b4b3767eba0bb906ab8318c4d3a30dd857a8837610362f009faec231415da1f7906ab8318c60b92b5d857a88d7266bb0e95044648d765aca0c369eaec5fc456c20ec916084957619da0de30fff8288c2fba1fdd142e82bd4733a3d9d070985eb41b2609750f888314447e220f91ef04a17663ea2c9c982ec29f43dc60bc70413837ac14360a47051d87e74103232c49ecec7c34135a269d13b087db2733b0be30fa989a741036092715b08a7c45821269d85768251c3f8e329d8fce87b8c1aba0ae2964ec296448e9349d8fce892761bd60a469c4ec84741886371d06768a4a46bca0de29b8ec2bb413fa1fd7047a830dc125a0de512548ad841baa3269040d87ef47ee1211d867682aac5c3b0ab307158a4a24c3b0ced1dda822cc7f5a0a1d0715824ac1a560ab304d982ecc3ee6084b052582aac13161fab0bb58310c108617f91e6689db453da09fd18588395a53db0de305f187f5c12060e1306c9830dc13ca092d06aa828c42fe2085b052d837ac10360a270fc385c5413260b6d0fd6838da4edb099718fa8c5b45e02081b1ab68d1b472d9356d846287de452d9396d85dc8a5b66cda0d5698b6c378c19ea1fd71736c240c6129366d8576830ec128e1fc71ce6891043f3a08630f714d1b61bc60a23046982a8c5b1a36f5062b4feb613ba17f91f068310c15560eab04d582acc13660bb306b98342c3e160e8b05a58232c13960c2b045585eac1ad60c0b054582eac15d60a7304798252c1406302d04e687c54425a0c369796c2024178e1fc70613837ac1036091b06ad87e1c12b60b6d05f882cb463e1312d9316830f2425b262d061e8a5d476ea0d569316c288c54593a2d85dc8355a545b0823051882b8c2fe20c27048d8256a485b0bf10583837ac10b5302d85768265c63ea22cd0feb82f5419ea3ecd17808206c187609470fe387e74739b0aed19628910415ba09e29f66c33b4129a0e37064a822343fba210d053a48b36599a3ccd8ba6830da599b384d0f8a8378c5ee20d550446825841c6e0c3718a68384c69ea0d5719a6c318c469b082305718ba84104e254d843e820641436288c98a6c23141bc61fff0bf185eb410ea08351d90823145a7217c5042987ba46eb20ec29c26c33b41bc60a230bee87f745ee20d5504b0830dc721a0e1316c6896341aad2d8d846287de41371258d846283ae41d461f0d04d68dc345a7217c518468230c1d860ae316ac8209c4d4216e9050d821f4511b0a3b062c4c23610a60835053a8e6541d21370d846282f1419f20ec304118214c15c60c2d1a86c7f1c4a1b276105b64e4361bc60cd304ba884364b020e909f06c33b41bc6387505018c79410860aab055983a2c169608cb04e5822ac1ad60e1315ba838dc129a30f504cb8d3d41aae0c631cfa85f7419a6397506aa497d6186a08749cfac7c545dea0c5698fac2314158a09c5169c4bbd6187a36f5850c830dc1bd2082306cc82b8c14760a1b04134d3d6118a1f79042285c8c177130f5846288dd41aae08450b9185ee476eb0919072b4add6192a0b23044648dd61bc61f1506aa8a5d419a6397595e0821d252eb0aed0446838dc18c6087105f88216c12b60deb048d8291c184e1f9d0fe182b8a48eb08d9072b4e1d613fa0a0318f28210c1d5609b306258279443a93bb586768378c406a2d351ada8cd5444c935b5846287be42df2332506f18c2d4172624b507098300c63ca084304d582ecc14e61f1506b082352496b0d6b1c5ac2acc15562924985ac33b41bc6096306ee85f741c4631e5042183554155627b107554b4d619da0a1d0715834ac15660bb3052582aac10d6176b04218da541bc63c3505c98f8e2786b0de304b18234c1c2609fd1f924a0d6412a17e3174a480d619da0c430555826ac15660bb30715829cc12160a1d04628b3543df216f906b087c545ee121d58f8a835527dab081b049d87cec4dab0e5905ac4eb56188634b104d58358417660a72966ac33b41bc616ed1e6c889942fc62f990559835cc3e1608cb06158a95466ab09fd05c982d8c18d60a6b0735826cc176617b30625826ac1a96084304f282f741aa92a55867687ffc18860eab04d5826cc17660c0b0539829ac1ac60b630bee8377412461fdd05618bdc42f5a097507488e65413d209989ccac23141ac237d1186c8271451612e959e32833b26d2b08c50676828741c560ab3063982aac108628950f7c85be41ac1289597cc8b8e2612b09fd070948256574a24649f8ac5dac1c252f158400833b463ca27e504218335411aa0aab044a82acc1d02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9470fe389daa75d71f9d1575c202417c60a4704a3837ac10360b870bad8249c56c21f6d1fb5c7cb42e5a376b9db0831224ed70aed12b58adf413c609d506ea85cf419ba1f9c92b5cb32415d9396b857682f8c10c617a31f35c7e74138609929b35c300415da08990f8c8b44c3f39226b857687fa41032372a9a35cefa41011246b8ff882aac1d560ab304d985bcc2fe633f09bd5c3aac13fa39f09dd5c280c3e2a097499d5c310c108609fd1f054b6ae1bd635ab842d89aaa4b572b8106004e6ae1bb21f2e94d5c3764165d31ab9a558219243570dd907574faae1bb20e569755c206c14b626ab851885fc275570b19061e4aaae110e0b87125548aae1012172912868ef126957364305f1492ae16da38ab9dfe82f8a51573e0b04214c2ae1bc60e1306b58e2d46249372b9f2587e724e570aed04ae8237418b1332b873a829d42e2a17ac9695c33b4140608831c95ca2841439292b85e18264a62571fff0617484ae17963d250be54b8ae16ba09e29b15c300419ea0b91048a826041b21222b8be98264a78570a99042c4b0ae18860aab05598342c14b237309815ca42c1bc5202b85138d5f41bd61fb113e5c216c17e13bcb9c488308c1a1933cb850187c5410e93dcb8ff287e725b97080106768378c1cca0965057785d7c15be3e39043a4db2e148e094705a3837ac1036091b042d85d6c1c3623629265cd27410b538cb848a8343251973bc906764c32e10e61efd18644fd2e1802174111de8c12a4e9709eb1cd982faa569709c3151085d4a46970dad1e394f52e13d60e1b06f58246c3fb60bc713c54c52e13260bc3045c4f92e18020c1b051d85d04193208589525c206c64970c3b04a388e2a789708651625c29ec12f6244b86f58206c148e338a9825c27ac1c360deb048d87f6c4f170b4715454ee2e2fa2258a95c5cf62c1bc5338b861d88e2e3f8e2a8a9ec5c36cc4bca27e49ac5c36841721258b8bf88e62e10b60e5b04ad837ac1436091b0523828ec184e2a8b857689104739a1ee3042c87cf43f39248b970a8310a71170c430b9a8e2c41d55208b846287ffc5e170dd905d74dc2e3fe20de31f058210c15560ab30b79835ac2dd6088915398384a521708431e3989ac415553e0b9f528378a5c170c7d11b84d82e17c61f8704938ed8416d9320b85f18216c110e0b8705e385fc416da0ae3052987fd41d593ff385f188fcc52e638f305718294c6972357291f9c2c9444a6080905f185ca47de60e5305a98d43415c53ef399798206c14b61fc712b185fc255e7170318ac4cbce17c61f0306638249c154e290904c94e3ce10122b73040d8296c17e20b290b94821947ed20b6c95b9c202412f61f870432832a416d9357385f1825ec124e205894b9c20243f8e0c27040d8246c12f6095b17a24e9ce16520bf09539c23141c8a0bad06e94f1ce10860dd3164482aaa48e70aed05f187ffc14460bf918fe8e2cc3efa0cfd054987bfc139a08b312598faca5b67086d05c682fd416d939b386f585fac170e098711244face1c5e3ab3040d87cec71313ab3852d87f1c2fe20ae30be882ce4798a0b589259c32141c5d38b392e98b74c3ffe2f33045985dfa5e671fff1d99822cc1c9d3b33840488f4c7466280105138249c164e0deb040d8246c10b61feb046d85fc46c673fe91141498ce5fa608089d19c2f8c2e660d3304c98289c124e0deb040d8216c3fb61feb04a38df4c17e12fd39be18e2026fa71fff061783004658a2441121248f4e3ffe08b310694b74e3ffe08b306ff4974e15da0be30fff8e34c1a861f4306ff8273455a526d386f4832147da92ad3981285f1c2fd60ebb06978d34e1bd20c850f9c4e34e7ea61fff04e68834e199a0bbe9fa9c202417c61fff1ca982f342f9a0c4f0bbf82db43f0e081b0fe38cd8a72a70c0106f18d44c18822f13070788c4c7efa0e1306c98914c44a70bf1072d8286c14763d489229c202419da0be3174982874557a0e2b058682acc1556084304018f5243fb60deb0bcd8289c194e0d7104c982ca42e5208329749c202411461f8f05d88f5243fb60a3b06f58286c1ab60e5b062485fc43fa20b8e9049c289c7e270deb189c4bc4e7a92310105428de2276270c8506174ac4e190a0de90b9c48c4e118a08f9105e4b44e183217409a89c398c6c460de31a318fdf41c260d9317b18b58c5bc638e311098998c17e122138600820242f4209b1062483b24159227e3040d830ec128e37e39220821624fc70be304bd87e1c124e086517b082db25bc71fff041f8bb8c13ba08a31f918b28c7ac60a7e9771c33b43ffe0a1d071582acc1556245105d74f38e15362c7906f58291c488138e3860088ef43dc60bbd1f918a4025ec70d5b0bad837ac10360bc719b1cd58c4d3923638bf88f58e4b860bf096b1c998c2fe1356385de87b8a4ac70d3905714e58e180208090624835c417a21f9b195c85d024cc7085b04ad837ac12360a470613891043dc534639191827744d3a081b04cd85d6c12f60a870fc38fc8c594617f105f88300410121fff1f5185d0417a232a30624836c43edd3ea38600820246d470da104d88312419920b909951cb00c17a20cf516084b28e15da085b04ad837ac12360a4706138ca727e470aed04f58386c1bd6091b05e382d1c6539232386768378c143a0e2b049582acc13660aab0fd58210c11a60aa29b11c7ffc56fa3cfd040d85d6c12f60a8706c387e1c124e0aa71d0185fc417e231c3070b8f30a6f870db1163e49f0e19da0de31fbe8228c1c260a1d04fe887c41c5525c38600820243f62227c98e1c300410120be3197e823d45806174104d887ec462860c489e61c2004180208091e418990c668617410fa082f441d020c4913f282ca42e52310299a1c202417c61fff04d887ec42f620c490fb78c50e1d920ac905b6821946c871fd305364990e10020c010404833b41bc60be30fff8fdf41c260d9304c98a60c143a0ddd045189f941d021f410ba0826c43f620c49053f83b2415923ce105b64a60e10020c01040485cac10e61fb3074087d042e82) (ReplayFast.packedGroup 6 0x2cb713db8292c12960ab305d98df5c135609fd1e6b8280c1b052677867688a4419660eb30fd982acc1366087305258332c2e562937067282154143a0a03053a49ede10021ff1165b8292c1c960d4b0559826cc2f660cb30b798232c3e960cf3044487bc413a20d49074087cd4112a0c83053a4b2de10020ced066a8235419ca0ae51a988fcde3e2a2980979bc7f3c2e9a0809197d8b12c64960c49040d87e1c3e8e092704538f8da526f0cd51b1b8c75c45213e378ba68f52c546d3637866a835543e2a2ed6951bc7c0c165a0b6d04d68dc24105e33190fd689f8c698e0dc315a587ff4427137d786f18232c1ad60e1305d68240c1ce93dd7860087fac187609470ba082fa4658931d79280832ca43af3b8b1a9e82fc25daf0ced1148821543f6630cb0b9a4cb5e58061740916bcd82c18913cd786768292c1c960ab304d9838ac3e96392a906bc20043fe208c50fff87c04110217610fb08238415c21f09075385e9c16ce0ce7060b8385c162e0c9704848861c78ad3a57922089b9a54af099306e18895e1a5a34149e2bc231419da0969154b830cc1466328906b582dac2ed617f90559826cc1766174b0665828ac1a561fd91f4b833d4462e0de7158b828727d2f1fff10f387b9c66562d2b194b4aa5e662e2c96994bc319c1bce3c979e718a062592f09f9045987f646496081b1a408ef9c542e3916978bc2bb477360c7d076e83752562f1efd1c8b4cc5e2e9a17e6918bcaac47a2f0a030f8a829d26a2f0c2d059a4945e7ef617f09c8bc33d455620de71450833942e96388b130bc2acc1ad63288950bc7bf418ce21a906f3833d41a220a51054d8366c1bd60a1b05138211c5002337104764ef9e19da0cf515588379c53ce09fd062182aac5c3a278694f3cf82c4f0e28aa90f3c2b347dcf24a917758bc026dcf211b0fb649b9e3dc63ce704f14ab9e3dc638e704f148b9e3fa2221a9e73c2bb417c60ba30fd18f9aa71cf0aed05f185f0c1b861f9d06d18264a6ecf0aed04a387f1c3dc609e30fd18d1027acf08c505f18cc9c122634a706f7830fc191e0bd70f738267c1c7e3f471653835d468ce3c4b04c285f3a68cf0c01040482f8c2f0a0b250be9832bc160626a7065e87b8c178e1fc70413837ac10360a1b0f8d8266c4fc60a3b04e482e441b220ba1042c49a9e3fe2312104218222415560a911d704b29e549634809a53c2bd4101224a91b758206c12f60d870fc38ad843eda0dc90fd68c6aa664f274706ba8aac415ea0cf506f7830fc191e0bd706ef8267c1c7e3fc7065e8e51c58963d4b19258d31c10361ee3063d8361c58f60a6d063187d127f8f0be319258206c124e099306c988f1a678f0af506cf48f1e17c6394716258f52c64960b25040d824ec3e76092710638264c6e160a231a6382b8c18a617cf07088b902698f0bc70413837ac14360a4718234831e118a3f4786ec832ba5e8f0a59054882b624e8f2887040d87f1c4c8e2347860082bb41aca0b6518848367a728f0be3162582194170a099305138f3ec124d264785f18e2e4132608ad05c2823b42f0e17eb0f938ad2c58912847843182de2608f0a3b1023c9104650e32c51bc3cd9ac10b12787867682aac1d560ab304d98232c1c561f4b053a87c54530f0a1d0f7e8a282430f0dd907334fa1e118a0a2514c88e52410853a878fd988a42550f0e1105e44ca1e17c60bc706f587eec144e099305c28cb6a510f371905f14c21e118a0dd906074fc1e13262f0786e1834b41819270785e38309c1bd6091b04f58356c12b623629a83ccb144882226a9c83c2db4170e244b0fc34841e79c60c1105c84b81e14360a3a9b03c7d041d0126079e7182e42740f0be30fff829fc6d96202b1cc58910413260bf10fd88bfec477a09c304f14bfee15da36cb1b7d87e8c3f392bfb8b798f9ec15661efd178c4b7ee1206234a9afdc2f8c1ab608db06f58246c178e0b27149582b8a6df736cb0fd889104477a1ee2997dc356c2eb63cfb86f58206c71f534fb907d85fc249f70d1907404e3ee3fb60bc704a38aa2a41f7363304044fdee10123bc50fe8831224ef70de3056983b4c13a6084316c0832325af70801067682da42ed2279894bdce62c7b760bf090bdc36b444f53e7b867685bcc13e60ab305d982aac1a562a24913dc300c16463c72963dc202417c6175b0fc38249c189229f105b64feee10b60c5b06f585fac180e090706fa8243247770deb05e34f6ee10120db114888d9b24b7708c51f5582bb47e7620bb185d85e945002253d05138249c10ba0deb040d87f6c128e1f9d1048837a418ad30bb959d8ecea4177269b04624fcee11660c3713cd8e62c4d553b3b93cd894f25677085d074c8a26c50b63e5b1e2d880ec62760ce515ad4c4ee4eb60cf50feb87bf4188609ab05d98252c1aaa08c50fbc8355c3fb21715071b8318c469a0c36901dcbd6c19ea1fd90feb87bf419ca0c430755826ac13660bb304b987d2c105608f304a58b4e41aaa1715071b8a92c3f0e0927116d4cb6e3e8a0864916dcb36c185a3f5a966dc2f8c3ffe0b6d0fd68264c1b260e2d1fadca99411692f5b85b88cd6c4eb72b5b0f7e8eb5256b70cf50feb4cd6e11ca0ce5061b87f5c125a0823051885fc41a1a215b9e908316a7cb708c506e283094651239eb05b5826cc13162c5a9e2dc2bd417ad2c5b861b8a8b45c360a231d164a16e6d36081b061d8251c3f8e2a8b13cdc2f6418ad3b9b860082bb43fd60c3b04fd8251c3f3a32690bde82754132a08bd0ba0824843f31369b93f5830da4d370c251cf54ea6e3ee608f3067982acc176617b30715826ac1a96248a944dc35d42eea0bd7060082bb46236081b0ff5827ec128e1f9d0bde8c9a413aa09950ba082054186d311b8fec8edf2423708091fb582f8a5c370aed05188a8b42fe2086312654c86e1862221b8624826c42e812c1b8576895ac50363dcb06ea4a06e1802326912b58205413aa37eb84ca85d024fd7080905f185d6c3f0e092715b087db41a5a0b2d1bb54e7ae118a09251944835ac5c622d389775c206c6dd7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeab04d582acc13660bb305658272c1c5608ab0fa5820ac3e56094b0f7a88bfc1036175b0fc395b0410aa08a10b8a87c54fc02097f050e8230415821efd072e822d4185a1793071682db414922d70ab60c2004118a0ced06aa8339415ca0a1d3f008280c3e420c3d32c0891cab9837c01060082bb4b8820d650fb282314511208010404833b41bc61fff11078ceac15560eab0559826cc1c5608ab06b587d2c10561f2b3d208215411421f153f008287411820ac10f7e822d41cba0c2d046185e4c181a0e1307168381c120e0d070fa9829241bd617eb040d82f3c1ab60c5b122c8e9cc18917a418400833b41aaa0ce5057282874fc020a030f908c4b2b8830809057693a04193a3d49184387f6c147633ab06f58286c15560d5b072d82acc2fe20bf105658272c3fa20b310f7a8312417623ff30fc78288c2e2a088ca9c0d320410be6d80a1c0c32145d317d81b2c082312bb030dd906d75b606d5020b8f22c087efc9d01658186ec87eba8b030be30449822cc139a302505e38309c1bd6091b04f58356c12b634faa740c22cc139a324b16258cbec7a9678011e6f5aa0618020809072085b843dc21f17074b822cc139a287ea640d920411ed748199d5952061bb20a76b240c2314452221ab1347562061aaa0ced0f8a828743dfa24df05da8360afe03080905f1824141a0a1f67066b85c3c13de1f1f074f825a43fb208b30bfc8219414f6097b06bd837ac10360a1b0523830ec6a0d450191358cb12f2030aed0f81837a416b20bfd3b0085d744cfe083abf00c20041ac231c90740538061bb2172ebb00c7c0c4e560bfcb300c231445be09d906ec828941d8a082504b4822ccd80142018fa68945af803280116d58289ad80309f91fff5300641ba1fc6ba00c202417c60905068282192f003080905f182f342f9a0c4f04af823fc15fe39069fffc202417c6298f05258352c156617b3065985bcc11960c2b06798abfc179a17cd06278257c11fe0aff1c838ebfe2e9a0dbe957fcd5fc3f5e247e917fc7fac14b609c705f885fc44b560b310fe8830c47ef6097f1c408356c2e2a1f0d0531837ac135a320a96bfc206c3e75357f857682f8c1a860b430fa1834bc68fe0ae30be3899fe2fd60ebb1a694a9fe1802080905f885fc4580622e69a3fc5d3418fd247f8b978259c40fd287f85c888b846495207f98438defa7f7f0d2d06e1834326f7f09571adf49efe10363bbf84a3891046ecd33bf9cc5837c2477f0809064482614635535bf8457886fa4b7f0a0d073683632537f0ba30fd682632437f24bf0b788afe41d5e39df197d8b12c6496081b054387e1c7abe0a76925fc2cc47e7e2bf91cc582fc414ed3f3f8f7883b4463be2adf0757820043fe2080905f187ffc65f6324b040d82b6c3f0e09270553826bc77be088905248274418920e8104368225419420b6d06968264c3ea6174505d185eb41066080304ba4ef7e3fe208090be4820a418922f3704c282cb4550d39df8ff58f12462bd31df840087fc419623650976fce9441d0136df857282874152a0e80956fc5d34129a09be916fc9054531d3cdf840d82a1c3f0e3d5e926fc7fc43dfa2281145085d243fc13f5f840087ffc15ca09c104e885cd4166a09fd07164f57e180208091a278ee2c17e22c03110d4c57e13d60e1b06f58246c178e0b4715074e97e118a0ced067a8f27c184a0e251944835ac16d6176b0559826cc17660a4b0ba582aac19960db306958f45c143a319f17a78a53c55ca083717e74c67e10021ff107288354416a20a0106808282473d6229f8ffc8d87a793f362f040087fc4743e0e5106a882d4414020d01050487f5c5c3e0ab31227833944a3e0e4b04d9825cc3fc1251f86aa85c541c6e09f912dd83934186d2e1f873987f826c3f25bb0fa6830da743f346f122782acc1ce60a4b0555833ac58de301f15a7880ba603f0801060087fc4101208c506768378c3ffe298f19d58230445220dd90ff083a0418120d21044a85c841aaa08e5049a8360c14060903050e824ac1a560b2b04d982ecc2f660ccb06e5828ac2ed60ecb063a8384c3dea17ad12d08223411860a23153787d4411a20ad1051b8365c17f21f4d04f88856c12192a6f8bfc829dc57f223bd05714b1be469e0cec9a37c20043fe20de31d978bcbc3dfa0ce51d578292c1c96094b0559826cc17660d6b04b987d2c3e5609ab069a8360c2e9209030ff08384c1b823d649d57c20043fe2298f06aa82304112a0e81065982acc1ce6174b0ff085d241a692f2f841b8ad3c482a3fce9d97c2004118a17790412890546e9e2f4f14a7823041d02089506aa83394106e242e9b17cf93c3fae083715a7890547f9e17791c178bd3c485f330f0fbb4e0be489e0ab30555880be469208429fe7c9f3c5f9f1f770ffc8cc3a4f9f1ff106768378c5e9e244f055987dcc2f16084b05558310c10860a030481828741a56172b05d9821cc13e6176b0fd98a6441c2622910f7885bc43f262ad91c28822225e9f3b4f1ba7cae2c2dfa36149da7c8a44529d2b4f84628cd3e1bb20aae91a7c3acc3f6609b304398332c2e56304e94a7c200419aa2be5046a4f93e180208090bfc8923c1ca21f5104688813c789f0d9704f88d13e139a398a9227c33b411960e2b1827cf45c1439204f84628efdc144a082511bb49e3e19da0cb3075987ecc156609b3043985d2c1996172b15874a63e10020ced066a8235419ca0ae5157b49a3e6c2a09fd06f1836cc519627e505d98300c7e29248f977b833b467560aab075582acc136608cb071587d2c561f3d1714c34cc3e1802080904e68c92c65f62c4b1cc58f52c77160bf1040d83124150e1f8704d88cb5a541f174d12208ab9a441f0ced06f18292c129631e5055982ecc1c560d6b04d58bfde18861efd04fe8c29277ef0ced19d5899dc155609ab055982ecc11960e2b04a58f45c19aa0ce5050e4bbde118a0dd905128209465ed2af7844a8fcda65ef0809072b88ddc14ee09cd19258ee2c65f62c4b1cc58206c18920bf1054387e1c13622c031fa548dde4cee) (ReplayFast.packedGroup 6 0x6b099e1289f92961309fb3984c29f415a9530985ec87fdac61317a514008289c124e6d0986f58206c2df65ab0aa84c2bb417c617c306e189922b21308f515759bfc4c412081b04fd9102282130be304f187b8c1b862bf0a704c202417c61fad04368264c18920dc3109c5a826142a0c0ca504c2f8c2e660d3304c9588263fd629b1040d85d6c124e211b15b05d0261bf234faaa04c2bb45c164409860082bb41baa09d505f285f94a01337eb0fce580261012175b116b5ffc610c624c8aff8c7e8c49916ff18bad87e1c124e36e715b059fc6c7e243f0a3f8c378c2e961f4b0559826cc1ad60eab185058fc617b20dcea1f8debc41aee4df10fa687e7a9be30c0104048c92c689e2c4b197d8206c17e217f104cd82a1c3f0e2c031b518fd2abde30de304658332c156609b3055582dacd5617af184629fac4133e557105198ca241ad60b6b047582acc13660873052585d2c19960a2b06f992dc4109a0c4d0fcf904c46496081b0fc395dc410ea0c7504419b1c2aee308090fff826b42f5a0b6d0be4883c296e31ff106aa82a0c13061735069a85d24111208753ab8c28a414e95571b338905c418be5e710fcf82acc2e9a174b055591ec46495417184a6951c43f3d5e7186f18232c1ad60e1306d68b72acce309fd2d389e9c62e9a1f9ead38deac43f060aab075582acc136608cb0fa5829d4d8e317350f8882f8450fd547186f19bec4156608cb06b58b72c1c2609ad0fa98a92c80e30be30fc38249c7dd16fb18ba582aac83620cbd1bb391ec610361f8704938229c1b9e0de305f187cbc16061f83057e9e6c4199609b305b58384c3ea62a56bcd8c29d410ea1f1104d68981c16da0be11a8b506c648a21f2ebf58c5e5415ea1f9f119c99ac44fd556b19a4099ac6103646b184fd96ac2f5630b030f9756ac65e2e2698b558c210c5cda0c42b958c28b410a552b1840d8dd9ac5632887160850ac6170e1f8706f58206c1ab674b1852d90802a9632c81050e592c6604a30dd0fe35e2c615ea3ee6ac58c2004118a0ced3d98829941cca0aef066a8292c15660d6b19448e6ac1bc66ed117b85ecc610020ced0fff93b441ad20b690bb487da43f4e0b970fcb8243c1a1e1f0f04278293c1a9e08cf058085fb441927a30a898c30ec128e32c4a098c356c2eb608db06f58206c12360bc704a382c9c541d7a3184b485fe4118a5fd10619828cc12660dc506128ca241ad60b6b0559826cc1496098b0fd5823541b1e174d0b8a85e3c1946334d06dc8283abfa308c504598b264101e2c51046285dcc3e162d7b04fe8f1045ee209ab05d98363c11e6174d1cef8c92c65f62c4b1cc58206c150e1f87058185c5454fe08d90fdb82b14138a0c451e985bb465cda31e4a768c23143ffe45510b9b8387cf9a20ce5066a8292c15660d6b19448bc2cd4a17cd1aa688231414660e3307129ad42a9a308c50fff8a63c5e16220eac68c20043ffe0ae505df83a04199a0d211cc58fd2c186217f0a7a8c216c11b64200aba8c7ed4176a3a5ea3a8c33b43e2a3ab919d55ad4610020ced06f18384c4d1e0d6b0bb582acc17660a4b0695833546dbe08d4a2a8c7fc41bc60e992b8882014180a0e050bb385d5c11ae0b0f0b7782c7c193e0d093328c25a43fb2771125c892942d4a30ce51e58529462ff208c531c88a63c1496094b055982ecc1c5609ab3f8883094124a0b2f05258352c156617b30f85833cc3de20ed1145882864139e081f0411832141bd20ab906cc9ae4657520ebaa5c8c22cc2ff2439131c8d3a041ced43919148829841cc20cb3075987ecc156609b30439839cc1496174b055582dcc1116172b2e4895a441aaa26310f7e8cd242f05569186728207c7d82174d0bc18c92c15fa081b04e7824ec3e760e59124c5724619da0e912c4883394143a0a0316379e246186a1782ac48c33b41aaa1f15050e87bf42f060bb5126f5fc46188608430f7e8fb04165d771194d582312ae2308010ff8823148c220e5106a882d44134e17970fab83b5c1a6e0cb706db828041a020a092b0882dc4417609690fec8faac441e253d067283554116617f9185d825342e2a0e36ab08c265c1cd2229ea308d9804fe021fd9060082024118a0969280887d4411a20cd1320888a444d1e0e252d90590461b2e0bf904f88316c2fd60ebb3808cac4c14ad501184629a7841c4a32891347835ac16d6176b114882acc13660bb3052585d2c15560ccb06958200419da2ae5050e87c5414060d550bc182b94186a7e0105908f45ad3c309f9057682f8ca7024b6106ce82e741a860b43044983a5c1166174d057182f1c2f8e1fc70613837ac2fd6081b048d827ac1ab60c8704bd87e1c12b62a7f2d9082fdaf1c30a9b04cd837ac10360d5b052d8945ac1c30a310486503861c0e09070683837ac2fd6081b04f58356c18b60e7b0bc382a1c54fd4b61860082024a2c20e4104a085b843dc208490f8b82e441536099b06f58206c148e0a270fe38a004541d5161840482f8cd0c20bcd0fe68313c12be08ff057696c8415ee1f4d051885fc410b60c5b072d837ac2fd60a1b052387dec120e0a3b05068383419ba1f9d124882452d0c362213830521862e9a2ca6b830d6c8416ee087704fb822cc10020ced06f19ec8415560eab04d582acc13660bb306598342c11960e2b0455835ac3e961f2b05d582bac129674a106aa8339415ca0a1d3f008280c61ca0b2104ba829d41c2609ad061a820d41b2666a184048398c2e9a32fb19258206c3f0e0b6d0596831246ae61f050429830e41d8574a18400833b41bc60855045087c54fc020a1d046082b043dfa28a1072e822d42f6a17932390829dc14b237d8a390d520411897b21ba4082312b64308c506768378c45220a610730832cc1d660db30fd989a3c156609b305d9821cc1bb20e73052585d2c15560b73066585dac2e565881067282154143a0a0306c1827f4126a0c35070989e3c10ea0bad074858886118a0aed05f182dc43e9a5cc1074e826743e3a1713045992084cb0233aaa410c200410120ced06f187ffc1556)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4904a487dd43e695439846282b1415f21f79341c560e63ff27038b41cc23645de21718b81cc22cca07309cd38cc93a0280731fff304c87bfc1bfe0e17048b85cdc3e6e0e4f070f8247c16be177f104587f6487b163d98fff8ec4a87b362590bfc9d762bbb3080905f88ee2cba9175d98fff9fb64d1320d5b0bad837ac10361fdb04a394766658a37e337ac830bafdb348d90fea85dd43ffe7ad905d789b04452272e8bd6cc7ffc2dee68d9061992824175e241539748914416060aab055982d2c17aa31150b8a829fc1a9a202ab46cc7ffc933148d98fff87cfc98921f75134788a44ceb216f6b7acc2bb47bae17e9064c87e72ceb308c50fff87c0c482a4e59061987c9494127349264c8289c124e0aab06f58206c175e0ab30fed87fec128e4fe9058187c2c819216f50fb78286418a21f8510ec5396610121fff2c68835542e2a0a7f06a69eca465f63b8b27e48e81ac4b308090fff82294194a0aa537cc87cfc98921f75134788a442dee58d1120a835542e2a0a7f06a68cbec731621d6b7ccc23143faa5999061287ffc2eea241505d787ffce5d226c105818914445220aab0b7b82acce3320b4b06a682f5414fe1715188a566663ffe7a9924ccc834ce3330c0104048f52c65f6398b1dc582fc4189209b1069485d041422287ebd4cc7ffc2dee74c92d9452a66144e0b2706f58246c14f608db344c82192d9330c952e745326615360d9b06f58286c144e0d7b2c4cd282410c968998404821a417520c48a84cc364c1c25609984b4948641aea0cf5106b91544f7d2179f075f87f5c131e1fef065f85cfc2fde0be7045985fe4118a611919a78905494322f4f330c8200419da08d5066a94ca43e2a17c13aa458466118a08250612890543fb2330f3be49e864cc332291136082abaf43308d50f8a95d445e294a198fbb87f64661d5219b5f49efa4e0524cc90bcf83afc3fae098f0ff7832fc2e7e17ef05f3827e43fb208b324308b29c139a094d3be48ad3cf5914fe98ff5830ec128e37e31b358cb12f7d30ea72664820dad7d31fd52fb452fa615da1f9d05238391c1bd617eb055d82eec8bd20d79043283a14429145e985f182c94168a314ab4f4c2f8c1132086305de82de41b760deb0fed82f1c17320ce305e1824e46be146e98576826ec2f76094737a49fd22e5d31775120a8a794be5142e9a6008c092f9d3226b062c573a616460c3cb674c300410120e4104a085b843dc249690428563a62e9a1fe6b474c2de41cf21f63047182c9417326b910f9c57da6ef120c010404999a4d7520d4105a087d4419a20b890bc483adc2f6e756906d28a004144e0deb055d9c042ead3656906888295acad31fd92b34965a2f2d31ff906f8565a62ff20a5124b4c2a6c13360d9b06f58206c14360a47051387f1c108e22b8ab34c5d34146d66698600820241c8209410b7087b8413c209a70bb387c5c1d2e1fd9042882a6c1d360deb0bf58291c2e760a6705769eea43f3a09dd0bba8259c118a0dd9120a8d484be52229106d382fe4d5017ba986fe85fa42eb16ba984629b6a413b20dd904578303c3f5e0c6f2a245b6a6cb5208b3205487f64f89165a98459926a28b531f03075a9d124156969a98bd082a629353080905f1902a4ad520905068285c3c13de1f1f074f9eca2ad5372a9066f8277c9a923d110fec8884414a172a98576932a4133a1fd93a94823b4125a1fbea654da2a4159e4689040d830ec3fb217f91ea45a2a6fe521fd93a94823b4125a0c7ea054d5f24c0517f298fec94d22be530ced05818d4845e2a294f13748ca228e5309cd3d94c7f64fa915b29a4a494ca2d6532a2119888f582e653098506ac54ca610020ced0bba89054ee922f4f1f9b82352ea530b870423837ac14360d9b30e4564a6125a08ed05c385e1c3f0e084706f585fac10360a1b06ad85fec14b60d9b055a826d484020e15048883a94dd920c50b114d70a490520bf92100570a618020aed06b285d943eca0b1d055a83ad4181a0d111988520a6159e5788b814c835c3eea0de6b014c273415ee0d9704bb87f644e894fc98ba283122ef934cc90fbb55f268f9267c98ba68207a8f936bc93de4c5d341b1d5bc995288ca22d79373c925e4c5d342f7d73c9bee48225c41ae43c98bba87b9afb9356c92ee4c5d3410fd6dc986008202417c609eb06ad83b6c144e6ec90ba08312413260c711de05872618a20a51050882444dd930c01113c82022ed931fd5262455b262e9a094d061b9eb263f3e62c933a45ab26118a0de30692822145b6162c9ba6482f7a859308c504928a64472927348a664c7dd48aa174c99148832cc1b661fb3055982ecc10e60aab0bb585cac2eea6b08a064c5fe46fc57f498fce82264508d6f49840c87f0c197177498bba89054e091674985ef98124137d7b498fec85fe4594d6b4985f18324cc961734985ba8ceaaa6934689040d85fe464957d498bfc8f12aba930b2906245b5262ff23e28a6a4c244459c17549850e955261c560d2b055982ecc3ee609f3119852526100208c52b248249465120d6b055987dcc14962f910f7855926c89229910b79827cc1be60ab305d9821cc15560d2b047597122f89317f93c00571262eea3c251f43531263eea58b0ba24c34442ff954498bfc92122c89308010bba8ea6c482a2a59066a52126792e0eceb824c5dd4112a08d4b024c5dd42e2a2415046a57e2663be16f0b7c4cb5fc1ab14f8986ec85ebaef131775106b55e2618020aed06748fbc2f7130ab305d9838ac1ad609ab17fb8210ac7130d291c4450e2610120be324c482f342f9a79892a44835b41b4a6688bcc4c7e94134a668904b652626c31209a536448d902c3130aed3a449ea241b4a17bd063e8ebaaed130e6905fc82fc2cd1366b10fc351a26124e5c88bd44d6424c412280105138249c1bd6081b0b7d8251c88115c8994009bfc2d9130d5b368485d6ae91362092b845522610120be305e685f34189e08ff057f85cfc16da08f505c387e1c1bd6081b04f58291cb6115709b1849bfc455d6081b2d84c27eca811) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6615328a82cb417ea0e6d062482a641762086106c65945610120b6d043682a3418921fd105065c456125a7e65071758456149a0bcb0be582acc17660d6b04d58ca246755661586008248412297a158bf58261c14d96a158bfc87f6450fd7215840482f8ccfca17cd0fe6820b4189e095f047f82bfc1a260b6d0bc387e1c2fd6081b0bfd8241c2e8e0a5b067a87fe4caca17f10be1820348b5167e5860082024bdca0e4104a085b843dc20de10fc487c5c1d2e0cf504768ad842f0e0847040d85fac14361fc70ffc85fec2e8e0d9b04da821442fb26b28af72c2f8ca1ca170f04f787c7c1d3e0b13067a823b4170e17870fc3837ac2fd6081b05fd8301c2ff609070ba38296c1bea1ff932b285fc42f86080d0bea916a2a1cb0aed3fb282674f2c97f65b1b2833d4d9f208ed040d82e1c2f0e0a5b0683837ac2fd60d5b0bfd85d1cc45163658ffc8c0943f8e081b0fc3833d411d97565868b8225c41ad6565b5048f5828acb17eb05ad5e59615da0be3074e87df411fa0cf52c9458596467a0808a0b2c33d4b8c97e6584048216c18b60a5b06f585fac10360d5b066d87e1ce4ca2d7105b65c9963fa25624a932c83c416d9626586ad837ac178e0ae2ae32c7f6498c96c659f9e896aa98cb08b30bfc90ba2a8cb0d31045c591961baa09d5042c8316410c209210ba05c1962fe26fa5188c82a6c1bd60d5b3a045be96101209eb0ff5837ac10360a9b0bad83144f24a0a50a5d2c20243f8e0c271fe28206c12361f8704ad8dd129b4b0bf1051d8286c1cb565a58ff4916961ce21740bcd2ccf043fe208c506f187ffc188a0a4504448384c2f5a0a2d04fe825d43f2a08b4b352d4c943fb217f9057a92092d54b0de3070995dc416d609b3051550a96a24a0de2be52c20043fe208c5067682c0c3f0a0d25052c8bbc415b208d9074082a4412320889050e87d2416921efd0f72822d2ee4b1ff104628378c198a0c45052282224e5620e12b992cde1c18b1532586d292492c64b09ad181550c961b4a280105138249c164e0deb040d8246c9ea14525845992f12f24b0cc91c7c5649617d217e91b955249615ea6308b892c37a41b3151258b79837cc57f60ab3043982aac11d62ac4bb12c2c0c19b15625858887cb4130a0bc8bd12c231416060c45056c528964e720cecb912c200418020a190f8c83b642e820c911b035309619660db30fd989f9415660bb3043982aac78294825b3589c09612f61f8715b087db410120be331588b0443fa63b18abe2c278c3dc61fc305e188522b78b09470fe38a902978b49f926e282a3c3fb23b7d040d830ec13f23d48a6e2d97141dae79f905eb5971618020aed32fc993141aca0b6538e2ccf1c1b3e1fd913045071610120ed5130485bec3df609fb06fd83a942fb20deb0bf58206c14360d5b051382c6c13361f8715b08396c3eda17f107648a622c98b09f931a2513161baa09d53862824841dba5008b862c3004fe8a1799043085d02fe8b0aed23a28375413aa1799060a99d16117a1f9ca3a2cb82c15d97b458fb6834b440116b458bc187bf4143a0919161058d16118a520526a283764b80a0caea6a2c23149b0a0a330719837143f8a092538a2970141bdd714586f19b6141c260d6b05b585dac3ed608eb0559826cc176617b3043987dcc17e6174b05558222c19960db3069585c2c1be664450fec95116f1620caeb222c20043fe254053da487f64aa72324b06ba833d42eee081b06ef87e1c160617830f7e85f3c14b22631177882b644b620a91044497c1452b20ec1051a9e6c2db0b5c05061f536163fb278b106f7830fcd3094585840082c8411420974b4c2c7fc4f692553919258cbec1aea0cf50bbb8206c1bbe092704539cd248592268f2f7882aac1d5609ab06d582acc13660bb30bd985bcc1a161f0b05c5838ac1ad61f4b047987e2c8c0a17c9044497c14195e0b03258257c1610021ef10b788274463be0bdf074085f7c1162334d06b752c1619da0be305ef9641415fa09fd0f7e8c2ac2f9e0a1d0fa98277413265509112b564163fe241053502828b43e92223118555041610020e81064887c8411426ac911008f5f47cc9460584048312414923d66b502c20041d8208c1045a54816118a0825061282b14d8095c05857a9a7e2d80b540522028208c17bd5405857a87f647dcd44058462837bc187e7b4906ba833d43fb2553906ef85ddce6921f790555835bc15660d6b27f48206c124e63f905718209c4a9a26a0b1fcc378c17c60a23063185e8c2fbe099316fd94262cbf31edf071f9e7e615ea09f934fcc7f64ad6149f986768378c3ffe179532dc8290c1c86094304098304c112e0a9704db82edc199e0a9f0f6f833fc2ffe0bed04ff825a43fb240f8b67cc33d48d114cf984f587fac1c360deb040d8246c178e092705a38910413c6396b0f71503e6eb7208b333bc57de610120865198c8312410da0aa8b3bcc3a642ff2503906fb941e445220a610730832cc1d660db30559826cc17660bf307058222c131609f305858a644101208c504378b76416060dc50fe2824bc14b23ce3046c82b641bd20c851dcc828642e321f1105488366463420ab105c88c9041876177106bf82f841c22081b04648253418920c2d15b9541e610de4db906ba833d4157e0b0335dc85e0c15fa092f043f85d344da6324ab5dcc2004155609ab055982ecc1966094b066a9c12455114db9a3e48b29aeb7308c52adcc376410dd65b98462833b41bc61fff201c839f412fa0d7d05be85df414260d170b8b822dc156e0b4f0b8f8237c3efe0bff0f76837b42dfe096927c485ebc118a6539061983714184a0925399c85fe4aa721ef725e4942e43fb22ca6a85cc35d419ea1783045f82aac1d5609ab0559826cc176636c90fa5820ac11e63f5f0f785cce6ea721ef711488d4843fb217f906ba9af24594d75398ffc954e63fb25038b29cc93c415560eab04d582acc13660bb3065985bcc14161f0b0fa5823cc8c7222910f7b87f64b07146398ff8828bc2fb258390f7b8a644a87216f10f7889b4448e2) (ReplayFast.packedGroup 6 0xa0319e59e2442ea96aad8be482244a36a09ad1dd558ab610020de30fff8270413a20bc1045a839742f260e2ca256c23143ffe50acac56c33b4143a47511894834aaa15b0e331944835ac1566174b0fe582aac2f060bb5114085cd42fc20e2cad96d70b41ca21f5731965ccb6a0ea0996a996c2ec458f5632db316904b4148e0e4704a3837ac2fd6081b0bbd8381c178e1727057d85c1c2eb6092736c6830da825b24410fec948b4144e0deb0fed82f1cdee9662d85c387e1cf45b0deb040d8291c144e1fc71d2b548b674ae0827050d9f0b614764500ae16dd3d410360c9b04cd85d6c18f6097b0fc387d1c124e08a705539cd34178e17c70413837ac2fd60a1b04f58376c160e0a470483828eca7996bcd8b9882f241da20cf0a9e6c202417c66dcd048283414f6516dcda3668300410120be30fa88234415a20a3738e687eb4fd6971cda03882e8c171961cd840482f8c13264071069683a1410da0c4904989b3328d9b72cd0fec8cb14488261750fe75cb36101244cd2038821b418921fd910235b33618023fbf05e48ef2c18420914a266c300417c6091305d187eb416da51b5059685d14db92083304c082bb43fb237e312209cc94167a0a98ada6c5f644da96b4d85e58985c4255734d85f1917d4889a0bef1d2b9e1d4148e0e4706a3837ac2fd60a1b05cd82aec2ef60e07057d85c1c19760a0736c6827d4e89a0993067a87f64989a0bbd1ff88300410120c630bb1820e4841a0c8904368aaaca11a7b28a626dd7d413c5744d85d187b8c177a5d0ca226d3e343dde3a5705238391c1bd617eb0bbd8381c15f6170736c687e7a9f1b578d2ec69d592af1b768d04028e95c148e0e4706f585fac2ef60e07057d85c1cdb1a081eaec6c32f4bbe96d8d860082f8cdd1a099320388370c1a5a4109270482b8c10fa0a8d060683834196a0e21048a5ba36174635633dfa5da36bbea0cbd1220821f4177a0a4707238351c1bd617eb050d85dec1c0e0afb0b838281ce81a0cf50fec9d0046d965c0d04fa97434861a08f6a846c2ca41b1a0b9504c095192be1b0de30464891ac17e63781135859c361bc608cb0bd5835ac2dd63bab04d18384c65120dd2a186c5efc8a1a0d3eae86c300417461fad04c682e343f420b94a286c2f8c13260bc304628ba841d5e0dd9136089054452208090757908341912086d15558219416520d8d058a82e542eaa0d210572896c2841b0809393a83122b81b080905f187c0c9019740d840482f8c3e060a9f043f833d43fb2480dbdfa8264caa124071069682b8c10da4e090546831243ffa0c0d07088d8aaf7eb0ba30fd682b8c16da51b505fa8b6cc131a0c7105ca577d63dc609e305d19d7d617c61fd93a008a4aa8beb0c01040487d4411a20ad105c482e0410823a5705238391c1bd617eb0bbd8381c15f61707051b93ad485ea4af58f718278c3f460ba32a8450bd6177a0cf5048a82e544b7d4cf5b47a85caae9eb09470fe382bb448821ee32ff88278ad1eb08731d4395522e1eb3767275a87e743f464474bfbac318cbeeb082305715bdd63fb22a8aa7bac30fca0ea17beabbac2024144e0b2706f58246c170e08db1eb85cdd614ce0bd906f483214df122698aebac20644f8a0858a6bac25a4b809757593f58206c3fd609fb04a38b06ab2eb0dbb34bac37ac3fb60b98b8bac37a4a26151759cc087f6ac2eb59250576505d648320e1304fe89f22dceb0d2f1a6982aec1d760deb0bf5827ac1ab60c5b3a04529d6a4ea1ff0b93ac7d14728d52758b798342c3e1667b50444571d610120da90fd483122e8eb0c011bf18ba04d3514475849e85e32f0eb68751b6589102d0eb202b1b6589c1c4dcd5075bfda82d9c162e5bb4bfdac202417c67bb50482834143e3e47b4b3dac2964f44947b584599eca2f76b6ab52ddad0c943ff242b11cef904c4e962081b04bd82a1c124e45b512d59ea543fb22a7ea2dac216c12b60deb048d8291c184e2a0ea8dac20242eb61f8729325fad613260e6d06e1838329d6b0aed0be18b8ac121966b58696839b46ae60b2505545aad615da0be3073e832dc1a9e0b1f0bff824743e3a17130731822cc3ff25a9504bf9ea54197e78e121589f8d4197a1fd9299a827ac17d64f3586f585fac10b61fdb05e383b1c17e208590f71829e414c553358600994d41bd6085b0fed82fc42fe208590bd08f602ca6b0d5b3a588206c12f60a87153f8256c12360c27209ac208c13c57e35840489a3cb2aa0b2d2daa9a3541bd60d1b06ad83b6c19f60ac706249e35417e20e5b050d828ec3fb2080106008f9141cda24150b8a836543f5e312105819bf5415ca49d50740830c465d16fd58baa91f541c5e57d5961099f5614327124a3eac200418020aab05598342c3e1645d5074087d042e826ec9063082aa414b20a190bc28a2c28bab0801064887c846fa27624a4eac200411ca0ae506728feec1d0208c3064890b54e6925ef1055583aac14ea0ab304d9830d41ad60aeb3b928b0aa85ab08c506e28ca2416d61f6b04d985ecc1116170b19e05e3561b620a6315165a35618020809042d82f1c17e217f1061887fd42e820ae30bd8826c414c60c4922b283b1ab6ab080904f582fac3fd60deb0bf58206c10b60bc7076385d6c17e217f1062487fd41b6222c4acaac2db4135a7e5504f589d2c1bd622ab13e55f956482a17150fec90384932a17553e2a837ac10b60a7b044382e1c17e22a7f11559e85416b57c55840087fc4101208c506ad83a1ce9620a6d040d85f24191238f3045485c6c3e0a0b910fd782f8462420b03044495654124a328906b582dac156609b305f982aac19961783043a91614146a0e81066082322ab2b08012f78916141d021f41064285c42932b080106008239415ca0e81069085d04186217f105068216c1bea0deb06035ea56125a7214ad4ac2c34d8ca085b062d8296c1cb6095b06f585fac10360a1b048d8356c1bb60b070fbd8241c3f0e0a3b06139bc54f2ca1fff065f984548aa16f15860082024197a1ee304f18318ce22a1fd917808216418b2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe991925904c410361f87381296cb4aa3a7e83053083984e3060abd13a4838ac12560d2b0b9582acc13660bb3043982aac1c16088b0f7582c2c2ed61fb3194488a441c6e1fd722be8395ae307452506269ccf44b6209aebf41c200419da6c03229283134e67a0b3f2e5e9aef4984a24152ade826bc1606560339a4971b415560eab06d582acc136617b30ff9822ac3e96082b0f9587e2c10464c031220821f4148e0d4706f58286c2ef60e0705e38281c15c60df505119b40c8ea20a1d0baa830f415ca24fab681c200410121efd067285d54112a0e810fa098ab4122a090d06068bc1c12620c2d0624822d458c21f051ab95580e118a0ced0519838cc65126aa506b582dac156609b305558332ccd5a54b0b601c32f498070823200e8278aa80708010ff88231411c20ce104809d594137a0abd13a4824ac13660e0b04458399cec4a0b030b8c87e146a717bfdafc495522b7fb5b2d067b5aff63fe20de30602828141c0a0d670bab82c3c2dde0d1f068487f8cf1620def337e9c7f412aa0e5522925c7f6103e537d073b88a443f662ca7043998df42e560c4d26be59bf6103e1775040094df41cee551d0bf792184c6fa0c4d0b8a99944197a0abd13a490df41c56092b059585cac156609b30bd9821cc1496098b06e587eac1d961fb305aa87bd415ca0e81065882234154609b9070c82cbaa6fb0b713f9e58df6b65a0c1ea1bec23143ef20a6f220e904d29afb274922925d5f610120c8911df946d28afb080104628378c16061f8304fe829641c2624190522836b43e420dd30f9185c62acfb0a03061e8210c666208aaad3ed04f4191d6a7d8731904f294fb6b4d05265c9f610e2242d04388a3e284fb1fd1059685fc442b60a0ca63ec200419da0ce50572828744f860e8105018eaaa90fb080906248356c16b60deb0bf58216c3f360d713b445def61c0e090706f585fac1ab60c5b30b25aef63ee6261722d65cef61c0e09070683837ac2fd6081b051385f1c82124070aadec37cc854a087304758ca22b37b0ba314df87b8c47760b06a8dec20043fe24cf50b7885cc411622edea75ec2f8c189a0a5f042f8a6fca57a08ed060682e1c1b863488a95ec2f8c1a5a0b2d2bba8264ab97b0e2b069582acc17660aab0bb58ca24e69178bdb5e682222b17b0d6b0bb582acc17660aab069589d2494497f3d8fa6941d2be7b084d339e831342f7e6b3d073f59cf69eea1ef6a39ec313410fe0d7f359eceefcb85a4d3cb99ec2134ea7a0c4d061b838dcb65a3bbf269ec206ce049753db996830daaa7b0c0104048e62cf0ea17f105f88e58c1992358aa89ec7f047e95613dae16826ba827b0801067687ffc1ad20b690bb487da4174e1fa705cb87e5c1a1e1f0f04278293c129e0d4f0fa78233c1c020b0104f685fb411667b9d065e85fe4793208c51064825a42eea47dd2bee87edc3ef20a0f208e85fdaafbb09cd2a8e9f1728fbb080f046299374109a09cd04a687edc2f1e4cdd3cee8283c3f0a0ab104dc8362c17660c8b14585e7763fe2080905f193fa41036175b056d8249ca9ba0b2505a28351413260c4906c982924115a2799130c8222415661f310fb982bc41da20bc9070885fda99bb08c504e2899c2a9bb679d0bfb59376aa3a0b033e2e87edcdaba0a0f267c9f07465f6324b040d8249ca6ba735d0bd187b8c178e082706f58286c148e0a3b39925cd7648b217f6a9aec2024168a0d4506248d31c98996d5d846287e14565228b1133882acc11160c8b0bc582aac13660bb305b58362c65120db90fc18349414460afd0f8287b8c2fee0bc70be3837ac2fd60de9071d85cecb6997c5d860082f8c6496081b1a278cbec58963d4b063d82a1c3f0e17f105f88b00c9f3a17411109826c41226420ca7cec300452f617b1128c59e76190a33e138ba5ee76118a3c992ece8371465120b6b04d98222c5162080eaecec25a41d3217f93de487fc4118a0de33c8e87f64aa3a0e8f2c4e9db24101e3bd1122882c0c5bb20eab1e2882acc136616f30f858b5ec17560aeb066c8236413fa1f11054883314ee4a287f044485e4c1d860be106e8891aab13b0c010462831341b1e178f20988eefc73be662d328e8206c13b60927040789144160617f7055582acc3e160cd9046c87c442f0a1f852fbc8841c8b4a0a0eaa8ec33d4594d651d853d9e8b412f5791daa9c87edab23b0a270593837ac1236085b046d98592823b7c1d0642837a410ca0d4504048316477321fdb041d831241bd617eb0708838ec2e760e5939945f07614f6097b06f58206c13d60a47061d9cc92883b0aed05e38209c1bd60a1b0523828ecbaea0c58a00ec2f1c104e0deb050d8291cf85977ed846682efaafdb0c01040487ffcc4b2084d1dc58cbec73163d4b062485fc417e209b11ec082efa9bdb175b04bd8249cb8ea5898a2f6c7ffc93f2084d3a7687cfc2ff26eed05d29a2641ab650ed0bad5bbb6b1da1fd90fff82ebc62560d11197d832141012287f3d9487c443e520c4912288292415560ab3253a5d3b63faa1f75215285fe4deda58ed8bd292824144e09272876c37ac10361fdb04a387ffca3b16f6d8fff9b5b4a8da0a7f062682efc2dee0c01040487f6473163d4b197d8ee2c17e2321b0bf85b5b6161a456d24369a2644f7e175aa2b6c7f64e6925ef1055583aac156609b3068587c2c18560d6b0fa587ffc3e060bbf1ddf8206c133608070b7a8294418a20baf05f087c44160679a4ae36c33b41bc60bcb3dc485f2aa8db1fff041f829fc14d249f9062685bda90db1fff04b482efaa0db0aed23a28375413aa085905f299d129f5b706505f85deb6195a1752abd6c3a3414c567adb5d6822cc12d21fd926d65aeb6e75a0ba521c45ceb6c75a548930c458eb62f4a4388a1d6dffc43dc57dad86b687e9412d96dadacd6986229b5b09f93a008dd848d6165ad84cd8d8228b5b1f731e92823cab35b0ba524c45a6b64d32474511355c6b618e21740a8d6c2314188a2f46a0d6c21b414e256acaf56c202418926ec904368acc2ad5b66b505b659ab63e2a) (ReplayFast.packedGroup 6 0x71f331f9de9cc3ef20aab0755836ac156609b30bd98342c3e160d6b0fa587e2c65127ca4b8f9c7fc4101208c504b78318c89e6081b0bad8276c3f0e092720d683124ac0651b5052482cb46632245104d6822244fc60aab062282a441b260ab33386513ce3f8e5f74bc79dc09410360d070f8393af2e1e733c711a3543ce16ee5f7306cf8cf1c83895f73b6599eacc3faa55bd1347822bcb97a0b0325b98a8b410bd4b73851185d8cece6727d0bd18297c10be427d18809a5cc65120d6b055982aacafaa0bceb4b9c2f8cdce630ab06c98264c6ae20bcf064292a62dce708c505228b7eaece7096f353982e8cb4e6085ebd39dad1419d95a73b36982f8ad4e71ff105f18297c2e2a085f213e921f42f92346b044497accb3661f5304898baac1012171b04cd937b4c0121f0506168d6ac1bd60ddb054c92ecc17220d2905f88316c2fd60907307052ece118a0be10b88825641b32083b0bf58241c121a0ed13ac98249448a237ab1855566ce17c60a63056383b1c1bd617eb07038389c7e0d5eb38400833b419ca0ae5050e83a0416325a32bd59c20242f3e0cf5367c9352410363d11052d82fc4c7120c50b659c2f8cd46655332cde9c9f49c661ee304f192ccc153208590fed830ec14760deb040d8286c158e0a270fc38396c13260bf1052995eb416d94b3386ed82f6c2fb60deb040d8286c10b60dc705f895eb4a659553385f18217c84fa61d30489978cc3dc61fc727198206c5e5a0e6d3004578ce2f4641352719c2f1c104e0deb050d8376c14763c2aad19c280cb7456a33b8128b0a4974a31a5040d821643dc60bdb053c8f0aa98670cbd2c199c09410361fc712448278ab0670cf519e385e7c157a27490715824ac1a560b2b0b9582acc13660bb30bd9821cc3ee60a4b05558332c1b961fab04f985dac1d961fb319448217c1bc67ad305bb9db4cc3a61f530709827f43f060b0304575874e17c673bd17838264c144e4f3507135db4e17c659bd3369d6474ef7a3f06bd69c2f8c45224cd3052f966f4e77a2f0704c98289c1bd60bc7209a5334e2e2a0c4d1edc82d5412060dad12fa87e0ad1a70c0105769638c11d20ce9057485e9c2f2e0b4f0bc0831042e3a0c9d18b0835d4f3261f8f05c79b54c197a0b99051d8286c104e4134b6a9d149419ea0af504c782a3cb97a55bd134785c54189a08770ff882024118a0be334c98f5243fb6083b061d828ec1bd617eb040d8286c1ab60c07051387dec120e099b072d837d4122a17f1213e8bc1c1da20c4930048c404132617c906948d5cc185a0e0f0fa98222417221f05060782f84eb2609252c5e9cd2461560aab0755827f4156609b3045587d2c98fa08b4bac9c2314be1a246b071992892f3270b0d24c982e3ad3274da506cc5264e17c66893043b92a4c197a669320f18278c1b86099334ba8289acd270be3048987eb4174652930f7152a4e3ffe4a7d229254a4e178e1fc70613837ac1036091b0583946d46c16095b05d882e342fea7968b449c2dc415ea0be3054798c4c12261fad05d19ac4c3e0644e305a285eec10360cc705538a422d6273f130bcd833ec160e7ce2b189c2f8cc3c60e0f29f199f8c1446209304c98364c1a5a0dc304f1832f419ea098f2e5e89a3c482a229123098356c1bd6177b070382454d0254613840082314181e1f8505819004cd02608e5048a85d5411f61f152c568225410361efd0740901c4895a6324b409c3034151a4071040d826ec5971401384838341c2fd6081b0bc3901c4ac066324b3f1c2f8c15c60dc304c98289c1bd61fdb06cc54f8e17c60bc70be387f1c1bd617eb040d8356c3f760a270f93825ec80e209932704821b41aa632dab0f1c318cbdc541e384138b81c17315ee3867a8208c6bf60ae305e385f1c3f8e0deb0bf58206c144e0cdb0fbd8241c3e4e61ccbe71c231c10121f0305ca87e3412e20b2915795138e2f460b4504bc5638eaf4670e306ba9ed22e1c778b10f7382f5c187e57dd0bbb954741bbe4fa32e5e90b24a40a268f2ade82f7c8262324b16258206c198e092705539630ce2c6328906b582acc15560caf05818b084cfaa17ceb8b1d1814e6920aab0755836ac156609b30bd98342c3e160d6b0fa582bac3f160caf046282bb41bc60be30f819f2941ade0d45043287c141a4a0a4507098364c13fa09933b9285e8c18da08c30571820cc4d420e1d0b8153e8e197a4c0305ef55e8e2f2a17752b5185f9ce7455ba3861e959f4b7920caab9d1db68c8a4a55392ed196cb4594d5da39364823dadb470cbd2a8e82f8c64962c4b040d82a1c3f0e0927200e87b8c13c60bc304c985f4c17a6086505b682a14715556a3a9be92a8c1a2e08b7360197cf48a494aa3aa019a10c132e61c3040087fc4118a0e9919258b12c10360d870fc38249ce04a5bfd2d969cf0c8a4a0a55062a954743eee55bd2e5e829dc16064e230719837143f8a0925194491fc41ad60b6b0fb582acc136617b305558222c1996170b0bc18296418ee2ef1056c9e6c4fc020a91051a838d419825f0d04445388e10020ced06f1962f4e6920aab075582acc13661f0b0fa587cac8baa7e0105609808c143a702307098364c13fa6a05063b830b4eafa6008b811c2314148a217ab011c378c17c61efd072e9a8142f260c2d070982db43ea609930536831dc1b0a2b72b9e1c2af44e920e2b0495834acaa3a0ab304d982ecc3eee0aab07058222c3dd60b0b0bb58ca248afa0a76b0e1c378c6496081b04939c094b7fa40c3065e89d241c56092b069595474156609b305d987ddc1556088b058585dac651258c3042c8286414b24175053b5630e3fb60a3b06f58286c148e082715075030e10020ced229293094aa3a1f77120a85c54ab7a5cbd0baa8339415ca0a1d07408280cc286328906b582dac156609b305558332c195666ad0bc185c34186a0c3d0550829d2c28708010ff88378cbde258bd39a49aab415560eab044482acc13660a490565822ac17560aeb0f7a9510c1c26217b364c83a844ef5544386c9827f4145a6009073699a82d087)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f1b2f8d9f6aa97b71fff3bf69c26aa7b71fff041f996e445220c4d30955b76e3fb2398b16259992cbbb257ed04325e76e1b9a791aacedda92c3ffe77ed3e4d5c76e2e9a0bdea8edc2bb417c67c9b392d82a7415260e93048e87c74b5b60a3f045992caab5b7179522a8822ccbeb64a5b0462831343ef21fbf04bf823bc8936082306319c56c2f8e0b2d049882a142fd60cdb0fbd8241c529238caafadd296c53220c4d0fdf825fce6925cbd055583aac1b560ab304d985ecc1a161f0b0fa587e2c3f5e1ff105819f29411de51ad0631822241492082338adc300410126265057183124178e0a710436837ac1db60cfb058397ab43f1a098105ca5296ed65609f6b92dd896ca4b708b33c005896e15da0be3344d85e541cc64551254d822ccd1a60d4305a187d0c604a6e7505e38209c17ee0deb050d8a644189a09eb06ad836ec14760b7f39a4972f415560eab06d582acc136617b3068587c2c3e961f8b2f4d831bc3fe2080905819f29419de51ad04448292418920d450538835e2bd370c01046282b143ef20cef063782c0ce44a0d9932d282de29537080905f194a6e120a0d05074f91ed2f9371fff0f7f837fc123e177f352585e54e135449b846287de4feea08eeb44dd7dacf236093eb84dc7ffc3dfe0dff0bbf9786c107d5f1b847f82bfcbed54f1b8fff8247c3e3e0e9f2fb551c6e1802080904cd85d6c5ef14b1b84fb87f641c5e4fad042d8296c1bd6081b04cd8294418a22c6907089bb22f2370be30fff9786c19260e970bdb837fc15ea09692e325786ec3d6761ab70dc5fe490354e1bbaba830daec371fd92d0d5586e17c61f8704939ed1456c15a1b860082024e03616e10f708360413f2741b2bf58206c13361f90ba0dc7e441536099b06f58206c148e75eb2df55206e1cc6766ab80dc7ffcffd61f37048f98baaffd70c01040497dac10820e893df555fae187609fb04a3941b2f7d709693ef556fae8e8a0aed047d827ec4d320dd5076e83452fbd70a3704fc9d7ac103651eabaf5c2bb4187609fb04a391d1413aa0dd5042c87f94ce8951eb864d996b2c3d71fff3b7582bd43e6d5eeb840d8286c128e69acbb75c300410126aeb0b70827842ff27374b575c7ffca5d60af5048f54bae15ea62eb8bfc9d3aa85d71feb05ed830ec128e7474a675d54f4189174eb853e87f64cc96689938d59282417c663d93ea49007413c61ee305e1888aabed74f6b2b3587f7a9ed7676b2b3582fbaaed709693d9459daeacd6476b84b4955ac1b4a17a514008289c124e0d2706f58206c14361fdb059d8251c8ad5556b84fc8fd24e495456b869d83964870217ceb4b5c300415da1fff06b282d9413de095f05af825a4e3894e6b84599af2aecd708b32165559aeaf566a6b057a9b6ac3faa4a6ab535d4eac94d709f926ba8202417c60905058285c14151209890589825a415ea1fd923588206c2e360c9b04cd87cec3e8e0c510528830041b2209813c8085c42af57080905f182f342f9a0969057a936acc7560d6ca9d5c23d4db5963ab85c3892748e897dab8462824ccf5556dabb3d687fba9b570af50fec9f6b4170e1f8706f58206c13d666aaa4d5c2b34cd4971ab84938349c10360a1b04a3889ac4d316eab94c888a44ed5708c50fbc946f2cd570c012c5582bb2f55708c50619828cc1c66328906b582dac2ed60ab304d982ecc14960aab0665828ac1b660d2b3855562ae187609fb04a391312e1570aed2b1582a741d3a17f904b487f6496560a3f13a4934ac13ee3e4506ba9acaea6fa1fbea595c300414fa0af517808206c3fd60c3b04fd991929a5717951148982643f7e0c4d3f159c4ac197e1f7530955c4ae125a75290476584ae1002674b06765f8ae10020ced06ba833d4ce960cbeab15c200419da0aed05f19af2c1b3a0d430fa1825a48f960bf70bfc87f64604a6b4905e387f1c127e0deb040d89d2445220d5b0fc3927e418fe0c4d2e3290594d54a0d75075f98d2ccd5a7b4aa3e5c7fe4dce97bcb84b48bb24ef156bcb8bfc97b2a97970c01057687ffc11d20ce904338215c2e1e0c4f072785d3c159e6ecb065e8398c116617f93f6594c241732517520a55fb2e2e9a0b8eaf65c25a4ae956ecba56599b2a9d9709690731822ccd59566cb8731822cc2ff209693565c7f64e3154acb842682b34c1320a8eb165cfb2456c142cb84b487f64d9d2778ab665c300410121f5104688cefc1b2d44cbb4f485f1c97d217eb075d9bd22e1970c0104049452c3fb21f5104688f13ade970b9f0bfc99fc2ee970969350a55d2e3fb2778ab3a5d8d2c14067b4b84418287419ca1755044a912b41d01634b8ff8833b43ffe17830f7e828743e2a66ad0baa85eb4186a7570aca5c3944134e0bd704b49452e2ff21fd92bd15052e6c82778abf25c216c14b60deb040d8289c12f65898b325c236c65f6091b059392822d4971fff22f6820fae4970ced07319de2c3fda081d044b826dc989778b1071f9412c157e0cf5367c8abac1036484b861d87f1cdee9504b8fba95f741bee473d2292832f49806087ebbc5c2004118a0ced3cc59c62c18ca0a6507328259411ce0ad7044782bbc2ebe39ab3c5895474133e0b9f0fba99fc2f3170d69048787c3cf1625a7cb8c5c2314c6160dd9051282094115e0b2f2745d9a2c181e551d055759a2ed5165445054782bd4da916a8b8bca87dd42f5e0e6706078395cf116648b229283134a616486107575922e594e670b34455e22e181e57dd053b5a22e4e920e2b069585cac15660bb3043987dcc13e61fb3298595c2e189a7bfcb385c8a443f6608730b9589d248a4a0c4d2985c303cc279630b860082bb4d7fa68d306b282d943eca179d067383b5c11be1f810520822749c160d7538128206c13f6177539848367a9c174c332292943cca416179f067a9c094f1e6081b25848367aa41708c52ade89a3c532270f3062688a4414be085f120a972f4f1e608af058192fccc01663f304b75802e10121f030631913cc10360c9b066382a9c1b22170306a2822a410664070a5f9c23141606) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27490715834ac2e5617f9045982acc176608730fb9827cc3f6629911148825a48f6a1fd9042682194ed567c1d07375fb9ec8760beeaf73c25dc1cd208b323945db9ec6ce4b6735738398c11662bf935e55ab9ee4ce4ae7a1338398c197a27490715834ac2e560ab305d9821cc3ee609f30fd98a644452250e704598f824d79550e7845997d9cae162adf35e557d9e118a17790fbc95d9aeecf696705f155d9e17c6096935e587f642e9a6d6705b752d9e1cc608b31e669af2ac6cf7d6732dd8367afacf457b38ed93daadacf7c1d27f48206c2eb60cc7049382a9cd4ce696785a28264c17860aed200e8338c10f208630fdc831e410b21fdb06f5836ec148e2df134745a99e10ca0a853b9d5c99e1cc608b33d389af2a84cf5c670fd3906eab8cf0c010404823143ffe5cc70619828cc1c66093306128249465120d6b05b585dac11d60ab304d982ecc10e61f73052582aac19960a2b06d9834ac1be67aa705a082e242f121f970f9b83adc2f6e096934d382134159a49f93cdd5a69ee34e5e1b0beb5c69e2f2a49f90fec85fe4d9960c4d049b828dc777e081b2b0d835d4b6597aa7a1e385e54827a49f9042694c9c12d254a73e53c2f8c15260e93058b832dcf55554a7a25390f24eac944a785f19429cfe4e08930649836dcf55550a7876b827bc12be70aabf93d3c9c3eae0d372ca553c9e10120be32d939c2ac179a17cd36c356c9e10120be30482834148f6953278fff87bfc1bfe0e170b9b8247c16be177f331385c94194a09a505d29a26414d24a9906ad85d6c2dee0deb040d83134178e09471d2b829facc4f1fff351385bdc3ff26ddab513c7ffc189a2291053f82efc2ff21ff1040482f8c3ffe1fd90bba8eefca7b6081b05d787cfc2eb60adb04938229c16061783057e98f1c164a53c704c98d5cc168a0c490fb78292412220aad3c5e54f1e1b8677acb1e3d8f64f65143c78fff9371c16be4bdb041f5371e12d259c70f878213c1a9e79c7b1bd8323ab38f7ec705b38339c182e0b17064b926ac3dcd7ec7857695b1c1d3a0cb73bed828faad8f6ac73d6382b34f3757ac7aded8277c8b756ac78fab83b5c1a6e0db705eb82b3415ea4e1aae63c20043ffe5f470640839443eae0ed7069b85cdc196e0db730639111c17ad60c78bca8398cd9f649f8afa3c300410121fff232382d043ea208d1056882e242f121f970f9b83adc2f6e096937ed85e541cc660990426822ccb28e0d970ffc9c32ab28f0c4d049b828dc828e0d750bfc96cb2828f0aed2b0d8206c1a0e1f0704a387f1c2ff270f4a323c2bb417c61fff37c382a741d3a0a93074982c5c1a9e091d0f8e87bfc12d27847051f9111e15ea5186bc23c5e54c132084d0bfc9461c1aea0cf5065f956f44d1e5adab7c3c202417c61fff38c382f342f9a084f04af85dfc15fe096924c385e54c132084d04599b61e16da0b870fc3837ac10360a47061d87f1c2ff26f74a4c3d8eec3fbd7187873197c1aa30f6e87334382e5c1a1e0d4f35435ba1e1002170105b382c5cd50d6687a54383b5c13de0cdf3543c398c9a0d4a87a90390a1c196e0e63310350a1e17c61fff073197c1c1d261eff04b4822ccfe0e1fd90bfc87efce2560cbf0fba956f44d1e51dabf83ddeec147d5f07bc039881c9ff6080905f187ffc9a0e090506828343c3dde09ef048f83a7c92f60969045982134f6514d078fff9141c1bfe0e172efd5141e12d27107063287c3c13be5406b883d781c119e16df24bd82134b8c95e0786769a81c183a08b335e582134139a0acd35e4835dad40f637b2d3e912ec9cd552078426925eac40f08010fff8320415021f570b9b836dca80f497b045982134d7957807840087ffc1aea756537fd832042f2e1f570b9b82bd4a5f56ffbbbfd93fee1ad2437abbfdc7ffca7f60d0f0f77827bc123e0e9f24bd82134947553fba1fd825a4ebf543fb8fff837fcbbf70a4f06af82d7cb3b575fb8400833b415ea0cf52d3e97bec92f60c6505328399412ca16df04599bd2abdf7084d3b7d85b7c9cd576fb8459970ece5f60ebf2612956f43fb217f9312d5cbeea296476aa97dc200415020ed706db982ecd9f708b304269652ae9f70be30fff923ec17c61fff0f899fdec1bfd48fba07d82a4c3dfe0ecd2c1d503ee9af679dabfbdd5dec1d9a6b7b3dbd94decf235577b857b82ddc6672791abdbdc20241092403ab5bdc5b9c1bae09df3ebd54dee15fe4d7ab1bdc5e549fb5437b844792f2afaf7696b076682ddadaf717a53d5d535ee3ffe0b37221d85dfacaf71795353e515ee15da0acd32dd83674f235497b8fff989ec2f2a727b2f3d982643e6d5e7b8fff9d9ecc1321736bb3dc7ffc979660990f7f837fc123e0b5f0bbf9a92ae4f71fff304c8385ac4f70aed05f187ffc979679bb3c3d836743e26089327ed837faf0f70c010fff9faec80f60b410f9b83adc9fb5407b8fff93eec16be0cdf29dd53eeefb7677bb85f187ffc1d261eff045982b342ff209690fec92caaa7770acd34b558eee3ffe643b0bbf5f6ee3ffe65bb05af85dfc177e08cd3c8d596ee159a45bbb4b597daaf3771fff041f8367c147e1fdf0beb824fcc97541bb8f8b964eafd771fff059b8257c2efe08ff057f972ec93f2643abd5dca004124e5eeb069352aee190a0de9134c8206c8e36336919d4572eec1320d9f051f87f7c151e64bba7b5912ee109a48bb068f982641bdd48bb84629fcec1bb240bab05dd27e417ad40bba4fc832bafe7749f9061f87b9cad922388bb9dc202415da0be30f81831241a8a086507428264c18da17a3041985c0c1c3a0a3d059e89a8419c60e39049c965d412f1593b8600820243ffe0e4104a085b843dc209170b8b82a5c1d2e6a3b04269e8ec2f2a6098bd1dc279c169a1fe6b51dc22ccee954a3b840482f8c9cd609050682822ccaed55c3b8b738375c13de095f04ef939aac8770acd2fb5510ee15ee0ecd2fb5560ee9e36791b04fb839a415ea09f9258d500ee1d2e0da707669786adfb717d727edc2b34f23577db840482b34b7b608490f8b9e46ab7b7) (ReplayFast.packedGroup 5 0x657785a792f2a8aef0c01040487ffcdb6e0d753d3b82d043ea208d1066883624171217890f9b82adc1d6e17b7346b5e9de3ffe73b7392b9f1dc2e2e52778b8f82ffce02e16febe3bc20243ffe4267065e9e1dc3f120917074b9b86af0ef1fff35db837fc123e0b5f2b2b89d2412aa0e2b069585cac15660bb3043987dcc13e61fb314c89355ad76f62970bba9715ae76f0aed05f183a7415261f170bba9fc1adb6f0aed05f187ffc9c6e0a9d074e839f415260e930f8b83adc3e3a1eff3e539099c197a77bb051f89d24157a0e2b0495834ac1656172b0559826cc176617b3043987dcc14960aab06658372c3f5609f3076587ecc4522613704b487f6419ea0cbf2669825fc10121fbf04118278c178e17c70fe38209c1bd617eb040d8286c13d61f1b045d83aec13360a3b042c924dc11de0c631f6c87c64e2b62e0905c8524de1d7208391a69838bac26f09690fec9300413c608230fdf538de15da0be30fff9c95cc5ae0d9d06a182d0c2e860c93074b85edc17fe0d1d06ff8c094f556426705e385f1c104e0cbd06f585fac143609eb06ad82c1c3ef60907051d8d904afae17953c8d55f5e18020809049f89d24157a0e2b0495834ac1656172b0559826cc176617b3043987f643ee60a4b05558332c1b961fab04f983b2c3f6642e920b28316445220ebf330a9334c16fe0c7f060682434165a0e6d051083124e35a0b8cb16bc300410121fff306b82d043ea208d106688362417121f37055b9a35e84ce0cbd386bd315ca1af791b0beb5835e3ffe66570b7f8245c123e0b5f2133832f4acae27490715834ac2e560ab305d9821cc3ee609f30fd98a64445224d578fff87f64fcae570b053f82efc95ea0bc70413837ac14360a47051d9f3a2fcaf08c50fff87de43ede401d2be25595e3ffe6c56b32bc30041012629704a085b843dc2774ab92bc7ffc142e0b370bbf82bfcc52d5c57a2bd824fad8af791b041f5315e2f2a0e63055e89d241c56092b069582cac2e5608b30bfc82acc13660bb30bd9821cc3ee60a4b05558332c1b961fab04f985dac1d961fb3194492a5c452229912b349965c1aea09690fec9465acb2f09690fec9465cb65a0cf5049b9334c106d5197846291a5c3ef20b57304b91ba41036097b04939132cc5954697ab85824dc146e52b12b0d52a5e1b2e0e6904e69c32ac52f080905f199c5c179a17cd04af822cc2ff23aff284b82e1c3f0e0deb040d8291c9095509784b482db2c12f0aed05c387e1c1bd6081b052387f1c875a5bc4b38bd6c5c3e1e657b3ce356c5e19da55170ff68225c136e0a9f0f6f822cc2ff209690fec9772498955517840087fc4d02e088104708338415c20b67068b8240484ce76170f7382b3415ea6e1abb0bc23141cc60abd13a4826f4125608b304d985fe41c16088b066597b2c129a0e67040b9e05c1d06353913e883362f02f0b030b8a829d2d02f40170b8f9c05e1cc608b325e49af2a802f080905f19db9c120a0d050fab87bbc13de4267065e97b9cfdce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b8f2dc7c223c199e6576a5c7c300410121fff20c782d041b120b8904eb87cdc176e17b72ffb8365c1cd250d7073185fe411664a9704ec9b32a831f1fff2b87827fc1bfe0917048f8357c16be5ff70b7b829a43ff21fd933259923c3e4a0aa53f25937b42fe20bf1040d898cc85d5648f86008202464963d4b1cc58206c2fe20bf104cd93e74ee1e0d2904d8944f450fd770fa67582022ae1f0c010404825a4fa1e09410b7087b841d2e1fd90bfc822cc50fd7d0f8fec9943c13de1edf04ef8398c9cd5650f84629a43cf21f16df1cd598a5ad21f080905f194a6c13f20aed05f19983c14860d430fa19b9d4c81e0bf6b307c2314c52e0dd905128209410de08b327455483e118a1fff0bb083a9c2f4e0e17058b9d03e192e2187314b5903e118a1fff2ffb82b9c13ae088f072f8357c3ebe16df1cd59a05abfef09f9046287ffccdee09d906ec90fdc10ce08570b878313c1c9e174f056793b2a87ef1faf0fff9d7dc2efe0969292d5d7de3ffe0baf04ab8259ca3ee09ef04ef8398c11665ecaa8fbc202417c60e63045995bdc120a0d05074f95daaadef0c6f3de559bde3ffe6577217b94bdc1cfa1717055b949daa5ef4267065e9f3da85ef08ff392b5f3de180208090fff943dc16821f510468833441b120b890f9b83adc2f6e70d6a87bc7ffcbeee1eff0459955dabeef0be30fff955dc2f4a08b30b99834cc1bfe0917048f82d7c13260a2704938349c1bd6081b050d87f6c128e7ce8aabbc398c8aed) (ReplayFast.packedGroup 3 0x8730fb9827cc3f6672cf05349a2642dee175b37558206c9fd21f6eb967c7ffc177e0be30fff833342dee6eab0fb793fa4f83a081b041190074124e4a0906719dd9c2f463918b067c2314f21e08c53a0782314ce9e0e9f270098a5ace9f08c504e69b53c2e9a534f05fb95204c52d534fa1a782ffce02d434f8462831fc43564ae6b6a7d553cc52e0acd049f5553e118a09d906ec832bc12d20af50637827e41d9e6d7b255d5053e3ffe1eff0ba687efadc9f0aed05f187ffca41e704f054e83a74133a0a93074987c5c1d6e1f5f0bff87bfcbfee09f707349913ce9f60a3eb227c5e542ff21fd91f22835d4fb026b2ab827c7ffcf71e0c4f072f85dfc19fe72572ffb8276415ee096905fc9496af71f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x522fb72782134b71e1fff2617963a4122d4c2f8fff990bcacd21f36b217c2314d05e08ff2ec09c95ad05f08c50fff97f3c16be0cdf04ef8a224c52d5fcf846287ffc829e7bcf0521827fcab726296bde7c7ffcc19e16ff06ff8385c123e0d5f0fff9b73cfb76083eb6e7c23143ffe17f90fec82ebc1bb24267065e89d241c560d2b0b9582acc1766) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8cf164c98a5aea5f1ff1046287ffcfc5e0e510b848269c2f2e1737065b836dc7d566296bf17c7ffca45e08050bb38235c143e0e1f058f8227c193e0e63045999f24d795) (ReplayFast.packedGroup 0 0x118a1fff3a97835a43f4e1f9704878293c1a9e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 84, 90, 113, 136, 145, 169, 174, 181, 193, 206, 249] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 174 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h79, h84, h90, h113, h136, h145, h169, h174, h181, h193, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b68 b72 b84 b87 b90 b96 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4a607fe81ff437f817fa014d879300ff41c9a064c1a4dc14983bfa024d0e26062681136084c0dfd002687e303e3781e306e340bfa19fc0b8d01c6c3b181b1a058d0cc604c6e09fc018d074681a306a360a8c1c8d00fe832301237c1118011a1f0d0786038686c360b0c1efd077e80c30743706860286864341218021b0f060706818343418141bc0418381a0c0d02060406800361ff40ff5037e86bf01fd70dfa05fa80fd43be81beb02fa0cfa827d403e83debf057e077a80bf40de835ea0af580bd073d419ea04f418f5c11e839fa00f50fba07ba833f607741b75027e82dd00dd7863f075d41aea08fc05750cbac12e802ea1e75073a033ae1a740a75013a871d031d604740875007e801d07ed7c1f680f6a1bb50fbe05da80ed60f7c1db506da816d01df70cda0dbe826d416f806fb00da0f5a83ad40d68356bc1568056a1cb5065a025a822d600b41f35079a81cd06cd7059a019a874d41a680a6b0c9a049a804d43c681c6bf818d068d4146a02340c350ebec0868106a00350fea07eae07d41bd505ea80f5077541bab02ea0cea827541af803abc3da81daa06d502be0cbe86b560ad402d50e6a833501357046a006a87d541ea80eab0daa01aa875541aa80aabe1954095500aa8795039540cab052a012a8715418a808ab8215001543f2a0f94079586e502e54072a1d940d95e0594097d00be866502654032b0f4a074a81a543528152b80a507254192a04941e7d8225002543e2a0f140715f86c502c54062a1d140d150c8ac1228022a1e15073e070ae06141a15050a8085070560c140415040a819f0005787f9069f41fca0a7c07e50df2c17c807ca1de506f202f2e19e409e50e728339009f61c7c18e504728039031f7c08f810fa007d0fde0fb281d961b640b6501b287590359702b20cb28259402c83ccb07320332869941f780f7bc377814ca02650e3206328119608640bbd0fd283e906e9701de05d2876f407483b4b06d202d2836f43348134bfc03483d4a0ea503520d5282a9602a41ca502528229002970f92079281c943648164a0325816f074941a4a05241925e092401250f12866f038940c4b0d120512870941378184b806f010943d7a08241fc583f101f14378a0bc403c5f06e202e28671413881d7a01c587b101af41d8a06c41ac5c1588058a1cc506620262c1188018a1abd055e015ef0fa20e5e832f409781e8a074586d102d14068a1d440d45c0a88328a094500a20f22c1c880c8a1a4505220122fc3888188a04450422002287e160f8407850dc282e1022f701c20ec2836140b08130b00c20f4283a140d08350bc1508050a1c850642024282216008400bd0f8283c101c170d82058280c143e783a0b0682079e814143208120be01041e05039e838101814340b0d9e059e828140678040b874f034f40a7a0c0404058201064f4127a013c1e3de00041ff907fc81fe06fe417f3071e01fc818f43bf01bf3817e068f4147a023c19f9827e007e43df20ef81c3dfc0df035f20af9017c0e7c833e60c3c04f9021e863e020f7001e047c803e43ef01ef2077986de07f741fba0b780379e1d780d7902bc865e025e402f30f3c033c829e438f018f3811e021e400f21fb80fb981ee01f7437720bb803b9f0edc06dc816e43370137201b983ae06ae415721bdc02b9c17b8397203dd065c025cc117001721ddd0f9c079cf039c0d9c82ce41bb8067205dd874e034e433ba05381939c1270027209dd00ee0f6ec0c7034720a3903ec0decfc1db80dba1add05ec056e80b761cdc0cdd026e8237003770fae07ae81d7436b816bb01ae076c81b6415b005b3c39b019b204d90eae046c803660d5c055d0fac83d60657704ae00ae879740eb01cbb0cac032e8697412b002b3e1e580e59032c86960296438b3052e062c8116410b000b387e603e640f32025c1d998366071740b3219980999e01981e99074c81a606a6415330e4c064c83174093008bb8226002643e320f18071986c602c6406321d180d19ff028c0c8c8217402300c320219801707e7438320f9c0c19c0f3808320819000c0ff486e7607e81be905f480fa077a7837a017a433d20b9c09e900f4c07383dd21d9d07740374e1ae80ae90174873a036760ce804e90c74823a01677c3338133a00e90fb407b481da61b680b6901b4875a035a702b40cb4825a4033802d30f340734819a434d004d3c08d03d3a0e9d034e043486a761fa80fa9054e80a701ea70dd405d480ea43b501b5302d40cd4826a40350393bf064e024e822743d501d52009d81aa06aa4155202a81ca9c3e38195204a90454078ec0e3801520f2903940d94f05940194874a41a50363a0b1d814a064a4125201281e29c1c50063a0a290e8e0214c00501a3a051d0c8e048ef81f206f24023a1e1c0e1d05e4c0c3807921dc906e402e4e19c809c900e4868707b2606c80a1d0d64808700b27873203324099208c800c90e0ec1838169203490ea406a4e05481949020e8252005261e480e490324820706927f05240124831240890003a004987e207fb41fda07ec0f89c37d80f121b8905f601f6877b60dec0b8901c48762036278662026240bda19ec0e890344c3510151202890e440644e09ec01ed0244822207bb60eec06ed004487c203c27c0e1016121aed0c840484804260aec1e09070480bb018270e760676813b431d838130604020482024001011dbc3fe001da0ff10df805f880fc61df00df102f8867c07db707b604f8807c43de01de303780d7882bc405e039e3f03b60678813c431e011e200f187dc03dc40ee21b700b71c06e03ae205710cb80db6c02e03ce20e7103380d38f053805b6809c418e008e20871801c03ec40f621bb00bb1c07603b620db102d80cd8c136003621eb101b60758f81ac06ac405621cb00cb10258c3ad811620d6d02b60058e1f300f31039886cc00cc61d30196d0698824c004c7878c025b402da1e6c0e310318c34601cda0a3101180e18e066c0c310d36810c020c600301fd10536809b00f47f871b031b43ba20dd005d10236c10d833a209d100e80f68e0ed006d1003687eb03eb40f5b0dd605d68334407583b5bc1b580b5a19ad02680468826b601ac00d10fa883d401d470da805a880d443aa01aa30f5607568154432a012a3e015006ad0f2883940194434a3052801288714418a008a386ab02ab4055a0850005187e403e440f221b901cade0b900cad01c88764036440b2302560456802b43e581e5b866401cb4365a0b2c0991806407a441d2206901a91f82a400a44065a1d2c1c910648c0920112200910f880788e0d2c07110d8882c400c461d100d1102888644024478044014b43c220e10192d0308c3420142202110e080608e04100811000887f8024b60fe007e10096878b06f87c17c007c21de106f007168178619e009e100f087b803b8703700d70818b415c0345b017005168738419c0045bc09c011c200e107b003b086d860b6003610eb08358015870cb000b0870b418583cc3073003308698414c004c3f810b03184105a046008610016c00c03f9a1fa107e603e6e1bcc0ba101d082f300f343b9b06d002d0866841b981343c03403d420ea103500d5082a8605cc19cd0150872803287025004508273401403e4300e6079086c8416400643e1d200d21029087b303b340d9b0c900490804841c400c43868807084184204200821800807f041f8207c01bc1e1acc0acd05e080f0077041b8302e00ce08270403803d8380b303b040d821ac00ac180b007304399a0cc004c1f8230003043e820f4007410da0c168006821d4106a002a0e19400941066680500133608cc1e4100668390019078690029043e9a02401c4107a6c18800882084100200fc0e0f8007810dc082e001d3603801d8106c0816006607c1300369a0b4d00c00f4083a0606801a81054080a007207064002408220401003e030780038086c0416000603c3a000a021901048001a6804061e000e01030086800753705000100870041a981803020002a68653410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176b0ba18340c16ce171104a882714103222610fad4aaa614261eb305d9826cc2f661eeb1a948206c501128a9858e8284c3d860ab7060989bc43dd609b30f594aca64a1209f09994c224c15460a329e94cb624135d2d298f14859926a530b1d06b587bac2e86312984de8204a425308930f758b8a6136617ea9b14c284c1ad6176b04d985ecc2fd615eb044982a8c102524298b1482ce270531d810f988c0a62da216889014c284c3d660bb304d985ecc1ad61eeb040d85d0c7b93081305e98224a6b930a131a64826cc17e617eb1e048224c2be209f30ef985ecc18e6176b05f585d0c17a608129a64c284c2de60d6b0f75857c42e8608131e0482f4c1816089306398286a66931db30fa587b127a93175b0fad85c6c11360bbb063d8f84262930ca50f1287e0c54912e49964087a8c3f312649858e8edc414252a49858e82ce41716178b04d9876cc1ad61eeb043585d0c40930c131fc4c777410b92f89858e8284c3bba08231ac48224a671317110bad825427b130b1106244b6265d120c129ac4c32943c4a1f830ba182ce443130d6b1f44c26cc17152e898af585ecc2ed63a8984218a422551316250b32831e416a61ec49644c2c7414260bf30ff98302c136617b30639835ac3dd60c6b050d8ddc25613162916304cc26100216d10ec0832543d4208349284cbfc4170631089484c783419853109850985bcc13e61df304d985ecc18e617eb0bb582fac70113c0985048329417521da90b444e0262e86280984098304c15463ff184a98224a5fe30b1d0b798b6c4163a1df31eb8831cc3bba0beb06094d7c614120ca5050982d242e9216650f128224c104630509378c20042cc20d610ec04cbc6163a0a130f5982ecc10e609b30bd9831cc1ad61eeb040d859ac6ee30c13042e8edc63bba082319b8c5d0c46e31f8304494f5c6163a0a130b79827cc3be609b30bd9831cc3f5617eb0bb582fac10ba1743060987e0c78e3082304494b1c62f660c6a9a38c58646761247184d985ecc3f5617eb0bb58b9827f63171d059e87cf42ba527b18f598760277630c83058c830e26763171d04ec879f411b12db1842e8d6c613661faa92d8c5d0c73632d510af54a6c61346085c98d8c26cc3dd521b18b098290c79c12eb1866d881443d36086d1558c331c1a3932b18600894c418da2b11068e82a6c3e8e0cc7064d85f6c11361e9b049d8336c2f920bd10ba0831442b4208089698c2a6c14760c489298c582478623621048e820242e8e0cc70b8d87a6c10760cdb0624888c63e520c509e18c30042c1233d10624820ec1876171b044d85d6c3bb60d5b0628820242b420b9099e8c58242d520ca906288202411b639d1854d85f6a53a31613058d8326c2e360a9b0ba38229c6e222b109568c5c7414fa0c7d05994f3462c26083b0f1d85c6c2b3616fb0ba382a9c13ca0d1d048e821b445213b51861a8ad462ed617b3041548d4610ba170305614b5462f66176a9aa8c9704189125518acf85c44159d29518f9f85c44145d21518b048584c147609fb04638229c56220c49048e87aa43dda09e51228c274c2ca53851868882c443d9d305185818234a40a316090b0985d6c19b6171b0f4d820ec2e4e0cc706248594c3dda091c92c8c26cc13160b8b16304c6461802171d040a828542b3e0c6d1d48c34746dc217749948c226c110d229186998594a792316090b0987bb43d52165304f285c9c2e3616fa9f88c2a6c13f52f11854d8231a6e23091d04368ec463dda16529588c231c114e23119400834727a230a9b05bd4b44615f2157b05bd85c6c15360bbb053d8f8463bb21fd89708c30042e3a16e906b38795c2c1e098f0b5c8c30411b22411854d826ea702316090b0987cb4175a1d77060b820dc2bde159f0f67827142d72081918608d7861536348092f0c210c12aa1f99049c4c786194a0825044282fe25dc30915043a4db8648c208869370c76cc2f1609389570c31ac2f66081a9170c5c6c2e8d3ce1856987a0a59c31e530b294d386163a0a130f598dd84534130e1858e8284c17e62ca11bb0c26cc3ffa08031fc04ad863c4a093899b0c329470420cc313d0826943fd60c1b0ed987ecc2f161d8b11e04b986704228609b30c2ec44cc31f2504d44e9862f660bb29530c56d4156932618aec8aa0244c316391e30c226c18f52c618aec82ce268c3089905ac4918611361f469c30c226c3af52861858e8284c4f4208031ad08b084112527a1865282c7414261f43066187ff45b4308b304494d686163a0a1304018d48253430ca5058e8284c3d660bb30439826cc2f660c7306b58206c2cd62b209650c3294163a0a1305f987fcc181609b30bd9831cc1ad60c6b050d8ac867042089304598b0841986352185c1821724a430a090fff8307c2d1131218eec828e2424316090634879a4189136218eed85f6c2e360a9b0b938231c78432801048e4b086194a08b3058182b0a70430ca50f9987e0c198520218404830243f6237c1861885d024f83080106aa829342e420c3491e0c576412713dc184a8831242eb625c18b8d820ea7383085d0ec08c7062cd60c7304394fb061802171d0b2c879f42e820a2104ec4cb062e061fb49160c27241a393cc18b8d82a6c163617db0ba087ec4101130c184538a00456813f4186008326c2fb617410bd882022568308db051d8231c7a8309510f2885824123a0d1d0b5487724189121418b048271410323481054d828ec2f760a7b04fd8229c3bb228011220c7f6413ca0d111820c2c94189120418b8d82c6a7f030d6b0fa14be06127a08d89bc0c3294158a1f050b324ae0618020c9b0bed82024181217b112c0c20c42e8139818b0485aec2b76171b0f4d820ec3fb60c490ed88202255030ca5045c878e245030ca50f128b2063f0617389a40c30042e3a0c9b04dd879ec16f609c7046c827643cfa09dd0b1e82be43ef208311680c56e46a030c590ba049406180216090b8e858643c3209dd0b638271c2b8e171b054d8566c2eb60a3b04cd8794448030c490ec885d0250031613055985acc2ca5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38e90b324d9d6194a0a1310da8c1d4154a0c79143a8b1d613660b8b0bf588dc4127128758ba587b1260eb0ca5050988ed411261e250fc18599412723e89056548ed614120ca50bf58286c13660c7305658302c502921b5850982d4c18462a150ee849ad610020a09058e8284c450a39350b408d2d62dc21ee1044b8342410ba250918a487eac18d61df104d985ecc3ee61eeb040d8304c11260c230ee84e4d610020a09065282c74142624d505f28779c121e0cef0f2f8257c56aa08351f82824342f961fcb0415830ac133e09b30ed985ecc3f660bf30fa5833ac3d9615f30ef5877c4182621d5154485a2243ab0a0906528284c3da20b490491859943c260953041287ebc2d723768926ac2004163a0a130ec087acc65e209b30ffe8200c1ad6174295aac200414120ca5058e8284c3ffe15e50bf28779c2bae0cef042f8297c3cbe095f0faf85a7c644a2fa50fe18cc54712a2f8504d98222c13160b8b0bf58224c3c4a1f83194a8599416920cc512ac877c42bb208130f79857cc12721ea30ed987ecc3f321f0b0f4587fa42eb132958b6587b2c3b6617b30675827cc4f09389585098254c3b3e1e2d1d8a82b44550a160d04cf4ec563be2397904f94cc5614120ca505098805416a60c23150a877443be216f304f9826cc2f660bf30f658a052542b0a09065287dcc11e609b30ed982fcc2d9628158b44858942cc9201585048284c73ca08930bf58286c13660c730b7987bac181615f116628204a73cb0ca50f1287e0c7aca25590ef88204c2de61ef304f9857cc3d4609b30ed985ecc3f66088b04c582e2c3e961ecb0f45859942bb209390fcc85d6410f21ec49eb2c329452ca09b30ba582b2c42892965850482fcc13160b8b0b4482824194a34650b3287b2c2f6609f31584857c268cb0a09063c85764167216290af88cd243de52fa585048329414260c130f75827ac2bd60beb12ac826cc3b6617b3063982b4419e60bf304c582e2c2fd608f30f0d87b2c3be615f1139285a242c4a16290b328bc94414b08930fc18b1825e4b0ca50562877424e4b0a0906528284c3c120b490ba48767c2cca1e2d0f1282094112609b10469821343e06099f054a82eb44471322585098f71418261eeb0af5826cc2f6617eb0bb582b0c70420d03044987c0c133e1d9f054a82da46bd13dc585048284c3f862b851f228e314136616f306b587bac2be2382104098224c14360c7306058b3162d1217310f988f2e2718b0a0906528284c17e617eb0b448224c2c4a382105b585dac3ed61db30bd987ecc3e9609f304e5877c4428b3e690b324f91614120ca505098be14136617eb0449878947042176b0fb585ecc3f6609f304e5877c41692166497c2c5bcc11d627858ef887b4412452b8585098354c12a61d9f0561878b416d6176b0ed985ecc125609f30fda877c4133e0ad11542c2a54175a3bd89142c7ffc141a3e051f828a214410a0a5e9442c200469c21d809042c7c342d3d3f05858e8284c146a22d90be5820ac18561ffd04d985ecc3f6617eb0bb5877ac70423ff106094f81669b236d89702c2c743e3a089d064e82a742d3a2e5917f88cbc42be21df1157c8200414120b010658822c442f20b4910fc8304c3dd609eb0af5826cc3b6617b30bf58786c3d9635f090fcc2c7410461ddd1eec8bc6479720812957cc200414121d810b7087b841a1231491bbc8288c5f121dd10bf5826cc3ee5377985098304c3dd615eb04d985ecc2fd6176b044982c0c62f139798bd985dac62f308430ba1485e610020b0105988ab626cf30b1b064d85c6c1536174704538f08278f30c1318a4884a268f32e290449491e614120ca5058e8a2e45c7208230fee8bfc46b923dd90ef88204c2da22ad90b12858a42e621f311e5c87e0c2e860d6b0bb5826cc2f66088b05c585a2c2eb22e489e5cc284c11261e630ff58e2e63b6616ea945cc3294163a1ddd05818304c13d615eb05f5876cc2f660c730fa587b2c3be61df10b68827443d8a21398b328589455b12e3984008304c63b20beb0ae0831cc59b12239941c8848456220a9b0b438561c4fb12839841d828ec2e360a9b0f4385a1c4fb3168d0ec64ef663f1a36990f438970442413dd98f75857ac136617b30bf585dac4c9131d98609830f413d61db30f354db663ffe17e70f8685c5a55b30a09164485a2245b30a3515a882b0a59b31df30ef84d3663c1a3a8915a8828d251b3163106244c36610860938906cc210c54913f599bac8a1a454913759850987e0c6b422ae104494cd6617161fab1ad082ce25ab30b2504d44d56613660d6a92acc7bac17d609b3063982fcc3be62c58972cc200414121e8105a885d4419121737055b8aca258b33c090ef84d166163a17dd05ee8a166182630599cd882b0a40b315cb064a4fe662c32092097ccc2eb43f9a279986008ac4415360c9b0ba08244412a2175b066d85c6c3d361727066388c427d331f1b174cc226c13b53699958887e3415361586954cc75e41a09329984588f26245331e6304094f26619621e62964cc26cc2de5349984e88248a49332411046d4e26610021dc105e0829e412453f198550824e25e330ca50f1287e0c2e860d6b0fb5826cc3f660bf304e58f0242cc9391985098262c3b1609b30fd9835ac18363370930cc284c16a60c130aec87bac1366098a960cc25442f921f5b044d824ea503309b3180cc262c2bb120198b5a82dd27fd31613041d878ec2e36159b0b5382a9c5002165304368574a6bd30ccf0ecf82ae42e220bad04a8833d45dd332910fad4dba614260bf30605826cc18e60d6b0f758286c2e860c131c74c7e0c16a608929874c78e413f21f989fb4c2a6c19352f699400827926ed30ad1050982e145ad21db30ff58d5a411252d6985b58ea226ad317f30f0d889a4199e1fc31d34485a6192a17d49f34c31e43d892e698eb98582c14220ac89d34c5c44138a08191688489a614120ca50b1282a942d12174904694a1a6163a0a1304098304c2f7a0aa3069c82e2c2f1609b30ed98d4a43fd63ff09ad4c57ac2f66) (ReplayFast.packedGroup 6 0x16530f4187bb43eea0d6d0f0e4df8e2c2617d10ae28bb8c12a2175b0fad8336c2e36089b0f4d85c9c127615fb14008dc8a5dc70d1105674db8e181239d118604eb8e3c3209dc9571c566c2b8d32e38600858241636083b0ba085844189138e38bbc823e43c3208a29071c58242e3a0c49041d830ec2e36089b0eed85aec3ef617f1046c87b643af2250118b1c29f41a0921638b8e879442eb608db0b8d82a6c3f36080704dd831843db2167d056a4918e180216090bad8236c2e360a9b058d820ec2fb617410b0887f04664523a384f285c942ca52da38600858242c2609510bad87d6c11b60cdb0b8d8226c15361e9b058d820ec2e4e093b0bed857ec2e822801041885fc43b620c490ae28dc8e13ca17c90b928ac8e14da16529991c5fc446471db106244f48e2b8a09e49691cd56415853523860085c7414860c9b0bed826ec16f617c70ba085864106209d919d8823642fe20bfd05028908e2c7a0cf89c11c58242c261f2d04568317c12de0a1d0bc28bc4457012bc38600858243ea208d10ff885ae44b8717db1ce1c2a6c11b6095098e1c2cb4125a09de9f61c31145c212ec38eed85c6c2ef526c39b1082022758728c304004ab0e10020b1d050982e2c3f56085d1ad08280c51873f19059c4c30e163a0a130ffe8200c2e85374386068583415693b438ef485d625687092b0ed5876b414e93d438bd985a2a5a8733b104ee4d50e100215f10ef88ca64488531438fd68312242873b5105614f90e13b233b11b21c77f413b926438f168565416692a438f4d8331a64870b250b38826a278870c6d17584b10e18b21e19046c4910e69321d809c21c30042e4e08a70b8d82a6c2eb60c9b04a8824442e812b83840082824194a0b1d05098fcf42b521ea505d4876a4797a30030b4085b843dc208970b0082c044a122703144187c743bba0b031e3c4a20e1426335904d987bac182609531fac49c0e163a240319ac826cc3ee6170b0545835ac3dd635290ba18204c1826085d1bac8308c10d61dd10ff4876cc13e21759064585e2c61d12403858e87c7441b128038afe8277260070b1d1e0482fcc2fe61ff304058302c13661db30bd987ecc18e616f3054585f2c1ad61eeb05798322c2f160c6b0ec58286c10260c130fe18d3f4113a26489a7ec20042c120b1d05098584c3ffe31790ffe8254c11261dd305518e0843d4616a3042e828343f5e179f0ef282f943bce15d706778217c14be095f0faf82204106a09b10b4f827c4145a0ad10aec8c3643f32160d0bac8267c2bd21d85135e8594c2e4e0aa70b8d8566c2af617470f1d82be42eca15c5175ec24742dda0c48935ec21b43b8a2abd95888f44415f122bd8b8d85c9a797b0801058e823a419d216671e048210c4dc217f29f9ec2004163a233d048087c042d3a159d155648cf6163a0a1319ae8cf74487a295d04018280c113a1e9d0ba1884741ad6176b04d985ecc13e615f10ef885b4451d9243d8400828242dc21ee1044b8580416022e05155682e0c4b62286899eec200414120ca5058e8284c3ffe1ffd14ae85b843dc217170b0082c045c0a2aad05c18a1a43dd615eb04d985ecc2fd633590bb58789419860893050687c0c16d216b91ad48205a66bb0801058e877941a020881054e826744d69295d8400894242be21df11dce85b445c0a211d05c18aaa43b0216a106508fe745f3a0a130f758304c12a62f849fcecd4a45f3b09b305c58c0641a713b9d865288a744b3a2d9d1a768c0625b3b26191c8c857624b3b0a13154e85d4c2bb2098b04d985d2c3dd61ec5063c8304a553b23b5140c8c272453b341d158e88ed4613a09b3147682c0c7c39309d86528284c15961eeb0b328304c3c4a3ff0958ec2c74142617531f0e826cc11d61eeb0609831e4623b1ddd0491484765cda24d49f0ec2824163a0a1305f985fac51da1689044987c742c5231489a0ec200414120b1d1b768dba42d120b310b1485cc43e6235891cf6826cc3d6628ed0ec087c743b8224789cf6c284c3dd6352904098304c16a63cb89b76c3294142623b5178c8224c56da082314768d3b613660acb1a94884e251db0a09065282fcc17161fab0b448d6842c4a242895b6c329418261eeb04f5857ac13661db30bd982fcc3c361ecb1134859925cdb0801058e8284c3e0208811dd687ff410060b130ba1835ac2ed609b30bd982bac13e615eb0af88ca6410253bad840082c7410ba25090fd5821ac2be209b30ed985a84196208b1065087bac2f1616eb114088a62555b0801058e8a5343bca272d126a823a419d20967060782e3c2f1e36f51afa8f4b24e5b0801050482c7414260a811a5a4f4b610020ca5058e8284c3ffe24d50474833a42cae1e8f0ac782e3c149e36f515fa87f143c4a08250bfb8d7345f9a0c1304a98224c5c522f8497e6c284c3dd609eb1de6c26cc3b6617eb0ee58224c3e060c949ae6cfb341586176b0bd9827cc2bd6258c9f66c284c619a25590ef88304c2de61ef304d9876cc2fd61dcb04498354c641a08949866c282415a217490ec28ed343f863c0c9da6c284c18261eeb04f5826cc3b6617eb0f0d8234c1125294d840082824194a0b1d0fff89ad411d20ce90b338259c2cae0c0f0f0787a3c2b1e0b8f0bc78293c6dea1e091afa8afd43f8a1e25041285fdc7d1a09b30b7987bac4b1b1df1060982b443f861f851e064fa3614120a13067985fac11262e0d0609827ac17d625590ed9831cc15a217490f0d877cc111e08d30af887c0c1362170f042682eb4721a3f050687834344219390d85068843469b20d0e9086c78b4152a22389706c284c3f8609530ec2888347629320d84868b9a2441b0ad11e06c57dc138a0cb9040c82be4501b157b0ebd85c6c1136083b0b9387bec42422f6895fac32942cca0acb04d982e2c61b135f585048329414260aa505a485b143be22c750b794dbd614120ca517ba8304c3dd60beb04d9831cc17e60b8b0ef985a242be216250b14878e25eeb0a0906528284c6cea1df10b79827cc136617b305f982e2c2fd61ecb0b44858941272))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x160910a882a6c193617db15c08daec189222bb15f54e1ee194a1f8315b04c1ee138a08191a404feee2e22095097ddc336c54860d1c93ddc2e2c13222a8095ddcea241a1d33bb86528210c19860d6b04d982e2c61b208250bfb885042bed3ebb8496820745fb536bb860082024181215b112c04caee3d523cba915dc27142bed3cbb8b048584c11521f2504048776c2fb6171b054d85c9c118e273b8b2985eb42c392b3b840c827146bc22a9a9e9dc26f410b92d3b9570821726a7717e90f3c494ee163a1eb30439826cc18e617cb06b5859ac2faa0ac305ee821726477089316108ceaa78770c010b8e8326c137609c70ba0827643db216591d714bf6e2d660d650bb2833942dca0ab318ed48f6e1a4217409eedc7bac48e215ea9aedc20c42fe125db8652832143b46081298edc30042c1216130adf8b56c71b616530b9385c6c2eb61ddb0f28825443e5236ea9c6dc5c742c26160304818ad6c3f9d2f5b8488823d45dd209509dadc226c3eb52b5b9a0d878443eb63c61051c4b56e3d7e0c010b8e8584c2ca6280d0b938229c2e360a9b0bad8789c19361e510ec882e7c2e8216e904f48797411461f78982dc30043ca2175b0b8d82c6c1a7617410ad8826a2673716b5047a48e6e2c122151054d85f6c10120ca904548247413ca3e9b85638566c3bf5369b99d88276446360838954dc58242c2617bb053d827ec118e08a70eec820e413ca1ea90f92878743da61652938dc768c3c993b1b8b8e832d45a36231b851e827727a370ca9048e4b46e2e3a0b350b3e832d272371deb06094a46e2c120b1b064d85c6c15361ddb0ba3828ec18123b2b068e4886e3fb20a39160dc5cf42d05341b8f088254248370c091ce88ac4250370c010596830241012091d0b1082dc41a9a0b3495f5c584c10760c3b0b8d8226c2df61747057d82794123a0d3304524fbae14b231630f6c4dbae3f8217f09375c31ec75d7089b0f5d4abae2c120b1b064d85c6c1536175b051d825441a220c489875c58242c260c9b1b3c82a6c15da0a3b04538ac4456460c489eb5c9ccc10012d6b840082d845555256b840987bac1366084b04a58f9ae3d721df89735c262c171632609335c2824194a0a1313d5824e42d121f830b628224a48d70a0906528284c2c8a0c9f0659859925f5716ad053a4deae144a089293d5c32942e620c250afc4ceae3b06085c91d5c5ecc7b57081b19c54b6ae163a1ebd0bcc496ae3d660bb30439826cc2f660c7306b58206c2cd6338b11a84aaae3cc21d809955c20043b0208e11655c7acc13661e729255c582416360c9b0b8d82a6c3bb60a3b158883024765709c906244acae1096094b0f5c857e27a571755045a4b4ae1002086b0535859ac3b661fb306398352c149608731d15498ae445608009d15c76043d7208b10afc488ae3d662ac30ec04b0ae16b2342b840082c7419323461042e8ed0c3b013fcb86398bf2e2cd6085c9be5c2174638226f09de5c32e42bed2bcb9f45857c267970cb90b6748f2e17ba15bd042e4b72e163a0afd047e82172739708430b174a72e1802171d0b7487ba411b12ecb971485f2a6d970a6d196549b2e74c2081a9d65cd56417e52acb8b0885f22659715ed0b0e48b2e1a3217409e65ce2cc56212ccb8ba08d32e2e320af89265c2a6c114d38cb8b938594a519717b70be8830244e962f4b9c3082f6a6e9716b904f249d2e1802171d0b74827a42ef1234b860085c743ffe15e5040a83054142a15e704eb8783c11de0aef0b2f8357c16be08df066f821042c82165d05ae8d8cc4d1609769825c58242c260c490b5487bb418a2165304368324267170ca5050987ccc5b412d8b84d98246a6b170ca512c5c22e41a5d398b8624830ec11360d5b05c84fa2e3f6615f29745c310c1665368b84aa876024d171609065285b7c196615850b5c8afcc2d660d650bb282acc5002280d0b9387c9c154e171b044d8566c2eb60adb0b038789c1ab61f7b0593878ec3ca237f31ff9831243e520d2f045c8a2cc3d3e34b30516878b42e6a17630451824c4160a1f59057c4ffce2c121e8905c84dfce2efa16fd0b9a87a7a57e70ca50697822e45de6177d0b7e87a7c2e6a0b070acd876ec71253ef385fe87b625de70d2f145987a7c69661e2d05168c3cc60e6083b061d893ce2e36089b0bad8aeca61e716090f4482c9466e609c5056749dce54860cda9db9c25445dd2177499b9c58242c2609e5140687bec2bf61dfb044d87a6c2b3616db0b238336c158e09310f28825442d521e1d056785c4410320d6d0b6982be260e716090624857146766171b0bad8bb8c12a12bb386ad8b2ca6767161304ad8251c2e4e32b304f285c942ca60a6d16598336c3d360cc71359c57b43c393ab3840c87f6255670b110bba4cace2bf61e9b066d8b2ce17221e509a59cc304166a38b3854d8241a51671dcd1f19835842cc226f11554893524e67096105308935455521d809199c5bec2bf61dfb0b8d87a6c2b36083b066d82b1c7a813e3395c1834ba5c670aed0b294d8ce2d7232329319c3024101217d111914c8ce2c120a431bf18fc4c3fc239d30ed8831241076171b0b5d8581c178e3dd31a698db8a57a71e0d0b2a8934c19853dd3852182fc4166a249292e9c2b242d1139d386528874c196616de90e9cdb4c6dc6092d05cf4db4e14860ad11fa985c6c3bb616bb05e38202469a70b2d12494934e1ad609b3051582cac41a70ab50bfa4fd4e2c12083b069d85dec2e4e0c49140087f24164a2e530b5489b0c165a1e9f0b6f878342dfa34529729c584c3ca209a9066d87bb43d3616530afd8771413c93453850485824194a0a910b54834bc117230e104218ea242d120d6b05b5826cc3b660b8b0b058f24c153609fb0463827943c3a08c50abc85ab4159216050f5287c642e713c938521826ec2f8e249385fe8e24e13b2081905674c24e2f6615eb04094fc4e2c1216130521825442eb61f5b046d8336c2e36089b054d87a6c1076172704438591c184e17db0afd8331c189228010592876c413ca17f104e2877141462) (ReplayFast.packedGroup 6 0x176b1657c2b0c1986170319d54e2be3c5a1dbe9457c26fc3c5a083e9057c55dc7e5f1e2d05bb4bcbe3b3e1e2d0b4f49cbe163a3d2f06098204c144629b09e97cb8bc16392d2f9d178577a6a5f1ea30b9885f8c3de217b905fc484be163a23771717c33f43efa085c9317cf03c3f2d3a2f937b878b4117d322f8b5d8a72a445f1e83047a4f0be11361ea69617c2a54175a0b749217c5d1c1a39382f99c482d3a505f17c5143b4c0be2f0608929017c2c74142635cf044985fac103609b30bd987bac18d63d3b04094d73e163a0a130ac182f4c10ba3b4f04094fb3e143209dc9767c79cc1ad63a8904704eb3e4de22b829567c27245f7609509167c300413b21ed904108d402499f170314a84e33e2e3a0a4304ee82ff42d8e171b05e34dd3e194a168504094ed3e63621faa95a7c282414261fff0f2282c243e1217a912354e53e14120a1304a2826e2429f0a090652820a45a51364f8646879324c9f0b1d0ef98c42418e609bd05f58204a589f0b1d050985a8c17a617d30b1b82d5c4e1e1f191dc7826cc7a1d3b8f860082c742e3a088b05e5828ac16561fab0fcc821742ec215dd05aa82f5c4dee0c370f868c30455ee0a9b042d8241c138e09dd0baa8990c2e821e71063082a446e86080c9387c8c3c1366098b1987c576455cd230f858e8f43e1ad608eb188e85d0a4a1f0b1d050985bcc13e61df304d985ecc18e61fab0bb582fac4bee08129107c331c12393c0f84008282416a217510f784e03e3d720bf89407c5bcc3be609b306398afdc17d627b693fbc7b142cc93bf793658224a57ef0b1d050987eac2fd6337696fbc8b84107535f7927b820024bef0bd305518fe242e8531f7858e8284c12a608231e9d85d0a4def1fcd05168277a55ef30eb0b768d9e245ef0cdb102887a6c2f5a2ab0927bc5b44159208c10ef84c3de163a0a130ff98302c2f660c7306358286c66ef3c71042e48dde163a0c1304098288c1546085c9cbbc2004163a17690474833a415d21667062b8783c171e09010f8085a7447ae0a490fc28b6dc60ed287785368574a60ef0ca50edc8be1c676e3bb70efb49ede3d4608129ddbcb5ec7812307499dbcf6dc55ce1df69edbc26cc50e92db785048329414261e530ae288adc154a0b53060987bac13660bf30b4489eec3bed22b78504832947f0e3a370bfb884dc7a6e09b305f98f0242d122b370b32858943bed2b378f6585ecc2bd62d369e9bc7bac5a6f0c130afb87f0c10320af90b188223a426f16130abd8a0342e3617251c654e8de4fae09b30f758805c182625db0506857dc3f860a8f040c8223c3f5a1fcd0b188aaf24faf0a0905f98252c4f56168891ebc32945f0e1f8505048329414261df715c18cb9c70ae3de7126b82a942d8a175305a98dba41826168915bd87baa49af0ca505068854415360c9b04dd879ec16f621570f75857ac136617b305f987b2c781216650afb87f14138a3a2690abc304c3f863a5704474d95e2ca61f2504f24e95e180215f704e28206415f208d90fbc878c45a01385796bd8ab9c781209b306b5823ac3dd60c13040987f0c7bce0a0d1acb8d79c1245359786528284c118a0aa5124b8224c3fd6081b0ed985ecc2f162a8105488cb1c3ca2090d175885c3a492f16090ee98e1ec3f061ea30b5187e2c2e8617f7054785ecc1a06311704f282c9418923fe90b8782434658d31178b0485bec3bf6171b0acd820ec158e2ebc950bcd5442df53217850982fcc181609b30639835ac3dd60a1b1ee48330a402f238705094ff9e1426175305a98a1624fcf0a130fe9820cc102639b106614f79e3bee22bb1f734d79e480e2ae7183a826cc3da2164b053c4fb9e674e084304f28330c3f8a20e69573cee9c142532e797638aa9c3bee27871e0485c342e1e22bb1fb3857da41cf2189049c4fd9e1412160906528ce9c13ca1fc51633831243f920b250b4485fdc4cce16c50f8185994158609cb0fd987daa4ccf2907138382a3c13660a2d06b58aeea58cf083b051d858ec70cf171b054d87a6c2d76087b04e387eec3bb236a69dd3c2e2c2fd63e7a99d3c5bec3df609fb0b8d8226c15360bbb0b63831ec13761dd90afb8da9e608e171c9353c5fac754f355906614aa9e45763a270afb8f29e18021609040c8ac9c2e36175b0b5d87944683608d905548768455d617409593c58242e3a083b0b3d85b1c18920b25154d856e4153609bb05bd8cec413b231c70fbc4e89e180216090b8e82794501a16fb04fd857ec2e360a9b0f4d82c6c107616c704dd8336c18921e5104a8876442e8208210fe08cec413b20af918e3c58f413b921c78b1e87de27d8f29470b8e4bb1e2c120a0d1f2383124598e15f69963c25cc2d160d5904704b31e730e16130b88825442eb61f5b066d85c6c11361e9b05dd85c9c18f615fb0eec8271413ca0a390f9282a0c2ca5294784dd8271c7c8521479b21827627c8f171d041d828ec2c76171b054d87a6c2d76087b04e387eec3bb215f704e28c11e1032369a9023c5a8c11253f8786528be1e11721df69bc3c206410712787850982fcc5af609b311c3c35ac3dd60ac304a98304a4b0f3bcb18c34e61e2c1a170e94c3c35ac158531878652877dc117229fa9743c229c6d0f2b23158849a1e179209e49d43c284c1516168b0f45826cc2f661fb30bf585dac3bd60cc31043c2b0c182608131b83c2f4c7fe1270785098252c2fd61df90f518224a7a0f16090b0982f242f8a2e330b0e4a41e194a0a130ed18976c3dd609b304a585fac6f561df89903c5f441811220786008326c2fb635db0ba04901e18462f7b12fd8304a600f094b18d88976a7ff70a130b2a85f542f96082b04d985ecc2fd6176b04498d7ee2f060cc292fdc27ac3b661e4a94fdc77dc67760a0d19bd8a0042e4e08a70b8d82a6c2eb61ddb064d88dec69f7080906048e3ee18021e5104a8856843f82174097bdc32942d0a0c230562859e256f709b313dd4cdee5cf6237b8596878341a1d2d7b850985fcc18161db3063985e2c14363e7b9c3d8224a5cf7267b0be88db8a4cf7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b05d5963842b7a09bd0409827ac2bd61deb0ed985ecc3f661dcb0bb5830ac158617d50f8185b04192958e1840082c741986176b0fb585ecc3f66082b0af58272c10260bbd04d185ef42b4617d50b608760416426d6129b0c28242bb20d39069282ca410196d618504832943ffe16650406828a419d979619b14881bab2c30b1d050990a84ad421e1313f393984fcc3085d10178ea9c3f554e61858e8d164f4c266618eee9198651be0c12bd30c200414260ac31014835ac16d6176b0fb58b5ac13661db30bd987ecc16e6088b04c582e2c14560b2b0fd587d2c12561dab0415857ac1396212f0bea8204c11420bd30be987a8c3b021f9904609e684ab420a75055a87fd4661e0a090ac8878243d8955a1850487ffc19921dacbcd0c2824194a1fff0b32857644bc24ea10ffa82ad414ea09490ed653a8614120c290ac855a86163a0a1304498805c13661fab15fb82174182639b1161050a86163a17eb040d826cc2f660d6b0f75831ac40920ac2bc50c32942f4a1fa50b5285694d1024c410b4283214130a0801058e9288415860d6b05b585dac13661db30bd982fcc3f56091b0b05824ac3b561e6b041592204118216c1066082b042faa1e55042e830f410460ae315fb9d8842f060a32b710cad0473a20808bb10c28243ffe08ed0b4482b24135a1ef5043a5288610020b1d05099ff042d820bdd147f85f2c3f96082b04d9876cc2f661fab0bf58772c2ed6085d064a8330c3e0626debfe0c284cad8217030f81967049b820cc306b582dac2ed609b30ed985ecc2fd60ceb0af58224c12460aa30ef153706163a0a130ade8560c2faa2ecb044956706163a0a1315af8217411261fab04d9835ac11d61eeb06618248cf68156c1858e92d0451be1d830bc1973047ff61655058185f548583085d1ad885f2ab9830b1d05099c30410ba086b0635876cc2f6616eb040d8798cb68170c1858e82c0c3bba3cb90ef15fd06142617cb0615826cc3f6617eb0ef58224cf6830bd30ef156d067fe21de2b5a0c576461b14b4184008330c1ad6176b04d985ecc1116098b051582cac3f5617eb0415857ac156a48810bea82804c281514184a98248ac2830b1d05098795410ba1f9905818777411261de30aec85f4c55ce1ff5043b82a44125a172f0b8682eb41a3a27730f285310610020b1d2240823042d820ac138c08330c1ad60b6b0bb5826cc3b6617b30fd582bac2fd6091b0495879ac19d6082b0bea879542caa085d31408329414260c3d1c4f85c343e7e2ee1053a87bd41aa61623044987c142cc60a32b8c0c760c2f064a81056182dac2ed61db30bd9824ac105617d51c4f827d42e1a08750f9f52a06163a4281042e98a062e065480a140c284c18d617b3040d8224c3e0654819c4f992062e1a1f3ea240d22042f9620df04155a206ce0226f0a440c200451fe0d4f0eff85ffc13ee092d218085f5411421d813380c7acc1766087304d985ecc18e60d6b040d859ac70bd43018400877544dfe6a013880832543e7e15cb0b8682eb44f3209b3069089ec2e2030a130f81856d4dc027e018ec185e0c63bd6e0184008330c1ad609b30f5982cacf4031d81059085fd2d4030801058e82b0c1ad60b6b04d9876cc3d660bf3059587eac12d60aeb0bf58582c3b960ceb0f0d8760410ba0c95059087c843b06087d050483294142617f50406876d4136a17d304498234c3c461f050fdc8298c15921f6d0b4449bfe10020b1d0f8e824544a761f3f0ec085c34175a0d2113cc4a3fe10020ca50b4283214130a343f04d987acc14560b2b0f95832ac3f56096b057585fac3b020c8d045082c843e4217d519df8330c16d61db30ee58786c48fe09151069491fe163a0a13042e8325410fa0ae305518224c3e0608d304da85fd2677f3dbf1735821da7b7f092d0ec188afa6b7f0c010b8e830243bb60bdb0b8d8226c163616c705cd85d0413ba1719049048afe2c120b1d050987ffc10ba091505ee85f7415860b6b0bb5876cc2f661dab0f0d857ac3bc60bd304498798c11a627c10b56856b416da0a490b0e85d1c118e171b054d820ec13760c4914e58ce7a687f0801058e8284c3ce615cb06b5823ac3dd61f6105618330c114217d505ee832543e0609230ef182f4c137a31df95af8224a43bf0b1d051a88f2c186936df842e89b7e2b0608929d6fc2c74146a0c35064a856f45b6215ca9a6fc32942b0a0c85063b4a37e3dd615eb106fc26cc2f661fab0bf585dac70bd3b5f8ec18330a56bf0b1d0bf58206c136617b306b5831ac46a1395f86428204a52bf171d0b098570c17860b8c972fc30042e3a0b8d0ec687cf42b8a17c90610879d43f29345f842e8560c1985385f86618a17e163a0a130bc18c8ea7f3f1699042e4be7e3e560cab1b2749e7e562217ad0b294ae7e14b209dc99cfc3004193617db0404830242b6237c09ccfcd3bc1125299f916083022633f16090b648772418120d1d178885f6a753f389f154fc311413ed329f868887f443f5a2c18964fc584c19260a6d13594e27e3bfe17ff160f85b7c623e280104fb876fc2e4e08a7049685c6c153636e30bad8776c1936291f9c7d82022623f09f70517876fc125a30c11b7182a6c7fde0c9b0bed893bc63dd2c1f860085c743dd20c8f0bdb824b45c21201f8f94831227fdf16090b648ab3a6fdf1e5104a88d06c1a22240099f7c30042efa09d91eb787b6418321e510ed085d0263df160918608db8c47360a9b06248abac2fb6083b04048f3be2e36175b1c7d4d3be3e060ac29277c58246dc608090f648e3ec2c260cdb102887a6c13a62ab095b7c27143f6d336f858d820ec48013d6f860085c742eb608db0b8d82a6c163616c704dd87b6413b20a19060c827742cb217409137c2764493209509637c77343d9a17769237c28c4125a36e29437c268c57ed306f96d8835aa40df202f06614febe194a0b1d050987b0c13860bff0ff1832cc60b13daf9e0487bc25b5f0a9b04dd8a72a4b5f1727055385c6c2b36175b0ba3878ec7a8136af858e87bac2bd62aaf84d985ecc3f56) (ReplayFast.packedGroup 6 0x78a9840083294142628df34948760c3caa5c3129b88330c186a17d506b582dac9e1249890b60826cc3b661d81051582cac12d617eb0f0d87c84156a7151043e99784136a089305718569411a56929865282c74d6926fc9311482b0c1ad6176b04d985ecc3f56082b042e85f54cbc2091506428567c10de170d11a5588a6194a0a13341485e0cbe920c85043788d2c2e1a159f15af960a63e060892b414d70c4198649890bea835ac2b6a09b3051582ad2df930801058e8775412aa16550fcf90b24a6e20cc30ec089bc41ad60b6b0460833041582097704d9876cc2c5a0bf30fd58246c2c16092b0ed5879ac10ba56c90b818567c4aa2170d05cf8e04476e556c98652830f4cbc22bf705718208c2f4a16a50ad29d884146542c98400832942f0609f537a48760411825f490642821bcb982234b056185c3416d6159f0ed9824ac10e95f49a15095a82de930a130f5982ecca1e209b30bd99cbc4b693081b04495ad268a9217832ea482c7442860c352cd890b02ba93165527d883294b98276f1064295a828a930801058e970c4a6e20cc3051a830d41ad6095504d9876043f560b15042e5d926194a0b1d0509986242ffa1ffd04018300c3f1e1eff044e87a7412260b130aff87d0c19660d6b05b585dac13661db30bd987acc15d6092b0675820ac2bd61db935c4830d4194a165504918778c18260c850f315ae26100226f1067b926243baa08a10b2a876043f7e08c10b16821d42f9e0d3f04e285c442e1a32b0a4c4c20042faa16c1370058626194a0b1d050990dc43b7e0cb32e7897fc4fe1217eb040d826cc2f660d6b047587bac18d60cc334448217485420bdd058187774190a1de305e98ffece1816889858e8284c3e3a5f0904de945043bc57f09a78498c22be130ca50b42997829e1308010f2a8760cb8620cc30bea835ac2d8209b33700828ac54c16309858e8284cb4125c3129b88330c5ad60d6b0bb5826cc2f66088b04c582e2c3f5615eb042e82f7416061ddd0bea8224c3bc615d90f5187f4c4bc21f2ead04c2004194a0b1d2c048217490121fab129d826cc4de22d6b0be5997842faa16850b608d0fab0130a1305818c0ba90130b1d042e87eac136608eb0f7598fc2bfe30b1d2cd89dbc4fbe2085d0fd5826cc2f960d6b047587bac186a0cc331f8df2c42caa72f0bef8c2c74142659f12e188330c186a0b6b0bb582ef4946159f1858e8284c2b7a09bd0ac1830d411260c2b04a987ecc3bd61de2bb78c5fac103609b30bd985f2c1ad60c6b10ef8330ae5e30ca505098784c402e0c852e60573c6a1e24fb1065289bc416ee1ebf0adf8323ccbc20c850b3788504139d50f18f5982ecc136617b306b58f6ac15854f71840d859ac50bd57718be5820acb86209b30bd987eac2fd6176b142f54dc63d6640b105d950dc6163a78312ed893ec41a9e1dff0bff999c4a2e2338b05618850c1ad61e5516d8545c6163a17eb040d826cc2f6617cb0635830d4ace31e55042e599c61002747119c585fac103609b30bd985f2c17660a35061a82454162a60710f9f5d1c610020ac310a188b641ad60915058a826cc3e7e1eb33038c5c343b020d2106aa8be642cfd4fb1840083294163a0cb305618850c45b20d6b04d987acc3f561e55042e9f6c6162a368aaed8c3294163a0a130681974c489620cb320d8966c6163a0b0305ee87774146a7f412e18506c610ba1fab0635826cc2f6617cb06b5823ac3dd6081b061a8330cf9621e13100b832142caa5cc0be58c329414260893101782f4c2d0a09230ef1512c6163a1dff399893cc410ba67310fd5831ac816309b30bd9835ac10364430a798c5c0c499e43310f9f59cc6163a0a13042e96cc618d66b318bd98206c605d73318f8187cfc52a243318b8682eb4c7215d31858e8284cb4621e430ac1826f42b7a0c350be5830ac13661fb30bf5877ac112609530f818778c145e1f3f0eff85c34175a171131c8568c6b8626a318f2a830d294631db30bd9833ac2bd61de31ba794502b86317cb0415826cc2f6617eb0bb5910c667160cc2bc18c2004163a78a132f08353c3bfe17ff3b688ce2c2fd61feb040d826cc3b6617b30be5878ac1ad6172b05d9831ac4de209f70496908442e1a1f3f24e8821743b061e550fa185f542b6a16c13d005274610021703048a87d0c2faa09f50450821d411821d80bb68c200414120ca5058e8284c3ffe4591332882b0c1ad60b6b0bb587dac13661db30bd987ecc3d66084b059587eac12d617eb0f25824ac3b561e6b0675820ac139626f10449827dc125a42110b8687cfc2f067151042e824542faa08a10ec08230419820ac1053a830f43b5a55a10b118252414f216650512826e2e2a308010509879542faa16c10ec082c843e42080d0be9821f2cca3080106819a1443b060cc306b585dac136617b30f59820ac4de209f70496908442e1a1f3f0f2a85f542d827100b428c2c74142657910f9f8ad7c2e060893042e87eac13660d6b1afd55e462e1a0bad2ac8826cc1ad60cc331c88933c6eb21daeb1c8c25442eb61f5b0b8d8226c2e0e088719cd556463d6626f11d4f51646163a0a130f099c244c3220b031be59d782c3230801058e8284c15860d6b05b585dac13661db30bd987acc3f56092b0f35820ac4de2085d04fb824b48422170d0f9f824542faa08a10ec08230415820a7506a9830f2e1230801050483294163a1f1d0ec18330c1ad60b6b0bb587dac13661db30bd987ecc3d660bf304c582e2c109608cb059582eac12d60aeb047987c2c3c960ceb0f0d820ac139626f116b59d7843caa17d50b60876042e420b210f908203410fa6411055285b14158a1689159587db414c5421195a08db8c15361fd1064d85f6c45ee291eb208c2004194a1fff1d4f85c343e7e1e550bea85b043b0217e9370082c843e4209b50406821f411a61e2329f08218cdac20c25067654f8614120ca504dc94d8414f216650b2485742ebc31f0332408ea7acbc30801065282c7414260cb32cb087c74555279610f098ff9c402e09b304c582e2c1196)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76851fa0506162c260a3b04fd8229cfc0a1652bb42c3004ce0a1608b342c30042e3a1ddb0fed85c6c3d360b1b0b63856ec13ba1dfd04ec87b6412323500ba42c5c74142609a305518224c3ca654053d0298214d40a0808b042c30042c127d052d82879bc2f621db10ba099c1614420bd116988fb1ab60b0c01237c87ec414761741054d828847d8d7d058b048584c16360c9b0b8d82a6c2df61747051d8229c2ca67e050f3782bb4176241059d9585872fc0b16090ed885c9418921ec904f2558162e4a09050abc82792f40b171d06049a8163bb61fdb0b8d87a6c2d8e15bb3e02d301413b95c05857687d5415994c058efe8786413b1540586008584c18de15df0438820243bb6171b0bbd8201c3b0e17270b2982bb42e4a0acd058299fe610c216d4a3fcc2754da317bf9854d8326c71f56bf98b09827ec118e08a704f288a442c397df9840082c74137a0bbd2e1885f542d820c34a2fcc30248df20808acfcc2c7410e653710639826f45f9561f98ed8995e283f30b1d050997de410c60893042e87c0c5a461faaa37cc30042c121fb13abc5abe6caf21740a57cc34cc2bd972f98be883122a5f30a130b098260c17a60b33367ccb38411254cf984e9835b2e9f30b1d22bc8298c137a3aa70575563e6163a17eb040d826cc2f660d6b06358f4ec19855f798fd185e8c8af14f798f868c302eef30b0d1fdd55de6194a08250b9c51de6180216090b938229c154e171b054d8566c3bb60c9b0f1d83024101275798ba082ec4caf30bd10624515e6163a0a13042e945e43f560bd31d53545e6163a085d06318e2e410d55e798ad19f2e2dcf31609058d8326c2e360a9b0eed828ecb4f30c09040487f4417620c48a93cc200414121fff04448295c3c6e0d370f9b85adc3c021701048485c24c3b20bd7303c87e1480f160798f16830da80f34cb91400856dc2e4e08a70b8d82a6c3bb675b9040494ee4f9727db939dcca37c102553b986528321457021f56bedcc568c13461f570438858daeb730ca5058e8284c3f2e1585146f8304c10265cb93e5c9e584137a0bbd0ad182a8c402e09530661826cc16d60a2b059582eac15d61db30eb98772c12567e38be5cdb96414255cb984d185a8cbe914cb9858e908e419860d6b0bb5826cc2f66098b05c582cac17561fab0bf5827cc2bd6085d299c9ace43f2e7b390409856daf6730ca52d9cc56142b6d6b398f869cce296737ed906525cce684220c36a99cc2c7414261fff05de85ef4c2721f0d391c904e411260ced0f298203415221e511b718ffbc40a16139ab6c948e2827309a30adb5f8e6194a0a130fff833b414c60bf50ac282ad41826089506a98304414e972398551856daa47315d93d6c588e62e3616c6a11cc2c7414264bd904de82f4c10ba1fab0635826cc2f660d6b040d82b0c11260d030f8187f5c186e0d0d37ecc2eb4152a0d1d0ba387d1c2e36089b0b838221c40314bd9b4ec82b0cbbb20b1d19d596cc414255dd9858e8284c12a61d83042e87eac13661eeb0ef1856dad3b30b1d06b5826cc3f5633aab0ecd6b642b6d41d98bc1960a2fdb308050b5285fe2ddb31d870b8d8776aedb32f110b0e55b66194a16a50f52898baf5b3093905ab56b66163a0a133b2c98d6485b246993cb050b66194a158504c28a37c14264f5904a99fd64112615832e188330c2ed617b304b9879543ec20c34bfacc5facbeb309b306b58ed7a9eb30b1d05098778c137a0bbd0551970c4198617d506b58ef3416d56359858e821743f560c6b04d985ecc2f960d6b0f758206c198641a905099456412a6302ea8acc284c3bc60bd3044987c0c75bd6e59afa48784cf0317659858e82b0c1ad6176b04d985ecc3f5609730b4582174194a69990ac2826143ec21e5510a15d16611a61dd3044959166153617bb053d961663bb20838b42cc850412ad4859858e8284c750e69992fa48784c4fce78191a2c8a37c10260c1305e987a8c3bba0a23066187d5c45b20b6b0fb5876cc3f661f4b05858272c589e0ca50fff85ea44fed59998bd68574ad3330b1d050987c744c9e79610f098805c13660b7305c582cac17566499234cc7c0c12a60c1304f5857ac3bd61db30bd987ecc3b96176b06158330c192a15bd0bea59266163a1fff056182dac2ed61db30bd987c2c12e615eb04098304c177a09bd04d185ef4184621430676820342b2253190ff483562a6330ca50fb08c064781e1ea5186c5b4662c120ca5058e8584ca3d20d4505a285d143e8a16e70b0782bbc123e0d1f044f82a7c13ca0cb30b7d87bec13f6171b044d82a6c2ef616c7063d826ecb0325c190f8e9dfa2b8330a132fa48784cf032441932f093ec288336661058e5e066fcc20b1cac0cc32942e3a15850642917a42cee17af04ee8d48c14b217b10b025dfa62e3a16bd04ee917a4f2c243e9068187c0c2bde08cf0b88828e287d30b1d056185dac2f6615eb040982ef4cbc22142a2f4c32942b0a0c850b3b85ebc58863522a8f4c200414120ca5058e9aaa415c216e10f70827842bce0897064b8265c2c020b0105cb832ccaad21f1d33b482b0c1ad60b6b0bb5826cc3b6617b30ee5824ac105615eb307485a94dad160e9858e8284cf2c2081306098354c177a0c7510b459da614264d6925b49e58412a64660a5b4c32942d4a158504c287d843ce609b336b4ccd643ecd4d69bb78967c4b4615569865282c74d8d27a69042e87eac10d609b30ed9835ac1916178b0661992a42d4a0c8504c287e643c721f66bd34c3294b36222d91a2c82454142e1585040b85c3448de0c66b634c3294df520ac306b585dac136617b30595825cc2bd67aa9050997d2410260bd30be987fd2df530d03065282c7483520bdd0b8182c0c3bba081705b385c342e2209510bad87d6c2e36089b0b838221c51be3ffb0b5a8304c3c2e08f50ac2831b418ce162d1758506a6194a0b1d042e87eac13661e7306b58330cc9527aa98ac2826143ec16aa98600832942e3a7649040a828543dba0d5f05af8337c2dbe0cb33c54592a6402e202ea254ddbc4fbe1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e50f548587296eb16091e48925d4153617db19cf82024115209e50f7d877ec1136159b0b2382b1c1ada161ca4bac584c13f608a71b2b585d6ee4a0d0d0f9f5f9d6194a09250476828ca9ceb395f06525d9d619860a3316c5835aa8ceb171d0b0987ffc19460c452c7c96ed419ba16030481823fc80ea1d6f3fa2877faa8eb160904048776c2e36083b05438761c18920a8d303ac5bb411994075bdda9ded4138a1fceb7dac31642c321740bbdacae0415360a7b1bc387f3af76b092d0f5f56ed688aa0d650bb295354876953b5860492cd4101143b58b048584c3ffe62b50456832b4131e1e7f3f0a85dfcfe8a096f2f5a8268c177e087120dac2024ddb208ccaf5ac2c741426085d0fd5826cc70460d6b05618330c17a608930f8185c343c7d62b5860085c743ffe70b50f74827a43b1e280106a787c9cfe8a089b0ffb87dec3c0970b58b0497f54e66a28010b938229c154e171b054d8566c3bb60c9b0f1d83024d66b36bb397c52cd6ffaa1608b99ac2c743ffe16ff3fa2855bcc26a085d0fd5826cc1ad62b81056182a6c1a0617bb053d82f3c10325858b09ac30042e3a0a130b0987ffc2d7a09a3055185efc112608710f29820243bb60bdb0b8d8226c1636177b05438761c2d8e17270ebd82c1413ba16530b1982334159a0a8d043087c8c14622ccabfead87e47e815fd58fff95f542dfe092d0edf55f56fe8a4dd504d19b75450020b2d0b1687c9c114e1e6f044d82a6c3ef65cd4b6eac7ffcde294dd5858e8284c3ffe085d0fd5826cc1ad60ac306618340c17a608930f819eb54127e0bcf183d8206415360a7b0b88858e2f5ab2801059687c9c114e089b054d87decb9aa307b0ba75735699aa17b11a9153356160a0c591103553562e3a0a130b0987ffc2dba15c30be185e4c132e0aff0bff9fd1416de4d550596858b4125a081d061f829fcb9e216a3044987c0c185e173f0b8894a5412a23b5b0ebd53556b2aa09a3053f821c410122ec30482565562c120b1d0509821743f5609b306b58ae0415860cc3054d8340c17a60a3b053d8224c3e060c2f0b9f82064a52a16390abd875ec1122171b044d8312416360bdb1b5d51156163a171d0b0987ffcb92a16dd0be185e4c132e0aff214a9f65410ba1fab04d9835ac15860d03061785ffcfe8a0b6f15c082064138a6458becac28242c120b1d04de85ef419860d6b04d982fcc171617ff3fa28268c16de0a7f0438820243bb6171b041d85dec120a1fc50592831242b5e0a490b9c826442d115295840c827143ef14295859691fe4187d5c958fff99054fc2a58950f338763c165a76490587562563ffe5d15284a85bfae12b08430557542563ffe7f450ab79dc5413466f158bdf830b4157d7715858e8284c2c261fff042e87eac13660d6b066182f4c11261e53308a82f3aba2b0a130b0982cb42c5a772523fc9fd1418de15df0b518224c3ca616cf308ac2714be4a307abf0ac2c7414261fff04c7879fc2c5a0bbf0bbf85a8c13460893042e87eac13660d6b056187c0c3b9e1e3f183d85c442e1a39c2b20ac58242c261fff3bf287cb4115a098f0f3f85874118e0a9b27f28ae0412dd4fe5bfa285dfaefcb0c01050990394148270e50ffb9fd14bef208930f299379410121fdb0f4d856ec53954de58b0482c742c265ae5042e915e43f56084d04d9835ac1986098314e585aec2e361edb0b938569c16e216530454832a416655ae58b048218c2d1e0bb114e585aec2b76171b0f4d820ec3fb60c49060487f44191d44e58b44830946f0158e58b2985c9c2e36322eb872ca72c730215c51465503962e3a1fff3d5285c5c2dfe59f93fa2855bcecca08090eed85f6c3fb6171b054d87a6c1076177b0b6385c9c13f615bb37329e5942d7a7c04bcb2c58242e3a47a5062482c94120a0b0504f2825e414b22146b732c7ffcf8ca0bdebb32c58243ffe1db1043885efc13462b81054d828ec13f608a723d283122f8cb080106008582410121ddb05ed85f6c2e36089b054d82c6c107616c70b9382e6c13f676a5062491e94fbf24da50ec082f4447b547a5858e8284c2c26085d0fd5826cc1ad615c506618279417a61725367c5369610020c01058e85c742d7a09bd05de9f7e413ba5c310bea876043c2a0d21197185d0412320920bb52c7ffc164a09e52352c2714179d7aa5858e8284cde8a085d0fd5821ac13661db306b585bac15860cc305e999c94ee4a7f452b928284c2c2647f904498794c2d9e09c515c097c96153609fb045388e8aee4b47f9051f55c96da320c6eb392c284c2c26602504048776c17b617db0b8d8226c1536083b0b3d85dec128e17270ad3875ec13f608c722128798c109a7c2504498794c2ca64e250adc983142e9d4e258b049e8942e4a0c490f7694be2f44b16090b0987a24c44a16530b928f48ac44b161306498db2af84b0a130b098224c3ca61f030b29958149b894425bfa29a3148af241f90f9f834342fa22150b012d3b14df8a7f452fe2c210c3b5d6fc585098224c3ca61f0334e298f1410760a3b0b8d82a6c2d7609c73e6258f161802160926e2876c42f626af8a6e2c582414de174f0be883434138a239b06245a7162c120c9b054d828ec830a0a6f0be88343453a20c48a762c30243bb60bdb0fed85c6c11361e9b058d859ec2d8e1d7b0add9a314f98b0c010b8e9301413ba33b10afe87b6414b217a1116585d3ad18b16f90adc9fd14145e60c584e2820642ef17f45865283214bcf16f458600858242e3a0a130b0985af48ff263850bd18218c2b460893051f859fc3ca64a4505d887ec4c08a477906048594c3bb60bdb0bed82bb42e36089b054d82c6c107616c705cd8231c2e820c4904ee8587412321d950ee482482948b0c010b8e8584c10121ddb0fed85c6c3d360b1b0ec385b1c2e4e15bb04ee8594c3bfa5c0504ec9411612321740b022c30042c12161305d887ec4ed0a47790ba08594c16360c9b057685c6c15361747051d90412c70b0a1323fc9d214147e176f334283024101208710ed8859fc174608930f29906141536) (ReplayFast.packedGroup 6 0x775db1ae82f4418120bdb044d824ec2c26495d2a2e824cc2ca5635d8b09989b4883a16530536934729abb09fb3e3682a6c17a2455d8bed83022f2bb0a1304498dd644d4d495dab2e989b4a2bb0bd106048776c2fb6171b054d8256c11b6609cab2ec584c3ffe1653220e82f4418120bdb0fed8226c3d36093b04c387a9c2b76545d204e82afaa8bb0a6d1565591762c2608090eed82f6c2fb61fdb0b8d8226c15361e9b04ad82a1c3b0e093b0bfd8261c3d4e08db04fd8231c2b7609e50fe2972748dea0a0d24ce956742ca6441d053695a72ab3b16130649834ccd7f208cd0fd682a32933b16130651824cc2ca61e5305368587416da094d334e95a7617a22acab34ed4c74f93a1def0b5f826fc194a1f2f045c8210c853b65f505095f2763fa22e5eae4ec5c742c261fff055f87f44d13a09330b29879b49839689d860090274c4da0b81304ec58448d59409d860085c742c261653220e879b42f92676d04108b50af63b172723bc85c6c3f62731d8eed82022a63b0a6d2d0e9347410120bdb1e17994729a3b0c010fd882d34b559651d860085c743bb60bdb0fed91bd42e36089b0f4d83434163617fb068385d043eaa5a6d04ee8315414fa1f34ad0ec5c743fa20c0905ed87f6c11361e9b04c387a9c2b764c1db3b68277414fa1d7d0f6c51076180216133ed6820243bb60bdb0bed85c6c11360a9b058d8761c128e1727049d875ec2ff609870f538236c2e8216530f299b7b49dda1fff067f9fbb2dbdb0b1d050987ffc3ffa08030fbf91bd4f9da0a0d04ea82d0c2ed617b304d582f32fddb1fff2b768307c9ddb46f50f869f3b2addb171d0fff9adb4f9da0abf0fe8879b4ceda09dd066a827b415997ced8600829b489da17c90fe8996b417420850a276c58242e3a16c92fb6996b419aa09dd05918574c2e7a0af8afb6d9db42e461f8d0ae9875d43f29676d9fd88348c3f197b6d8ec18795417e96b6d8fff827543eaa65ad0fe8879b4179a17c90f55826ac136617b30bf585dac14260893065287ffc82da0aaf045c9f9b282db1f0d18cf5f9b63ffe0aaf1c1082834d019766d8baa82772acdb0b1d050987b0c13860be2ad36c5c747f621f350b1e828f4505d626d8b09824cc98d97c6d860085bec798209faa636c30042c267dad04048776c2fb6171b054d82c6c150e1d87046d827ec190e08c70ba0827941a6608cd056682a3417421f5539d687eb42c3973ad8521821443ca20b1104465f6b618021fb10ba082c6c2e361ddb1903596b618020b1b05438761c2e820a8d0fd883332a35b16c704e38571c2e360a9b0acd8776c1476099b22fc59ab64b560b1ca356c2e4410a17aad8bb69d9d2b55b17410b0e88b84163572ad860085d047d320b70a156c30042d3615bb0ba0859643db174ad850982eccd6625370a256c32943ffe17d106048776c17b617db0fed85c6c11360a9b0f4d82c6c1776167b0b6385c9c12760c7b0ebd8309c124e1ea704fd8231c2b7609e50fe29c0b4174a512d249687764f25b36a705e7564b611b20c050bbc524b68dea0a0d3096544b6129e598cb096c3294190a722d3316958b43bb236a70417558b6f05a5a2cb316c77646d4e1f4ebd16c335418c15a2db616877646d4e0cceb916c584c14da1fad0b2985c942b7238e2b616c5f24885a47f9068887c342d9d442db42c87d5af05b0801058e823a419d229fab816c2004163a1fff27e6823a419d225870ac753f363ffe598d2c6687dfc19fe0d37060f8297c881a49cd0b06824fcbb9a7dcd858885f22bb9b171d0b09825b42cda16530b92856e411f21779045e8228a939b16130fff9d434959a16530f2999bd468b256cd0f3682afaad9b1fff0be487f84ab1a093f044882f3a959b1fff0ee985c94be92156f05578568c2b32256aa666c5c742c260a43051c87f643da62c1aac66c32948dea0a0d3726822e4ba1a16af04d787ad4125e474d0be496d341a221f4ea3a6c7764e11a0b4eada6c5f242c3a6bf905b68794cca9a0c130fe18574c169e171d0bec8220c5a85654d850987bac2bd609b30bd985fac2ed608933f2685e0c16857e4d8b818250c96196e4dab869a9347f5e0d032d2685f241a22082ead26d6c34105d6a4da4268587cf09a17c935fc9b13413de08910fa75b1366d5e0c130fe18574c15f217d90fa75e13618da1dd9384687d3a909b404d0b9b91fe49ef217dea026c2c742c26478d05368594c3ba65f490f8e940328f1b17c935fc87f843ca666f51a2c95634db1a09750ae987f0c8cc16d8d8feb91fe49ef21edeaac6c7ffc2e060ac3244682daab31b0801060087ffc2b6e0c9f05ff857fc2dfe0b97056f91bd4141a4f0d30ba87ad4145e69f5384685f24d7f273f50ff087c443ca646750ba0967d42e060d21066194dc43b020b6b0b8a922363b662b42b846c58242e3a0a43053687724b61a2c1b0fec53c36194a770d845c876baae1b470d0fd68767a8e1b17c906888333ab61b16090ee48c482961b0b1d050987eac2fd6091b199482172ba1b4d0d1c2885f229a1b0c6d0b975d436194a1fff0fbf833fc1a6e0c1f052f96034163a16130fff9d0343dd615eb04d985ecc3f56176b05618330cd81a1f1d0b8197d24127e0bcf0ee9822442ca6096d0be45b0363ffe35a105575d036182608130511919d2881b0ca50fff9603611720aaeb406c2f3c1a220950b806c57a411b1500da93c919d4e771400db68c8277affeb1db30f0d57fd614120a132cfa8330c1ad609b305f985fac123616893f3a8224ae7eb0a1304fd8231cd7f209e50b0e8794c3f8a0b6d2cfa997d6198676751a3c835aab3eb7e0105095a7d618121ddb0b8d82eec3bb161f58efe8a00a83eb0ca506428ae04ae496ef58b098231c114e3b110b0e59bd6f2c27cb8a37adabd42c257af586048bd2c11f16af58eed85f6c6c42171b054d834cc2e4e3686ae7ac582413f61dfb054d8566c2fb60ac714cf5e3d62c121ec905e48906a91eb0c55059a5c3d615da161ca87ac5824ceea0a9b0bed8202411520ca904f28fa6c2c3967758b04827ec118e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c704538ac44123a17ad0fd69658adec717550faa827743b2a1740b3b1c329414ca338b0bf58b2644c5d4b6384ee9cd8e2c1216130b638271c2e360a9b0ba3828ec114e2b11048e9158e18da086d2cb1cec4418916963854c8760292c70a130f898225c2e6e30c31d658f022bcc708010530825843b01766385bb85734117d66638f8688cca8cc70c010b8e8296418b2504504ee5c98e2e3a16190f0c97bf284c71e8504fb5f18eec066fa305068854415360c9b0bed83024101260630b04893bc13ca239b150b5818e2c1208a906248f3bc10756fa3860085824dd4615b7064f82ffc129e0adf39d192a8cb90573a386529f68cc37a770d3b925f68e2c1275a333918caec2c1175a3b2d199c8c2c1165a399cf82a6c13f65ea304f25a68e14120d6b05b5826cc3b660bf30b058974abd4709c505175ba8e194a0cb33cc182004163a41833b919608ab547169f0f6685e7a95470c010b048584ca35a7b1d373c9e08c3bb617db0b8d82a6c10760d3b0ec38569c118e2151062482ec42dda3cbb0b0e826a42f5a7e230b295dc8e2c1247233391d308c1891472386008584c673e0a9b0b9d8231c114e0ba710a89b08cd3fa1e653111946b4dcf20bb10b769e08c1352161d0eed85eb42e3616530ec39f88eac461d910bc885d0418625a22ab11c5c7412c60b3304be82b32b447171d04ee85e546b7d72238ec1879541019622384e29908a84470ac3066187c0cb3e96c2385d69a90a9847083b3a11c5c6ca8471ddb27015908e2b9e1ecd0b675e08e40420c00ac11db60ce48663c2a411c2004163a0a130ef282f943ede1e5f0b4f85f54b86217cb0415830ac136617b30fd985fac2ed61deb104358f0e10020b1d05099850cf5861de505f287dbc3cbe17d50be5820ac185609b30bd987ecc2fd6176b0ef58304c102666c32e188dc1c158566c3865291b0e1172092ebd61c3294ee86161f29619cb0e1172162ea961d6a0c1802160904f797d0c1892083b051d85c6c15361ddb064d8302410120c310ba08fd043f620baf277e85fbabe876efd34fe5bd0e161609cb15a75dd0e2c1216130518830243bb617db0b8d82a6c1076172706249a90c175a17ad34fe8594c138a1dd30be783294d28608b905a75a50e163a47f92fa487c74a4f161438b04828c418121ddb0bed85c6c1536083b06249a90c175a704334fe5a90eddea1dc5287a5c90e2c120ca505d283214b70650430b4f82f5c83ea0c6f054d828ec13f60c49059282794e08709c50b675410e2c127b830fd78ae0415360a3b04fd83124164a09e504e28333af707442d23fc56e0e2c120baf15c082a6c147609fb062482c94ddfa09e4b6c1d6a0c2c12082f04e29a7f458ce0c48bcc1c30dc137e7182b4c1c228493070cc10ec05c60e10020b1d2f419060e11d20ce912c357a0e194a76832741c22e43e5d76838ef790a0cc37a1d9f20065ea0eb97273b8ad41c5c3442a26e211b718bac4f7f162838f8199bd285070c010b049720ee106171b0eed8302410120bb10fd88312414760a9b064d89602e1071609041d834ec18927f03860085c74176216ed0404951d43bb6171b040382a1c3b0e0d27054687d342afa5d0305d085b52ba0709a91b30967f29a0708b905ab5d40e2c121f0d27bc8db8cdc420a9b064d85f6c71f624ef0bad88e6c6aa17e03ae5c8204abc070a9b0bed9380e14620c08bb01c7c3442a20a9b064d8576c2fb61ffb05038241c1812080936019400af8070cc31aac92c32d8070c010b04830c4673e1741062487e8410760b350b8d82634485d5003860085824cffa4bfd0ba0856c418923cd105bc8fb1acffb4bfd060085c742e821fa1249e52ff618020b810b108b46c166a1ed505d8821c48df22df7140d557f611261ea305f1517f63e0608d2bcfed2be42c2559fd859287d8ad3fb4b750bd6943d2e3fb4cf90b09547f6142608930bf597d6456bd5efda15682772ddfb09c50fa753bf66d5e25dabb7ec5824194a0a130f4482924df7a1f330459832cc18ca607d283e856dc193e0bff0aff8253c172e0adf044985fac13661eab3cbe828fceefa17db054d827ec3e1a78f5237a82792eefb0c010b0485c741812080905e8827243fa21f0d12558ac442e820a9b0fd08241c138e653d045a82cd42d2a2802bcbec300413aa6189233e9e3d4b9ea24ab04f291bd41812080905e887f442e821fb130de519f63ffe5c7d042685f32d4fb16090f6482f242b92547cb13ec5c74147a173d04ec571f6c37a1fd10fd6956f41811547d860482f6c2fb6089b054d824ec118e707d9e8385f22a0fb1fff0b7f581f63ffe0a0d0b7f9e3d4ae796fbd8ae29cef29f7b0b0d04a85def63d5620df04d559ef6156a1ff4a3dec2a3c2bbe17ef063f858dc8ff173bda25691374e87a5ebd30de87f443f5a0c09120d956f63bb60bdb0b8d8226c150e093b0bfd8261c2d1a2e5eb0dec22fc3b7e1ecd04ef57af6967a16092d5e82724181217db054d827ecd6795abd8b0485c742c260a433b9e83434aa7a09e50b7d87bec13f61dfb0b8d8226c1536159b05dd8251c18f60c270bed82b1c1812161d0b64857b41926613cbb9ed73d4d679573d8506973d413ca46f51ff783022d67b553d04f252cf63fa21fad06048776c2fb6171b054d8251c118e622535fc554f6fc7a3206b29ec5c7456220a9b0ffd8241c927b08b5059a878f418a9613d8eec8886c139d7e3d8b048776c17b617db237a85c6c11360a9b068682eec128e0c7b06138231cc44a6bf90ee487eb43bb24ccd04e75d0f63ffe0cff0b8b834dc2b1e0c1f052f85bfc2f7e1ecd05ef82afc3fa20c090eed82f6c2fb6171b044d82a6c17760a870b93831ec130e0c2704fd85a3413ca1fc52a6e824fc2c1a0ca50fff960342c2661dd0b928594c3cda172305c65877614121609065287ffc2ade0c850ed182abc3bb230e10b4485ac4a5ba1dc9266682f3aa5bb0b8d0fe182f8c3b721eeb04d98212c1296380eaa6ec2a542cda1d8ca26ec30043ffe084d28d69ec74c8ba1fb126ae82794eeba515d0ba09b9e4157d) (ReplayFast.packedGroup 6 0xca505b49ed2c19660b96bda5c3294cc965e4b0b669d52c2fce0b2d051682e5c18ce1e170ac29ea0aea971f8538a58319ca3d22801045382a6c60f60b66b8a5c3294172e1f670ac28a37c8f155e4ba5c5827543f0a5f8b31258319acc970cb905b35192e12960d4b04d9876cc1ad6086b0ff58e17ac49716b905cb9312c500276fd37d15312e2e4e08a705539ec742e360a9b0acd8785c3bb61e3b0f668a37ca76a25db067357e2e194a0b970ac28773451be1f6723c5c210c50d231492fa45ae2ec3c6458aa5c5df62c2fcd738b8b8e92f8c3bfa0cbd065a5f62e2d7236d927bc82a6c3f0a3ec70f0c92f8a8b177cb92c7c82c74fd165c310661830d42ed60bbd18495fa2e163a59f10ade8850a9d171d830f2a85fd2ad1744b3060459a2eedfa7602a345c26cc2fd6338aad45db38c12396a8bac858312295170a09065287eac18d609b30bd982b2c3fe63c09140a5d22e3b421ed8aa45c282461c20cc30b44835ac13222590a445d60a41185708b8f8687a7aa1170ca53045c22e4165d408b8504821ac18d61db30bd985e2c3fe6158b0b449ec2e2bb20991059c5ac2e14421740a585d198c3db1730b842e85c0c5dc1630b845c87d9a86170ca504328f02475960cc2a685c21cc4de1750b8bc19d2b41986176b248592acab2172e870b095a42e17721eb8a485cf50ccf65710b9ff78db8aa21708b905fb5842e1a5e4e0aa085c255410197e0b8521826ec2f8e3ef2a705d582c3d5e47f2ab05c5c742c261dc305e185e4c3f260a7f310596fcc2ffd620b8f7b85ffc10020c01058e87a8c17c676753f3a9e6cc16da0a230adf82174dcf24bb305cc9e08c3b021ddb0fa085c6c2e821d870fd8823328fe752f30f1794fcab7e70ca51e049beccd8e61664a9f9c3294c4e66af32af9859fc2efe09f73af9dec74500155f3850482c743d460be33f3a9e6cc2d120a230524821742d7a4bb30f8c832bcade54ef384cd8ab8c13b956f3a6d98a0043f6e08a7054d999cad5e70b1d0b8e87ffc99e552f3858e85c743ffe1e2f29399adcc99e71e7f047b85efc2dfe51ad0f5182f8cfcea79b3051182afc10ba6e790b5e92eccf04609dd0f8c87f6c179e1e9b050c856ec11b16b73850485824163a16130fff9a9cc3d464e7505f19d9d4fcea79b305b685a2414460a4905e68217413aa16bd25d987c64ace61f2d0ee7858745e226672ab39dba8c10ed66738b8e826ec138e3ecf046c5a9ce2efe4a7384fb9c9ceedfa4db2a939c3294c4e73c0937d9859943b5e6c73850483294163a1ea305f19f9d42d120cc50f5c8248cc92627070f8e822c42f317fb384aa97ece3e821d80b7d9c2c74bcc677b385ac8fe7ccf67080105ac8ed0cd2c55bb3842e9aece2b324bb3840087fe410fa1ea10f5850ece17e668b304d985c0c530d4db38b5c986ccf8c555b38bc19eab2cb670cb90517516cefcea79b3840087ae4b3261df90b5087ac2a36708ed05fa586ce50021727045382a9c2e360a9b0acd8776c19361e3b3d59d92cc18115ab38f5187e8c2cfd4ab3858e835ac2ed609b30bd987acc3f56168b16b5821742d320b58b259dacd42c1144b38b048ce7c3fa20c48b459c2c7417e61ff304d985ecc1ad60c6b1a2f57cce2c260d3b059d85c6c113616fb0ba387c9c13ca24510b0e52ccec9a654330600858242e3a16130438946b4f63a26c336c9820242ca61ddb05ed85f6c2e36089b054d82c6c1a760a870ec38771c118e6e932ec982a342c3a1e89046687d342da61ed305b182e8413ba7f030ba0858d4126a1719055e550ce163a161305db8319c3cee28df0bc18330c1ad60b6b04d9876cc17e6084b0fd5825ac12361e4b06758e53c10ba79d3054d85cec13f608c704539ba4cbb26091d0b0e8594c164a09d30fc882792f3a70a0904dd827dc15467e7505f185a24149216b90b048584c85a615770f869998c123a25af0ba38594c2e361dc5041d8c10413c942d386528795410fa09230f8c83314e01a0a78b269c329416da16ed3fa982edc3cee178304fb9f00c3c4a0876bfa9c58242e3a16130438946b4f63a08090b298776c17b617db0b8d8226c15360b1b041d85dec150e1d870ebd85fec130e1ea704638312414923d073b7e825942f060cc32229835ac2ed609b30bd982fcc2bd64a5305829b14c151a499315cf5294e14120ca5065190a741026092505cb85a22d8a70c010b8e82c14199a17d125c95114e194a171d066185dac2f6609ab3bc98328c16c6429d04ee8789493261f2ebbc9c30042e3a0b050be89f64c151a0ccd25c9c2df410c209dd0ba082c8c69957d93a4c996a4abb27324337495b64e2c267b1d373c9e08c2ca617db0bd69db62b3270ca5051282fe2932716090bd6858742dda0c490fe89a9f4ced96e938b048584c147608c70453831245646161cad49c30043ffe0a312c7185eb42e460bcd0fc68574c15f209d50f10859d43f296493865282c743d460a2505fc8252c13660d6b0f7582b0c3bba0be2af89c2dacffea08d2a789c32949a067312ab89c2c741426081306098777457ee0bd305a15cc4e2e3a411330899444c2dca2801293c85c9c114e15dd0b8d82a6c2d7609c704ee8cec410320956a889d484ce4256113b4f18329282277a130b998a0042b6e08a73d8e82a6c2c6e53b93d415e84ea42615b70652832cce42757e3293c5484e2bba7ee338099a04c902677e30652856dc2b0a0c850fcb87d5cafc66858b409dbf8c194948138f8682f5ae0270ca52cf182a6c97c60bd727f19bf8e196615b6a7f1d1f8cefc767e32bf1c32e412ad67e3a42c856da8fc70ca535f196f8eb6721f96b5f1d4ee42b6d4be3860085c74193609bb04838271c13ba2d1b0afe822d411aa0b7d0ba0878842db159e3ac71830dad3c71fa533b15278e194a16f10bd2827c2c3c70ca50ac29138afdc70a0d0f0682f5c1802171d2e7182a6c1936090704e3827742bfa2d1b045a823542e821595061b5738e2d724f78b671c58248ac61612ba71c5ae4edfa5a82b271c23542e8144e39a2c966c445b158e38b048584c1476)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2d0b4f543eeb2162150b07dd798c16b217590400857c43be216a10ae087602cef70801058e87da472ee094eb5bdc284c3e060d530fda54dee194a5d7b0ac28a7ec176d5d7b92c38e5dc176d4d7b8eed878ec84d5557b858e8795460de4222bcbdc2564d5760a450f738335c2dae0a0f04778207c3c3e171f065282da42d7256bb243d8327c1966647ab53dc2c742f96082b0615826cc2f661fb30fd585dac3bd6085d18948330ac8f70b1d201585f2c555e082ab43dcebac3af5487ba83d8327ae0f715b50fa1541ee194a0b1d065998eec4de215850f59821cc13660c7306b587bac2cd60ac306618204c2e063d3ab1ddc329414ee0c452cdd83214175e65bb2addc24b43bdd65bba7a58ae04f37724cb1400566ee9d7609b30f5982cac3f566f430fd9830ac1a561f6b281d53aee1a160acb15a755aeee5860ca4b35dc24b4d8d64f4abd5dc328419da7222b55dc200414120ca5319d8354410ce0a57056b8275c3c6e1f370b5b878042e0209090b8492cec2ee2611305b485ae49a060ca5293c85c0c1586176b0bd9857ac2b6e15850409972e4f3554b3b8fcb835a4188a71aab19dd19acf5d616b92c9d574ee10020915068a898ac6b42496b0ecc82c842e71593b860085824194a0b69391d87d4411a20cd12b1d89bc4af960c653ecd558ee10ae663b862285fc417b6089b0ebd928eec18a0d56b91dc3294b7b60c6519c595f2c2fd61feb040d89bc413661db30bd985f2c3c560d6b0b95831aca0770801058e9274410ba1e550ec185f543e860d150ada925ac16424e8aadedc7e142e3a16132a8d95b6c15ba15c30be185e4c3b2e17ff06529b36c3dee092d34ed9c86ccbc169db865282e94f142176505189ebd283b7175b046d85c6c1536083b0bed95a2aadb70c010b049336c2bc21de104288236c153617db0bcb9b36c14ce092d27015b36ee2b60ca4a66dc58242c26495b0f96832b4131e0c5f0abf99d6a91b7092d050e85d1c118e0cc73fadc5c6c15361e9b058d85f6c19b634fab3adc5c74fb361f770496828c418121ddb05ed87f6c2e36089b0f4d85b1c2ff609870add87634171a1f3d04ee8d1c43f29495baa4d9456ae2b715852f355456e18020ca53ecd825dc2f6e0af731cd835942eca16b31400827dc2e4e1f27045399fac2e36089b054d85aec10f608270fbd8326c138e4e6b2dcd925ac3e820d150ba085f542caa17772fcd9c7accbc15f9b8b8e8d37c18b21e71046c82c143c320b6304ee56e6e18020d210ba09686c3f6d539b842185ce2c7370ca538f59d922fb370ca5058e8284c4de2166106b087acc2b660bb3043995f2c13661db30bd9831cc117215730be5878ac1ad617730b958206c2cd65eeb048a8775410ba1d8305a187c0c2f6a15b50449950ac17ea08ed0ac85526e2e3a177104969746c11ba0cdd062e8257418020ca50521877fc943665e10642875bc14620c090eed87f6c2e361e9b058d856ec3f8e0bfd04ec9bed43db15d1bb6359d46c6b166d18ba8dd2face4e5551ba4f582e7c2c2e591abc8dc27146d4d591ba5f5832fc2b7e1ebf290d96fac2eca16b3140085c9c2e3616bb043d8209c9cd609cf2d0dc30643c221638a50dd67ac1949721b845c856baa4370c012df58a0042e4e08a7055385c6c1536159b0bad8776c19361e3b0ba09406c103a7ab2a80dc30042c1209510f28876442b420c490b6485fc2afd708b9065759fae194a63cb05d291eaab7d70ca527419b46297d70c01065285c743dd2098f04278793c3cba175d3f0582a6c114e280128859b462b3d708b90f575a7ae15821e78a4f5d87ac16ed71eb845c821daa3d717032b38587ae194a26f1274195f2abdd717d5058e8795410ba170337d5827d416857aeb8b048584c1a8a0b450ba28279c3dae160f05778347c113e0b690b5c832942e3a0a9f30b585c142b0a0c850b3b85ebc17de092d0518830243bb60bdb0fed85c6c11361e9b0bbd85b1c3af61779047c822f4e4c61f591c67975ae14fa1e04b6b5c5c7414860819041c85a0c9cd60d3d243587aead2d717033141525ae10021f61165587602c2d70ca532f09f9ae11721e2eaf35c9bc4aa564baaa735c290cc4fa1682ab35c30643c221fd8a335c3294bf5608b9063282e94f0d5726b8b8d82a6c16365c6aa135c24b4ad157c6b915e85d6ab8d717db3c115b1ae500274230b935d1ae2c12161306a282d1413c9786ba01591eac3b5d686b854d829ea90d7089b0ebd94a52a0d708010504832c470517fab981487602bf57577120155beae1412170319608bb8411920c10a3d5d272c16397bab84e0830f2b7570c350f2a9ad2297570b1d0f5982ecc10e609b30bd9831cc1ad61eeb040d859ac102646cb042e5e6ae2c6e1f852789926ae3f9a0c36b8d5d3c4ca357092d061b586ae96560b1ca0d5c2824163a0a132855970ac136616f305658572c1ad60ac306618760c2f06085d0635859ac2f660c730ff98206c10e63c09044989bc43be215f10ba98853c66121688a855dfcace95a0b0328785fcae4de2622aaf95c3294de5708b90b9753cae163a552b2e15826cc2de617cb2e9589bc4965715b30439876cc18e6172b0b359d0aaba5708010ef8828d43b822058aa95c2c7414261f1d2b15826cc2f960d6b0f758304c10461ddd0bee82d0c146a17831dfb89bc2ac571eb31378988ac10560c2b0bd987ecc2ed61deb2b89588ae10020a353ed8830d2b8570b1d059587eace8574e8b042e550ae163a1eb30ad9821cc13661db30639878ac2e56166b29e5500ae10020b1d051a830d4122a0d15296555f2ea1e21f03050982ecccd5a53710bd98560cb69153cba7459cc2ac7970b1d050985f2c10565c3104d985ecc3f5617eb0bb59e72e158617030f818db7a939717cb0415830ac136617b30fd987eac2fd6176b0ef58204ce59646cb858e8284c137a0aa32c1482d0ae5975713042e54b2e12aa1e551ce050b2e10020a09065287ffc19020a810b40833842dc21ee1054487e9c3cce16e70af38345c2e2e0c9704cb98c2cee954f4bbb7e9ba8aee97) (ReplayFast.packedGroup 6 0x6b4904fb5795e125a162d25935395e162209510bad87d6c2e36089b0b8385fec110e16b50b8e831b416224d2715595715ebb8e7d97322b946ac3f2d5457849682fbac8af5857042b824b4146d5857a7cb85dfc13ee16b906229815e3c1a47f8a02bdde5c163a087315548ff2a9f2f1e0d32f05de5e163a1eb30439826cc18e60d6b0f75859ac10260c1318fb8777440517d97aadd829dabb2f0a0906528284c2ee271170b2287914128a0ae7066b8203c3ede161f058f8344c2dde5e97864f832cc163a1e0d3b8b9d25c13661eb30fd59f25c10ba622b1a2c830acd34e22d8be4bc2c743e3a1e55353d830d2e92f08010b2585f2c1ad608eb0f75828d4186a57c706618304c68b2389904fa877d4c3561d80bb8bc2c742ec2166106b089bc43d6615b305d99b71c13661db30bd982b2c1ad61eeb176785dcc2c56246b05618304c9d420ab50eee986aae22f0801058e9485c3ed21657060787a3c2f1e0c4f05279685acc2f0ca504a7832cccef55a1786528253c196616b91cbb5485e163a0a1339f387674173a08970b9b822743d3a0913058985f7c2bfe0ca506599258c61860d6b05b585dac13661db30bd987acc15d60ceb04f9857ac4de208131aa18304ae7cf7de70f4b90b2c3c1a17e6bef3c2c748dce1f9d055b820fc17fe65e78652832ccacda28a90f7582fac4ab209b3063987acc17e61df31e04857c4a0d60c7f0fe6826fa8dcf0ca538d385a7c17ae1eef0eef87f7c187e0b0f0beb87a7c147e0cb30b5c9a39c3dbe09df0fe69b49c2bbd68e78400830042c12161304ef87f34175a15df38339b09c165e25091eb587e14b4ce66673cd385c6c2d7617470f0e85aa418920c3b044d8356c3ef60d4705c8857b4f3fa0d210ed0856843c6632ab046c82c1419822501063785af415622c891ed75999e162215c50b188b062b4cf16090f2885d6c19b6171b0f4d820ec1a7609470b93857ec198e1e1d2c3383124f3fa3d22ac33c58243d520ca917295c19e12220b951db9825442eb6171b0b8385ad29f4f0c010b048584c1636083b069d85c9cf34e174106248594c14e22660a1d3c211c188e171b054d8236ceb4f1e5104a89969e12220b113cd3c300466de1608b4d3c7ecc3bba391ab8d3c3294e54e166106b09da9ce94e08012f9387602ed4f080104c0856dcc2266aa724d5858dad54f1e0d21e39f80ae54f0ca53a539b29c3b7e1fcd2e53d1f1c2cfd6ca78652832cce78d74a7856f832cc3c1a7afaa253c3294142616650b6288292914f17bd0fcc5c29e194a0a651e048eb2cba4d7f2784869e5eabe4f1eb305d9821cc136617b30639835ac1036166b0f069021a964f47c7045f5cc9e2dca28013e3585942864f0861045a5f49e781260faae93c583484456d278b069ea0a9a4f0855059e823d2aa4f6a2716175949e16223190a293c5c742c260cdd0b018780c196e1fdf0f5f8b0bc3c5a0a9505d687c1c110e171b044d82c6c3eb61e0728a35a89e110e4a27923083472e44f1fab0635826cc2f6616f30ff98b162d84f2b8305975309e2c120d1d13cc85d1c198e171b0f4d820ec19b670278f28825443b223d88a013c5d044082175aafe3c5bcc2f965d2aa7e3c5c9c2e36382eabe3c783412aa0c34a3e3c78342caa5771061a5af1ea0d615f0a5e3c5a8c50dd73c7a1e38204c3c1a6b8aa1e3c783451bd7dc7845c85ababb8f1e0d21655b71e3d6a090d21659e5eaab8f0a0906528308c158a1f03046987ab489c971c785838566c3b7561c78b048584c3e5a08ad049b8263c197e0c45246d59b1e1802171d0f748fb0ab58f0ce514008db8c10123cef0b9358b1e2c121613051d8231c42421f2d045683072a98f0b1d050987bac2bd609b30bd987eac2fd6176b3ce58330a818f0c010b8e832d4dec608b4a7a3c58242c261f2d0556832fc1a3a0a950ba387d1c2e36089b0b638221c76362c2eaea3c30042c121ddb0bed85c6c1536083b046d825443ca2494785888244448015147859a830045eb67e478f289791e17421740b723c58242c2662470f96822b4948e4187050e833949f0d4a478f72823949f0e0c1cb123d711c11ca658710905711e2e3a798733c3833942bfa1dfd25b15111e1ad20c4504045611e3bb61fdb0b8d87a6c163616c706839301aff0f1609048e832a452354f87aa7d8231aef0f08a72ac355e1e9de61740b3c3da41cdc0e28010b938229c2e360a9b0b038271ca80d4387859a8581c120e171b054d85c9cab0f280137fd5961e10767d07051d5e61edc0e4286acc3c7fcca90e30e0a4c3c584c2c1e098f0f2796392830f16090b0987cb4115a098f0abf82dfc3c7e161d068685d1c118e171b054d82c6c2d8e4c86a143dcc1cdff67363054d9321e120e4c06ba43c7fcca90f2c711e975921e2cf61e7b04bd85c6c15361e9b0eed828ec2d367ab2a043ca17ca6e17f07865c8233abe0f1fff065c82f3a9e0f1fff1e978b72c2dfe470784fb82cb4147d5b07856f879dc2dfa70fab983c5b945002172704539f41e2e360a9b0b039e3ea9a0f0bad054a83474196a38b304635e41e15da16ed35455a41e1a1a736337fd9b81c153609072a035f81e175a0a950ac65b81e19363679054d828ec114e6ce315885e81e14260d6b0bb5826cc2f6617eb0af5957f2840f0a951d8d9bf62b80f178529da5b01e108a7ab2a603c5c74c3ea5407860085c74196a08b50b4a87a54900f64e304ee5c01e196a08b504ca9d9b2800f0bf3190b826cc402d6ffb851d8231c114e5a8b158859feef7f60cb906675efeed3f61e7739fd824b43b3d73fbbefd85a7c15be16fd36fd5f7ee3e1a710b3a815b7eecd164f4aa6fdc284c1656172b04d9876cc1ad61feb2c7d5a7ee194a42fb0b4f99bec19660adea0fdc58243ffe0b6d0676858743f923142ab7dc34a42fe966fba57d82b7cf5f70ca50ac285bf490454afb8ee682b7ae5f7161304638229c4e7542fb84ea87c343b3e2f2f2a7d9638ae9f730c12a7dc2a6cc9f709073c7d513ee1086092ebc7ddce2c7d8d58fb866190764158548fb8f568234ae1f7))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159b0ac285d6c3bb61e3b0ebb9406c6a4564ef865283214f1df0ca50b97822e4dfed48ef8fd39fc9c106d50ef860085824194a171d0f5a99b3c2e0a0ba50fd285a94bb8e466f06a082d043ea208d10668832dc136e16b90edb85614190a0857046b9413c3bb60bdb0fed85c6c11361e9b0bbd85b1c3af615bb27378fbac13b94e6f8b8e87864484609d8b337da1ec13b1466f8b048584c9b5e0b450ba28279c2c1e0aef0ec483294153e15850642859dc2f5e16b92a2b8300457020a9b05ad8236c3ca20b910ed09db3c2c0a2ec3222353ebe2e3a0b1b0f8d8266c2e36089b0acd85aec2af61f7b0ae39b6bc13ba0a592eb587b62db5f5d770b8e536bef55e1f370f0f832943bfe0985064287abc3c1a57711d448210c1ad609b304458262c17160a2b055a9c2bcd46268b6bd57d02bc2d6e171f065285ffc130a0c850ad787834aaee3a89042195dc4a95f0d6b04d98222c13160b8b051582ad4e15f49892857c79542bb225e0a057c3294b25e16e5055985accb65e0be7062f85b7c190a4ecead97c30042c1216133a978594c9a5e15e10ef09cc9aba5f0ca504c29098a9a5f48f73e7b5d4be194a0b170bbf85614c38e1f76ac97c3294dc5e0b17062f978bc3eee15850bbf5f8bee4c609d8af17c5ae4c38d6e2f860085824ab9e1771221787904128215e10ef082f842d7216510bad87d6c11b6171b044d82a6c2d8e0c7b04dd9bb3a885f0ca53ae7832149d9e602f052b8283cb39d602fba71858b4125a1e0d0b5c91ef49b9e0baf39e78b68c48c61e511ce582a4457a573cf860082e042f620c59272b8858c3b2220e2a6e7c30dcd55175cf8b5c8e27aab9f49cf0fcb829dc14ce59cf8f0685ae4d55149cf8652856142d7217970f068327c2b6e6d18b767de46c2ecd4ecf91a5821baed9f0c010ad087942cd9f5dc7060085824809e7e8f06a887d4411a20cd105c485e242dae0cb704db9a33c19ca28010b9385c6c2af64a3ab467c32943b6e0cb33aa783294ae9e474f042b9bfdc117208652b4755d3ef69e085723a7d813c57857b4f8652859844de215b305d9821cc80ae1db30bd9831cc1172086535275d53e194a4c4f0b5c926dc1172086506ab85c4412a208db054d85f6ca09e08570b3089bc42b660bb30439876cc2f660c733527c5dcc2e56162b0b3582ad414120b1d0f06954aca11d4c4f865285ae4c6ae08b9043295a3c1aae08570b888970ca09f0c450bf85813e2e220d56a027c30042c121e4104a0857843bc20be1043387b9c2d2e1d970b5c859442eb61f5b0b8d8226c2d8e0c7b0bb385c74c31e09dd0b5e8783411ce0ca5045c95dc4d16e4f970bcb5863e19060a19061c5fa3e194a700f0f9c822e41a5e688eab47c200414120b1d0f06954acbf8e09b305b9828ac16561fab055a821749e567b6d0f2a834a4186a15910615832845795688f85fb832bc3d5e5f0ea847c21749e567b6d069485642be1f1e2f0ad790e9c9f8e4637140082d3cf61f16090b8e8584c2e220951219b85d6c3eb608db0b8d8226c1536083b05dd85c1c2d8e093b063d8221c137616b53107821b418da0bad3671877642ca60c490f929283c7762566b04ee82d9468e14a0fbcd393e9c60b6172cb107c30042c1216130bba8787411ea0a830b2987bb418920bc50be4858843d1a4e56b807d3fdc3c6e081f065285dfc19666ff7a7cb98d5a9fef0a0905099e7dc148a16450f228251419ae0a0f04778787c2e3e0d1326fb85b94dbef7cf71400537de8bee0a773ecb83114e9c545f7af4b83292f3ef71770b99833942dca0ab30b59983dcddee0ad727cb82a7addef0c010b8e923dca5ee7cf7040a8285413ae0b5f066f935dc2dbd52f7b87b9e3dc9f2e1dfebe7bc58242e4e0aa71c2185c6c2b36175b0f1d9c09af1ef70f7140093e5c2ffd48f784279261ae1ef1f370b5b8a002c1ef16132abb8295c15ae09d70f9b85adc2b6e16530b9382a9c2e36159b0bad8776c3c763843280d9cf1c3f2d5d778f0c8871c13b14d778f069e2a2eaef17a10f2c555de3c1a577121e3830d43caa68b735a4876bae2ef71b724db9a9dc15ae160f0577832942d720a9f06599015c4de216770622960dad4ef5c7705af8337cca4e2eb10b5c8954412a15c778b8e9e1dc19ba16b9231b83474175a1ebebc3bc30042e3a5db73ddb85ba43dd21e4f0f2e85d74ef0e0a9b04dd85f1c148616b905fe82b62f76f53b70b5c918dc1a3a0bad0adf54ede2d724c2705d693e5c3b7d5db784008282414ae16b70f0085c04121217090f0687e14e62549b7aecb9715ae36f59370adb97cdc153e7f373b5b96adc109e5d56bb5bc7834aee20c350f2a9a2dc1a5d5ab78f0695dc48f8e0c350f2a9a2dc2d721dff12d7918dc123a0d1d043685ffc2c2616530576822bad16f0b1d04218d3848a92622b169d8ce2afe6f162d2e5357cde163a5d3719c585fac103609b30bd985f2c17660c6b0f06830d4c4565670b19bc2f143fb1433784a88f10c984d5d378f0695dc4186a1e5522a4827d43bea41ab04fb564de194a0cb3311b948dcfc6e5e3739e3825dafc6f5d973cab578de9c6e73c70bdb538de2d724637068e82eb4e46d46378ba38331c2e361e9b066d9d69ae46f73c705bb548dee78e1676b11bc5dc4a06e545705f782eb41a3a0ac70acd877ec2d720c453a35560dee8d616fb04fd9fd6c2bf550378b8e8584c93ae08dd066e8580c3c067bb50f5f99f5e175a0d1d0ba387d1c118e0cc70b8d8226c15361e9b041d8221c2fb60cdb05ba823d484d60b95058887d94f34e1e50a4ebd135c125a0bad068e85d1c3e8e08c70b8d8226c1536083b04438261c184e17db356bd4b5cbaae0c45213554b5e1802171d040a828542c2a165d05ba85dd42b1a171110d85135e2d72795705cf9755c1802171d05218ad0415360c9b0bed826ec2f8e6d57052e8357417fa0c45222387b6413b20c090bd09ac2ac6af1e0d21e39f25cd6915d578f2799b1adaaf4c270622831b4b50555579c6782762caaf42cb04868205af2af5e57063387e5c3c1a43c72bb8830d43caa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1595240360606194a0a130b3282d4c112659f536396ba0610020a09065282c74108608250b328576475860b39049c87604132215990b448217419921f490b8185c5414e9b28185048329414260aa50b12878942d1248fb04496f20614120ca5050982f8d69020aa50b1287894e9fdb481858e8eb0c914e0938f240d2c2c13b1a48184dd8271c7d8e773f25856e2062c120ca5051d827ec118e08a704f28f41c118a0c490b3287f242dda0d250ee99cbebfe030ce52bff6fc06104a23c0ef80c2b0c704217030f819e5739e0316090bd685c8c2c3a0af90b768a363ce031eb30439826cc18e60d6b0b3594bfbb6030ce53af966c0619ca28010b938229c154e171b054d8566c9af59301864d9e6eca3fda301ba3f85ccc19ca16e5140082acc2d661727045382a9c2e360a9b0acd8776c2d760c9b0f1dbc404141aaa0124c3ba403b20316c9100f664062c1a1f3ef480dcc1d520360df6480df3dd1203160d0f6f7c4074202164f046f9837c99be083ed080c20041412d60106448295c13ae17370f0085c041212170927897d80618320a192f7e758078c021f8f06af9837cf27dc6018652a28041172aa0175009117c165dea0194e595ffb54030c01490085c7314030c010b8e99ffd84029201840a83054c1be57bee100d261cd80e9c01306f95ffc2aed9c01e6009837caffe0a3ee600c32942b0a4057233f8ea1c800e7d276c0089bc4c3c64fb122549f2e3b00357ff146f8204c18265cb9680087b7c2e1a7cf6e800da5ac84464dfb06b582dac13661db305c582eac12561dab39ef55ffe3e1a7306b3ffc283c11de60df229f56ffe161e6c070abb52ffe5b5e6d7eb9ffc567c1a1a4386b1ffc2fcc181643b304d9831cc1ad60a1b1ccf557fe2e16164b1a9d517fe58420b032f89567fe10860d38b4ffc2eb489662df7068e547fe2c120b1b148d8d9e42e360ca9398e53bfe2fd6081b04d985ecc15160bb324bf56bfe194a08430b1282ce2e5ff0d0d2e2354bfe595e0b1cb17fc2824194a0a130b3283094144a74ff8b448224c3d5a45fca27fc77cc18e60beb0409999fc182570ff8400830043e320c590b9c85d043d225fb2a7bfc2c3c1a1a1f0eabbfc7acc1766087329b8826cc2f660c7306b593dc2a6ff09a9062458dfe194a1585233f87bc2baff54fb36bfc27ec118e2b11048e858242c2650fb10a8834cc4d0d497f86359fafae2ff773f2063545fe18020c9b04dd8241c138e738b0ba09dcfc864e16d8b33fc568c501d467f8b79877cc4c9e09b3063982fac1826250f15fb509fe1802171d040a83054166a1e9eba3fd837ce0fe0b0f0b5c93de4153609bb0fc28a72ae0ff407f04eb9237c17ad407f860085c74b1be41bf040a83054af7f708b0f4f85ae469657bbf8b0482cd4696616070f038241c1a0e1f65055c85c6c11360a9b0f4d820ec2e4e165b046d8231c56221fdb048e830241392304aa0dfc7e14e67d7ebfbbd982c72bd7f0c01219b94b7c984d76bf860085c749ef20a9b064d826ec120e09c73b9f94afe196a08b5365f87884197a4806b65fc3004a17e0ad9043085d02c97f5d270b068dabc1ad64e750609826ccd13d50bf8b8e9dcfc196a08b5056c876549e7f0b7d04ee5dcfec3ea171cab9fc3474123a17ad17195ecfe3e861703042e8566466c1733f86529b37cd27e08b9266f82cbaba7f0d6b0bb5826cc2f661fab0b458b0aa8a7f4cdf0b775e4fe99be17deac9fc5f7414e9693f86529337c2dde17df051f832cc12b216b93c1f9e37c165e09df221f87b7cba4e6d270b06835ac16d6696b2a63937ec13661db3060982e2c1756092b0ed594f7a887f0bad26135e0fe141a170d0f6f9b49cd2d654c726fd9088c13be0c1306b582dac13661db305c582eac12561dab276f855dce7bf0b2f29efc2004194a1fff15c18210c83be71df195582c843e4208a1114085ce4101a162506765c77e100216c10460829d283bf0a1306a9947f4ab422f18a76fc5dc4edfa6142ab6fc35ac2ed609b30bd987acc3f56168b2f318b0aaa5bf0c6d0aba824445d627e47059a5b37ee9be4cdf8f869437ae9bf0ca5051f856142d7278dfb939855dab1bf08df041f9237e3e1a1f85286fc5ae4e9f560df858e8284c3ffe09d5222f85b0c3d8615970f5b8593c3e3e08df0ebf827fc19fe0b690b5c9f57a86bf170d3bc35f57ed4be170522af9957c2dee092d04df5957ed2be0ca4a2afc3294e2be495f34afc561417fd495fb93985bdae2bf0ca5140085c9c114e0aa705ff85c6c1536159b0ac28776c19361e3b360385bdad4bf545f065282ffc19663d28b12fc582413ca3d07062485bb413514c5f8b8685c44866d545f86529917e117209aea22fc329414261fff294f85ff43e260897054b85cdc116e1f8f048f8357c12fe1eff0fbf82da4fb8e5b9f8b5783294a73e739f8659857faa73f30c306b5826cc3d6617cf055c9167a9b3f0ca50b5287a14110a719ea2cfc57fcc33e0c45394f97a7c5001719f849c8eb0c3f31619f8652833dc2b0a3aceaf4fc5c9c114e0ca70b8d82a6c3d3616bb043d8271c3f761dd93c8d5ca7e3c1a7648a94fc7ffcac3e1717069b8307c881a0ca50fff85bfc1966789ea24fc7ffc8d49789fb48f85dc4e13d689f8ad187a8c57ed709f84ac9bc7cc23d609f860085c743c3216192bc35bc7e194a1fff0f0695dc4dfee16a506429547c127e5d2706b5826cc1116098b05c587eac155e5d3b285785f52aa3f1fff0f5a82abc751208432a575a47e194a1fff047b85614dfed611f8f0695dc4878e5baaaf0fc596413b96e1f8b04859a410d20c48ab0fc329416d25def050685c348596797b24778567c2e7e1fd70f87857bc167e1e3f04f78305cd7de17331400820743e7e1727045382a9c2e360a9b0acd8776c3c766f2b06529bfdc2b0a0c850ebb9701c14dd6bef865287cfc19665f2b37fb85c142d727648aef7d43bc91de65573f938567c2e7e1fd70f87857bc167e1e3f04f78305c3f0a16b9065287cfc196664ef053783294be566057140085c9c114e0aa73c7785c6c1536) (ReplayFast.packedGroup 6 0x157b054aa9f831fc31f5b044d85b6c3af609873f03a9f86126208f8e3f0c30042c120b816ef087a5412220b3504a885d6c2e36083b04038761c189260750f6a68f861802177d065a830843c42226eeef0c290d6cc21f5b044d831ec184e16832d0d830bbabc30c010b048581c3c0e09070b8d8226c1536083b04c38591c11b608c706248794412a279a70b548308412221fc1050e85e341ad9bee18600858243d120a4955708581c120e171b054d8256c3b0e0947046d8231c3ca2095105c882e843b920ccd45d06ab8618020a090652b63842e8294e1667082544162215af0b9f858341172084366c085a242c4a548ae670c7d6c113609870adf858c5bf4194e1860085df4116a0ba104308794449321ed8ec70c584412a2175b0fad85c6c11361707063d875ec184ebf6177b068386196a1e2104ec603862b2a1fad0ac66fd8618da1e950b5a8edcbdec30a430b41823e418020a215bb0c58e4185dd7618b048329456820a9b04dd82dec11f61ffb04838561c2f0e1f850bff832cc2b0ab0614a30b45843d123fef6fd0a35842c220951066d87a6c198e0d1d05e4823e31ac30c010ba0b15843ca2095105d082c4491e9c5618bad8336c2e361e9b04a38331c123a0d1d063683154166ab1618faa857b3a2c3d6610adf645862c12175b0fad8336c2e36089b0f4d820ec2c8e0cc70624824741a3a16ed57d06d98668360c2eeb30c3004fc0e173f41308794412a2da610acaafe83b4c30c010b0485d04f34e1da10ec885c6c1a0a08d906248afac14b60bd90648609862c12175b066d85c6c3d36083b066383124123a16ed053fbbe84da4d94618600858242b9a0a7f0adf82334199a1f550b7685d042b2a178d1ff787f047b81b061860085df520c30cb5045a87b6413b208610f1085d037f431fc10bc677e863f5a295ecfd0c5734da4defa1b90d832935f430c0105c087b55ef432643059a87a541ad997a18622afa842eca16e54ad0af68577430c0979d08e3ec2eb6171b041d9b01b174315ed050e7ce862c120b1b064d85c6c1536175b051d87945b2020950ded0c58243bb617db0b8d82a6c11b61e5104a89db3c3e5232e2cad0c20243bb60bdb0bed85c6c11360a9b058d8596c3af608db2ea3825443ef208f9294a858642fa20c90d0d0c3004196a08b506109791b7d439ea10b5c9b8833d438aa17d508302535420c090b5c8582471f63fef066d831243d360ca911077ea862fb6baa1854d85ae456819aa1841d85c6c2eb616b91c7d62a86163622e13fc36ca86ba4e160d1b57b9c041ad60b6b0bb587dad9b02464b3bde826cc3b6617b30fd9833cc3c16088b042587eac12d617eb048d824ac3cd60ceb0b458272c2d721f855850622863ffe0c45047b6c286194a8e210b32be485a442df21043b87ffc1ad20aaeef90c5824194a171d05098584dac4208ad065687ddc177ec3212cfa8224cc216096f043882024836a1ddb065182d8c2e360be32ffa85b1c198a09dd0aee8248b86430b1d050987ffc7fce0b5305f18773c194641b50438825bc2b46085d0aee82f3413aac421040cb1f03f2430801050483294163a0a133693b288411261f030b6282d4c3ea6168905f187db413460c4d0b94821742d221d810b8a9eeac14e98e218ad4b4884195ed621f510821db2c430a09058e8338cbfea16490f2482524966617032c9f7a8863ffe8a210557728862d4655b2c510e8c054082da4136fd748862d9a6d2737fba0885844331c31057608863ffe0bdf055f820b42f7d9c21858e8760c2f0659f5042e8afdc3e0615dd048a830f42bd2c7c0e210c5aec137615bb0b8d82a6c3d360b1b041d8231c3fb608090604bbf04d80e16090b0987ffc3e5a08ad0f3f8777c3e1a0a1cf7e0c27543d9ab7c105df9e08c197db7c18fff91be42f7e61bd4d809b7eb8f8333b12aab61f061aca1765067285b94500216b36d20a19042e4e1f2704538329c154e171b044d82a6c3d36159b0bad8776c2d76087b041382cec193609c70fdd878ed3e8217ed6b6087765fd8185c185048284c2d12094958e08784c3e0608d306719aecc57edb1c1858e8284c11267a070f519e6cc14465bb2ff60cda9c3f6dbec185048329414267b0b0b4485b14198a08930f519e6cbad830a090b04832943b9a844152208273417fe15ff0b86939ac3e7e577f3853b3604ba4e26f106b582dac2ed61f6b04d9876cc2f661fb306798262c17161fab0495827cc139688c1786085dbc3bb21daf0b1285a2414920c490b38828bc13521791051c623076182f0c1d740876bb61830a090ed78210c58c21e9104c88a214136216890b6882bc33e837cf70f288254415221fe16ea0829dc3aeeac410b7b833dc13ee3a8966c0937ec10861ecd06b582dac13661db304c582e2c175617eb0495a8d0658c2c34185048329414261fff48a07750614120ca5050987ffc3b9aa44104e682ffc2bfe1f3f0ed78ea259b024dfb0421835ac16d609b30ed98262c17160bab0bf5824ac58c291418b12878942d120893067687ab43e06080d0aea829d3dc830a0d5b2085b9450021e0d64806d9063c1a16b90b0687b7c887e8c4130de61907b48215b70ee687e5bb483db014d80986f3d4830b1d2e93835ac2ed609b30bd98222c3f56168b3f5f82d642eb2e841042c8217412aaec41848a87f5358835ac7043b73106ba7e3a88c620c584c4b5e463726138247410da2e32d220c327c3b9a16eec220f61043b9a09cd0b3f76106147e15cd0aef7a10610020b1d0ede87ef43d3253712e1887f5417821d80d020eb60417fe15ff064fb7e037f0308250ffc77e07fe0272ff0f9f858342b6e16b90652876bc117234e118709749c1ad60b6b0fb5826cc3b661fb304c582e2c3f56092b04e5a0e04e14eae8161c0a8e06170a176ee1c0c7c34bafd8381954f929cbfb030a130449907ec3fd61db30bd56b6063e1a8d80e6c0d8ffc14258d81dac083114a1bdb5818b04a660415360a3b04638229c500258e3048e9e41cecc59981860085c741936090704e39dcfc818e08b5065a9d98c132a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ff062e825742b269e70c8b8c7ad4175a96b0d0b8c58242c3a16ed04a6831243fa21d8ccf38c32943bfe0cb30b7eac6c4167e797b2a6387b3410fe0c010b048290c188a41db373ca6b443bb60bdb0bed87f6c2e36089b054d87a6c10760d3b045d833ec3b0e0d2705cd824ec2ff6098704fd8231c2b761fc705fea3ec43f5a0c4905d885bb500e2091d0b5c827643db2a5b1483882aa4164a5d0372d88796320e309a941d885e447f3279a6c038c30041aca16e50ff6826a412a279a70410827631f63160942d8835942eca16e56dd887944143a16a906248ca7c3f9ddbb18bf6a0ec418020ca504ec87b654b621f8d56d885864190a1741062c875bb076316090fe8830c48df20c493cd3826a35b630c010fe182f8c2c320ca30ba087ec5cb6308610566696c618021e210fca616c62c12161d0b5c85bb418921fd10ae2827942f9222cf04526c6c7fd62ffd1067285b942e1a6e792ea3a6b43fd63a031043f6fac62bca15e70f0782bbc18be0b5f0fcf85b7c2dfa1ecd518065ac78162177d7d58a84c42dfa17fefd58c30042c128ab10af085f85266216fd0bcb62ac62e3a161351588337410a60c537fe868ac61802171d5a5882054182a0aef062fa32c43d3e16fd0b6f632c61a1a3ccb069a6d2c7716284b152589061c3bbda4b1f29887bbd386184b1858793dfc9a0db8b18b7e8aa7c1a9e177f0b86834742e8e08c70b8d82a6c107617db054f909ab816316090b09b6cc4115a1e8f04c78217c18be157f05bf82efc2c3a08c7054d8241d76621ddf306f87b342efdbb31868693d1bb6630c010b04bf4c42bc217e104b38779c122ec3314998c7f9c152a0d0d1d4870cc6c1be1ecd0bcb7f4c7d2620c0f0b07833bc15de0d1f044f87fbdca621eef306f87b34153de5318686834742e8e08c70b8d82a6c2d8e090721037a4c61802171d4518ae8c54262ee31040a83055c26373ff0f4f684c62e3a16130ae182f0c187e7e070686b5443dc630c010b8ea70c43f020a410bae82c3c9efe0a95158882a6c140e1ed53ddf6e8c62e3a16130b018780c3fbe0d0d2a93628c62e3a09d5491883375ffa19231c11885da43c1e0a4f4e18608c7a86215e5048787d7d3863170d21af82a6c984e17db0fb29a7fc1811d431f81885c3486be0d1d054d85d1c3e8e17db0ac385c6c1136083b04438309cd5adf0318b6187bfc14fea0310bff780c62e1a0d1cd018c7b34ac3dc031844b87a5c8595ffd18b8e8584c11ba16030f0185c34cfadcfd1ad3c858231fa331430b0e7df46194a08255f60859932fa3170d462079f46194a0a130f5282894ab8e0892dde8c773488bddbd18b8e8584c2d8615c30ee182f0c2f860b9304cb85adc149e171f0faf87bfc14ba0d5d05498264de5a20c3f4768ae7442d722b410bff82a6c2dfa17db306f87734888e1ef6dce8c300419ca16e50bff85bf4c1be1dcd0f6687bdc14fe15bf0404906d483b61ddb0b768794412a2171b0ec38cb8c17420cccc768c5ae57b4217ff0b7e9837c3b9a1ecd0f7b829fc2b7eead10672a6b46dcf27822f568cad0415360c9b06229e08be5a316094bd087bddea220d315948b23442c0e09070b8d82a6c12b6083b046d8231d29a2d5e1062485b947a3594d18600858243d12e8d10ad09db3c18a216e50ee483473d1a332e305c88314391a316095b28a75443d12b3510b5c830042c120a4315a082a6c193615db0ba0825c42c2209510bad87d6c19b6171b044d87a6c2e0e0c7b06138331c123a0d1d5fb08353417921683059a878856ec1b351860082e042d722b411ff782a6c19361ffb0ac3b7e851ac19d518b04b95443e520ca9048e8331c3d360cdb0b5c87943caa30c010b048312410760c3b051d85c6c11360a9b052d85d6c148e174704ed8326c123a0d1d572882e043f4215a13b6782cd418a20ab95a886b946180209710ba083535ef41b6518b04832942e660d650bb2833942dca17ff0ac2b91442e36175b05fd87a1c2e8e1e5104a89db3c3e52398b0600858243b921611058885b24143a17416fd087c6c18aa089b059a8276c1a9a0970f228c30042c120b1b0f6d820ec11760bbb0bbd85c1c3b0ee3910624829257f2217411971825443eb6089b04c3a03842b7dbf9186008329414861fa10bd09db3c3c0a1f5b05b7855c41136174d063d8221c184e0bed0b5abbe842b5e1dd904128210d2722173f05888eacc445d93918b069522bc72308010504858243f921e890f94832a43ca21f5b046d8336c11360a9b0f4d875ec110e09870b238309c13760cc7050ea7a441a420a710638829fc16de15cd12ed913fc3dd609b30f5982fcc3b023c090b4485b443de19e91860085d05e522d6910eb8878143eb21f78eb48c290c2e9a16710f1a85ad5352209110fba94a543d059a918600835b42f1a0a210f2c82363e523a0e106006ca46180216090bbebc2442eca0ce50b72a32443d121f296af08794529c2a3e1201363247f1221607048385c6c1536095b046d87944ed9e0b90fc48c300529c2a3e10ba082c6de742171b0abd823e3e1230c010b04a1c443d12c711045a87e855e22171b0bad85d1c1a3a1dc953886bc463db632e304b883534123a0cc70f4d8336d4e2316b904a871c4775420906c388eec442d72d5e0dd88c30042c120cb5045a87e850622171b0ba38247419520d4d0624825c45d320c3ac188c30042c120b1b041d8201c2e820c4948b0830844461f5118b5ca54436a231575064875446944e0986ca88f284416361f1b064d85c6c11360a9b0bad8581c2e8e1f7b060382e1c14762b410f28825442e660d650672824142ffe0b6f1a6fab8441a220c2ed708c5824194a0c490ad7876442d5208b904668287414fe1ed50ae682cd4116a15750bbe992fc2e7dca11860085824194ad7610b99835942eca0ce50bff856157dc2d5e163f085d0529c2a0110b9fb20442eb6171b041d834ec2ef679a70624824141352efa10b7682dbc14fe15cd325f720463ca209513cd385c6c14b6157b294a8324340230c0147f087944f34e0ba10b8d82cd415b6) (ReplayFast.packedGroup 6 0xb1d0b8e8584c3e3a15dd048a87f5414aa09550ec087e643e82d72947948277414b2a0a9058d87c6c1936171b044d82a6c2d76157b0ba38769c14760cd94b048594c3b8acf00d054c30042e82c7c10f3885aec2e361f9b0630876bc1522539ac794c5b1c2e3616bb63e075ca610320a2ecb94c200418020b1d5fc4a84a42d8e1ec704e38571c2e36089b054d8566c2eb616bb05c3828ec1336d2290f8e857742e06091563e087f542bd20a5504aa876043e82ae490ba09749c16d6176b0ed985ecc2ce6092b0ed5879ac13e6d149057885f041a621fe1612482144719e748ad094c2004163af3c90f8d8326c11360a9b05c3828eda4521f1d0b81824543faa0a5504aa876053c92ae492e9382dac2ed61db30bd9824ac3b561e6b04f9b452415e1d229865282c7508521f3304598ce2dfb0217eb0ff58206c13661db30bd9835ac2e560c6b042ea50a63caa1d833db69c1ec3fa98429840082824194a0b1d66c09749c9bf6557b06b582dac3ed61fd504d9876cc3f660d15046587eac2fd60ceb0f0d8272c3b02085d76648760c3ee2ebc90b44a542416921e230b3298bfc3f8acec95940ae203d7931fc90b48a55c416da7222f9e4c200414120ca5058e8284d4e921d8104aa87f54122aecc94b64b3604ba4e4dfb06b582dac3ed609b30ed987ecc3f5617eb0479833ac3c3609cb042e8760d839216890ee885a44e44608ed05948224c158a1664e0e4c2824194a0b490f68859943c46cec95940876bb9d930a130f81856d4a3fa0c3305fa65b26194a0b1d0f99822cc671617eb0ff58206c13661db30bd9878ac2b560d6b0b95831ad1e12085d0ecd8760c2e361f43041d856d5fb020bf4f664c2004194a0b1d0fffbc3243e66338b0bf587fac103609b30ed985ecc2de6172b0bd5831ac15e2085d05989eaebe1930801058e8284cba4e4dfb06b585dac136617b30fd5825ac13e6085d05788760c194216a104588203410fa17d33a7c69d2610020c010b8e828043e820d150ba087f5414aa1e554724857742e0609dd0b2cab924ba4e0d6b05b585dac13661db30bd9859cc12561dab0f35827cda2920af10698a59243b0e1f870b8d87a6c2d760c5b63e0831842bd20a910be0876bc1022e008e8a4c200414261fff0f6085b442b820a75061e8354c3b599e49869887dc52c91ae49865287ffdb4918e49858e82174aaf623ab063565926194a171d0fff857742e0609dd6124b69261166338b0bf5826cc3c5615ab06b587d0c13ea32c1043a820443b59c249850482c759b025d2715af835ac16d61f6b04d9876cc3f660cf30575859cc12561e1b04e5a21242d1209b1040885f0414ea1fdd066498bfb10930a090b09878242e62176f0b3182d8cbfea0acd0f298b8cb7f130c01050485c742e8e1f4704638331c2e36089b054d87a6c16361f9b04038761c2d8e0b9b0bfd8261c13769c8966c09749c9bf60d6b05b585dac13661db30bd98262c17161fab04b5859cc12561e6b04f9b3a243e820d150ba087f5414aa557b0aee85c0d8f8209dd0fca857a4855a1e7d061e87f0dbd120af10be0834c410220c6160c4c5a242bb20a912d7f876bbbd130801056887b045f561f8ce744c200418020b1d0b8e876041a4209550ba087f543c2a0915042e85af43b0609dd0b6a8246411b21f19043e8328d85120af10568bf42385130801069883284159a0b6d04066722610020ca5058e87ffc3e6608b319c585fac3fd6081b04d9876cc2f6616f30f15856ac1ad6172b0bd5831ad1e120af17f848760416620ca104aa833b4e446cc08ff84c2c741a2a1fd50f2a821742e065fc50fa163c2610020b1d0fff82b4536121d810f6085b441a2a1dad0fea947ac14e99b09860082c742e3a0d2104aa85d043faa1e15048a821742d7a09dd048cbf4261242bd098f08828bbba130ca52e97a68259212d608e684e9fc43f2d8d0986528210c2bb299090ba76542614120d6b0bb5826cc2f660bf304f9ba4242d1199098412824e3d2131ed105786a42615725858e484c2d642eb208b319c5ba1054212a6090509684262fd61feb040d826cc3b6617b305458322c18d6175905ac8d0adf8120858eb04f3105d4819609857685c9455a1a609a77f8ce2cea160892fd04c59ac18e64d0b391366826151609b30bf58ce2c151620df0b456c8276ae2da4151806482616d24cdef104c2ac44e35a209d020a8c0384130c9b5240608262dfabbd0fe04c2004163a09a10f4c87f54107a085ce604fb10410b98c09840082a845b55b4098fef83434167d9409fb0085c73c8130c2f294a855ec3af6171b044d82c6c10760bdb36036a0261802171d040a8305418be0b5f709864026e60e5d7ef004c282417e6098b05c5ab3c42d11bff18bc1b7fc62eda0a32cff8c58243f520a69062473fc67d827576c7f8c7ffc19fe34e1055775fc6163a0a13060182ad34fe3fbf163f8f00c42dfa0b96fdf8c5824194a16134fb8829141a8a0b450fa282b5c181e091f068f87c7c3d260a9f065985bf4188addf1d2f8b03c42bde797b0f6687fbc6e96b5f184fd9f1b415360c3122ae697c62dca561f0f6687fbd99e21eb566c0937ecba4e0d6b05b5826cc3b66098b05c582eac3f5617eb0495879aca846171b058d87e6c2d8e782305ed85f6c3fb6089b054d87a6c18f60c27046d856ec9cd69c215978825443ca21fe10548a8d043c5db2f18467b4bc61802171d2b35820e414721741050c85e443f6209dd0b2c9e8b359e315d92d7f733c62bde0bad0b869236c16dab8f1058d85c6c2eb609510b888233b71e378230bed878bc15363a8904218236c1ad61e5104d982a4414560b2b33de703c6175a91717018afdc62e8e726b046367dc7b2e29b015ab885bf42bfe094f5bb8c2c74188a16b95ab885df42dfa0afd047e8327c17fe085d0435831ac3b6617b30bc58562c9c060ca50eed87f6c2e361e9b058d85b1c2b761ed97240876bc3e32176f0421afc036ae30c450b5c9c9cb2ae31609051d8231d1fa1c5718bd6877b492ea1e6504d4765c62e3a16130bfe85e3c3c3e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xefd90ba09dcfc160e1da10acd876ec3db18039856d855ec3c4e09310451823e3dfb30b1b0b639301b9fb31f853a358fc44c9f5b7d9860085c7567b216e90f748795dd7b21ee5047282b945b5e62c6f5ecdde1c153609bb0b5c87e1411b1b3d9860085825e3b20c410ac482da42d729dd90b63893cc3d8d9dd9bb9fa57642c0e09070b8d82a6c12b6d5d9846d8b2cb2bb3171d065a822d42d2a09dd05be87e143db209bb054d8236c5622157504a87c76616d25c46d8ecdf3dc50025ebec8ecc5bcc41be09f2d0ecc2b94c48dc1d98b0997c958411fed99f639dcfce4c5ded986228961b3db3171d064d85f6c137608fb04e38d48d75b2e4810bd88316414fa33b1154c85fc375b3171d064d826ec138e352372408277418b22f80d96cc5bf529b20b2d0b6778b66194a16a30f12b7fc305b30c0136bfa4c04153617db055d826ec138e4447060487b65c902cff0ca6ce48242d9de4d98652b1fc511b21f39045c93c342dfaa3010ee687cbccd760876c46cf0365a1b21dbed86cc5ae494e5d0d98b7ea8c043b9ab20905bb70366194a0a13644ca9fc59a1209f70633829dc19ee16f7065985bf4aefea3010b86875dc12b216b966c0937ec8c965d2706b582dac3ed609b30ed987ecc19e6088b04c582e2c109608cb05d587eac12d617eb0495879ac3c3609cb7bcc82a6c1476173b04fd8231c114e81590b52856943dc615e368ac8224cb3ea429d0ee982db4e5f5d1598b098794c3e0616535fcc8234b02b30ca5422c831ddb4b21ea5043b8210c14261613532c8224c3ca616530b92a7e634cb31dd3397d82db4ecea15d95a4076966141216090652a09642cca08c504f282c941892087705248210dcd321688c12cc5824194a0a130fe28279571023d070f1283124112641fb51f487c0c1522b28139118afdb08b398596c2cbdf4410edd8598421821db30b30ca5058e8584c3d4a1da56fcc8760c2f0659f5042e8afdc3ca645ff0b29afe662d5a70f4efccfbe6410ed9f9995b782793df330a0942e0830a460325afefbccc2824194a0c9b04dd879ec16f608fb050385e1c138e9c216ccca8e6418eee4990f5287695654285c10f04830a5c011a399865282c742e3a16f97240b86643d4ab2a1387f823642bd2093d04ee85af410ba1703048a830f410462bf70ee9a5883b3331ee354cc820643f6da999858eb1f0411b215dd0f8c82174aaf6087cf0ccc58258d32f6990624820ec2c76171b0f4d821ec3f761dd93c8d87edbed330a09052485a2410eee699865285894f615c69984008300414120ca50fff87f242dda1671059285a25393209a905488764410ee17412253878943e820ced20858760339330c010f9d97ccc2b360d630bd382b34160a2ad133fc79266194a34df0adc831ddefa2b2a1055298bfc3f8652950fdb722662ee2b9690bbe82bf42dfa15b7064f857fc172e0bff16e587eac10d60c6b0b35826cc3b6617b3063985bcc15961e2b0ad5823ac2c36090b0bc58332c2e5617ab0ff98562c103608731e048ce2c4de20801060085c342d721f3f41f4876041a420955740cae46415360c9b04dd8271c2e821ed904ecb92043e320c194684876bb72330a09051d85cec13f608c70453a58642ede08b10578af8643f9216890f6882d243c4662fedf0cc28242c120ca54ab88312416da0a490b4485a44184a1728cb0cc28242c1216f9560c82bc42be292194ab88312416da0a491e8385a2413ca16910fe285ca324330a090fe482c9547d216895c4082a441a92084361a09129b5833080105048582416620ca10b4482924189216ed05929cbed71021dd30421907ec1019e819860085824194a08850bb7a2fa42e8216190f18827642d761ebb04dd85c6c11360a9b041d8761c2c4e17270ad3824ec118efbe94ab88312465c61ded383e7efa6148616ed0b3882c94e5f60d632b118ba2b17d30b1b0b8d85aec3db209d9052c9827b47d316ed0b38b73a307d31f41068ab37a41636171b0b5db5ca413b1cde9860085d05c3d216c70f638271c2e36089b054d85aec2df61747059d828ec114e1ed90f8c876842f42625f0ed787f14d681e1e98652ae3a519d20a9b051d85cec118e08a74574822142edee4810f38b5ca42d761ebb0b8d8226c3af69ae91e8387eb59e026bf8cd74c5824189279a70b768b56315d30a090b04b6da415e20d314e7485a2414920c490b7687645b9d3c5710b0e673a614121629049497f1410198ce98b8e826ec3db209d97240876bc3e32165904ee828651a11b8e98400828243d8216d10b4487f257ed20a9b04dd87b65c9021daf0f8c85dbc108609912bbc6fda62c1216130fff828ec118e08a704d3a55c418920aed1e838594c3ca617232ccc876b41a060a74edb4c28242c120a5505ea9c89c2be20ad10b68834c42d121fc910a785cc4118a176f7240831642d761ebb04dd85c6c11360a9b0fcd820ec127695710630831243bda17910be46e5a78062a3010ee6a91042b6e15ff05ffbc5a610020a09058e85c343e7e57cb385395dc44de2dd090b5cb5ea42e4e1f27045385c6c11360a9b0ecd85d6c2d760c0705c38326c138ef06966c09749c1ad60b6b04d9876cc13160b8b0fd5859cc12561dab0f35b11a410ba15dd0b81824558f821fd50af4825543b02d1490be087f841022c1890428711a6100216bd0f2a8760c3faa0d150ec0b41a41a42609f046c7c1a6194a1fa54e44741a6194a5d2726fd835ac2ed609b30bd982e2c3f56096b04f9b3a242d4a08850bb79c3fc3b5dd7a9840083004194a0b1d0509a5ca43f4a16a50ad282214150a0cf166c09749c9bf6176f06b582dac13661db3044582e2c3f5617eb06758786dc552085d2abd8788c2d7a1d830fea878541a2a1d810690b5aa42e821e3158d487c0c2f6a0bb50ada8224ca36669a2d8d4e86a41536179b5e848fe6343530a090b048284c147608c775e485a2414920c490b7685874e5f616ad3a2c75aa6141216090f8d8326c11360a9b060382e1c1476ebc90b6a85a2414920c490b76859c4e5f60d63056678aa61002) (ReplayFast.packedGroup 6 0xa301062287b3453967e0b0b47aea14191dc9458473ac82410edf145ce228319c3dee0a67053b82bdc2f6e085704bba9c1546022c6f05bb878342d72b6450fc2b2be36c8b0c0106b285d9419ca2801140685c9c3e4e08a70b8d8226c153616bb0fbd8326c138e87c12fcd85d042c321e31057c87c8d8f81fc458b8685ae4dbee8c40ce22c30042c12d8454fc287d4411a20cd1331d751162c261ddb0bed8d8842e360a9b057685c9c4f3dd8458600858242bc21de153828585c2d720c4504289780c11b5e0458b0985d6c19b6171b0f4d85c9c198e573ecfc2e4e15170a8f850f06b00c31f0be78505af82e7c188a16b9123779e163c1a561f0b66830042e3a0c4555c287ba4109e2e10d5c2e9fc43d7ed0d8c5c2c5c7415ba16dd5382b6f43270b171d0b098283577f28d85056e85b742b8617c376c2d587c2d9a0c45720463617230abe8506728a004103a17270553a8c042e36159b0f668776c3c76c985363582e7b930bb1854fb8b3f442d1db185b0de8323db60191858b8e8237419ba561f0b66a9fc43d7dbe85860085c75950a16e90f74879742eba561f0b6687b342d1e0c8f062285ae411b27e0b5d42c56ec15361e9b051d87f6d9fa1ca85860085c75ce0a0815060a858542c82165d05ae9837c2d9abeb105cf831142d72cf056c42820ec18760a3b0b8d8226c15361ddb065d9f82c101208710f2c762161486cfd10eed82f6c3fb6171b044d87a6c11761d8704c3856ec3f8e0bfd0f6c8796410e20ccd0fa6877b542e1cf058ba38231c2e360a9b041d85f6d9fa1e705e382a9c162d9a561ee382e9fc5a1b187058bf3855dc3fbe17d7058787a7c187e1eef0ff3835a42d72f1057c8283394500217270f938229c154e171b044d82a6c2b36175b0eed8356c19361e3b2dff820743ca2501b1f5d82e43f20b0c454c8285b34dbf59905e110a8c03d20b0ca504c2832153c0a0c6ef882c2835420a16cd6d2083114e4e5a105d4808a0042d9e890121d3918dcf61d9e058b048584dc40a1f2d045687a3c10be097f0ebf85dfd140a1ddf0b7eb28143eee0d692b0f85b34edb29ed8e502c7734ac3d8a05e10482a6c118e1f0d05b487873c40ba67952bcaefe5780a0b696e026f016129e90f8ee02c2c75880a1d9d05ce85e742e6e17df410485bf419ee5b9f0b6693d2b880b0801065282c75800a1f690474833a4189e0d0f0b7ea40142b0a1dcd330b64016176e4f4b0b6694deb800b0b1d0509a1fe42dfad7f90fce87b0cfabe16cd0ee6826fd4fe216f6ebfcf6fe58ff21e7710a08333b8ff31dcd3d7d61fe6107e169f6dfc6efe78fe217e6edfcf2be417aeebf9ef7c85c343dbe1609065285b3c138a081910a0babe4165e2c670abb85df4b30e08430ac28f76cba4e09df06b582dac13661db304458262c171617eb0f0d8576579021fc368fc82a6c2f760a7b04fd877644881d1f986008326c13760b7b046c82be418b21e310ba077be6194a16cf04e282064428215770ac2babe42efaaaf911999b5fc13ca0a9b1e53826ec16f63fef2c967abe7daf2eb78d57cc5b34e7cdcaf98b7ea0824ac3e16cd0f66b43659a12a7f11637b9364dafe0a9b462095dfc8c961d772e93b36049bf60d6b05b587dac13661db30fd9833cc13160b8b042582eac3f56096b0bf5824ac3cd61e1b04e5bde6321f315b7056f82e5c17fe15ff051f82da52af2bb792b0f85b34139a8441446c876fc4b5e8c410f9f95dfcaee270a71378b5ea376f3177d76bc828bdd6f309c5040c82794164af3798b048276458ce16bb0f5d831242e36089b068882eec18f61dd9319b7b5e62df609fb0b8d82a6c163616c704ddb92032af309f710a0828bb4af30ca5065987e9414ca15b7056f82e5c17fe15ff04a7828fc671617eb040d826cc2f6617cb05d9831ac5b960b692b0f85b3561b226f104e6a110511b21dbf6b3cc96bd188297290f9f699e784120a9b046d828ec13f61e4705a38231c114e21217a3c629e62c12161304e28206413cac1d9059287764189208390fec85b2537720ad3057c9dcfcc472157afa3cc58242c26b7b90ae287714189216530f76be1e63e1a92090f288764412a21e1d0f16828b4e3fac339769c855d43e36099b0b8d8226c2b3616bb0b038301c2b8e773f0b9a87b6414b21ed4dbdcc582413cac1d905928312414da1f0d490487874145a79fccddcc58242c2608190fec820e42d920ad3057c855ec3af6171b044d82c6c3d7622cededce14e4167dddb9840c8271413b226eb041c736e614760a9b610485dbb6b731fff50dc823dc2d7289b94450946b4e2fe1607068385c6c3d36083b0fed917e313730b1b0b8d8776d1142080979d08302343731fff0b069749caefe70a766c0835ac16d61f6b055f826cc3b661fb304c582e2c3f56092b04e585ae43f0a171d327d82a6c11b60a3b0f2882a4559720b1b04cd85c6c2b3616bb0b038571cee7e09d9045a832d4197a766cd65cc30043ffe0aaf5740855bda17216c70b8d8581d31720b350faa85d0468360bcecc5cc30042c1215950ba08764418920a497004742e6ee7ee48138e39031b41731f852f83a7ce4c9f60a9b051d9b87b3e7364fb054d8236d8672ed3904cd85c6c2b3616bb0b038571d8e73171d3b9f832d4116a1ed90b4a93cfbd673bba104046ace6781215cd05f9826cc3dd60c13040985a8c134630f6e19cc236c14760c010b0487944928e4fbcf69cc7944cb4e4fbce69cc5825aa720849649c6d4e62efaa208ea9cf94e415ca6e46f29cf14e4830e5c46e29cc5b94dc8d85398fff823fc16d216b92293664e6143a1ee5060e6a4e743b25c46e49ce84e43bae0aef5404909fc3dca38b33163684e62c1216135bec83514168a17450f6b8583c13121d890f498764c16d216b92c23b3f6419ca64fb054d82d6c11b60b47046393ef43ca20911541c85c6c2d76157b0b038789d38720bad054a82874166ab16105c8670e73072167706048202471f676cf36d78266c9f5e08a30acd9cab43ef215c7304f9dcfc7a5598398bb89b6bd0071a839860082c6c2d8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa998ce4ac5ae5192aa30143e0ba253192b177d744a833945002172704538329c2e360a9b0f4d85aec138ea89504ec7a2563f0ae2e4d44ae5024145dc8958600b8c542e39f0958f8685ae5a12b0c01598a85c73c12b0c01065285c742e661f3319c585fac3fd6081b04d9876cc2f6617cb06b585cac2f560bb30635877fc2ffe16df548a82da5062a177d16e5828fc2d721f0d598acc30415360c9b718ac26ec120e09c7295f60c574602d515051f85ae543ca2a9f04e6a11044de29e157e2287cfbaa2b1f0d0b5ca879461820a9b064d8241d63b21f3f51c0ba0543b5da915850682da42d721e0d051f93de415360c9b0483ac76532018115854d8326c137609074830678561002bc15058e6b8561802171d0fff87ba43b1e084f0f27aa855f429a615d90a8353d5d4ae9e4fd0ac353d5d4a0b0f0f8687e156429aa1586a7aba94161e1e2d06476c85616d22e10e90ac5c742c260a430569834f42d0582158beb85ae543c9bc15da0a8760c3c86085d048a87f5412aaae490ec06d05614120b1d0fff87d0c2e06085d0f2aa50a43faa0ced0ada95bebd02b08434cf26a05612a21e5111679c71d4341b0158fff855bcc97e64870adca1f9414620bcd06048768c3bb60bdb0fed82f8c2e36089b0f4d87f0c2d8e1d7b3b9f9c98c19f187e58fff82afbf7cb1ddb0fed85c6c3d360b1b0b63856ecee7ee480f9f2c25443ca2c3e5060482025e74238fae1f2c776c3fb6171b0f4d82c6c2d8e0d073b9fa86839bcb3c0948f2637963ffe0bdf575285bfbabcb16090f9382a9c1136159b059d878eca6fdb9e58bc58562c58c199e5bd9f82c73d3cb1f0d05876a79610021681575285f9be3cb080104c0aba9417ad91e58ae69af1c3be1a1e5cf728243c1a9eaea5058787c3497fd9ee58400a5b942b021e0f04a7aba9524120d0eeb72d63ec142596e58652b8695634ae2e50baf82b7c2d3e0cb30b7e8329525ca46c363fc8333c121a4c5f04cf64b976ae21e76f172c329594ca0cb3575285f7c2fce0bd7041f85bbca1160b2f527285614d9bee9050abb85df53d49a4e584ac832941426084379b2855dd6ae2b2d90bbe8f4bc98be3d6f416c87eac10d60c6b0f6f8283413661db30bd9835ac2f160d1b0ac58206c118615d90f818224c3c4ae2d91c3d82ce42bbe1f19054887b6410a216bb068885c6c95467082f9b2c32941426fe650bbe8f4bc3f56086b0635826cc3b6617b30565835ac2f161ff30ac58206c781291650f6f8583411860d030f8185b3c2bb208930f128e1ec2cca1f19046287b642d76c2a50f5d645962e1a435f219b82a6c12223c3aff32e8c05e34a577f1870a11041986430b06b582dac3ed609b30ed987ecc13160b8b0fd5824ac1396ea654be887b7bd4cbae8175fc831bb94cb0b970adb857fc17fe0c9f051f878349e1abc6504fbaddc43b7dbc658bb8ab69410020a0906528284de74a08fd057e827f45b961fab0435831ac2cd61daf04d9876cc2f660c73053985c2c15960d6b064585e2c3fe6158b040d821cc781226f14dd299204108608c30f818576411264d9f0f128599481163ac3066287d2416921d8105f4834542f819ba5b6bf82a6c193609bb19f7828bbe74ba30104e6a110511b21dbf12d7a3104aee2577f0f9f89bc4e14edd096bd46b696194a1fa505328ce2c2fd6081b04d985ecc2f960bb3063589bc45b96a30104e6a11043b7e1e0d78b4b59e3e34bee4151806c6962bca1e9f575285b7bc34b09d54904830042e3a0815060a9c22c69659ea58506a0b63dd4b094f5752c27553949cea58504a9a942d121731057885bcc8d1691d8d352c302d9b020c73050d8ce2b754b08010504be8242be2173104589feab154b1fab0635826cc2f660d6b040d8ce2cba4dc2a58b8d8226c10320bbb063daa423394b0801065282c743ffe0cb30b7eb3c942ed208e906748259c2cae080f06078783c3d1e158f0bc78313c149e0b690652b7b64176e15850ee685ae42bee677b0bb2833945002172704538e19c194dcf25850987ffdc64a16c30b8987a5c2b2e0ab70f5b8593c3e3e08df0ebf827fc19fe8b254a9285bdb164b0ca50ac287734cbce0b69518078c963ffec5250bfe8225c152e08b70fc78247c1abe097f0f7f87dfdaa4a8209067b754962ee2952586b49837c2d9ab208e292c58243ffe82096a62a3315d98a89250bc4a9314166d89258b048584c3ffea4250f96822b414a60b1704c78317c3cfe157f05bf85a4c1ad260df0b6687b34177e0cbf4e1285ae4188abf71246d858742eca4e030eed82f6c3fb6171b044d87a6c16361f9b05dd85b1c18f60c270add939ac3bb2d2f10ee7670962e1a0a1d0ba38231c2e360a9b058d85f6cf0461f6530e3690963ffea4c5047f82bfc2e2e1f170ec78287c2cbe60df04b485b343d9a17bf055f85ae4188a6e7920eda6b44a35a1ddb05ed85f6c2e36089b054d87e6c10760d3b049d8321c3c1a440d0400858243ffe0aaf47f89661df58a1eb523258ea2410860d6b04d9833cc10960a2b059587eac12d617eb055ab57142eca1e653b7e831241762a9c4eae2c58250b8a0c490fe8859b4fb9985c58400858243f921e8905d8a3b15538bb1c505489e69cff6617f4d8e2c3004163a171d0428826a412220b6d0ba082fd4f6da0a55042e831842bba5e1ec762c32943ffe1fc506b282c9492ea156f0f29832156381fac58fff8290c127edf0106b582dac13661db304c582e2c16560bab0bf5824ac111a08430f288254415221fe151a07b3163ffe08f70fbba9313198b1fff040fa9314183dd4c58fff878dc1a6ea4c5c38282da42c12161353a2829141a8a0b450fa285b9c13ce0ad70f6b8583c15de0d1f044f87a4c2ceea7053f8382fbcac3e1ecd0ff7832952e8a0ce50f069f9adbbe197458622ad7c4e8d5a745865285c742c26f1450f9c822e49436e345056e85b742b8617c30ecb826dddb0a1ef6f1a2c34bd4e0a175766a2ab515da8a561f6d20ad5c3da8b0c6746a26b51619c28d44e6a2c799d1a8b0c010b8eb25143dd20d670f2e85d742f6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82305e79127c10321fd90ff0829d4159216d1044a6f7d67a5e1fab04d982b2c1ad685f5046287ffc155e1dd904218230c179e0d031bc3617d6194a0a130fff85994155e08430f129222b93eb16f960fa627d62fd6081b04d985ecc1ad60c6b1e979749b83eb08010652ac3d4118a0aa5767a826cc3d660bf304458262c1716084b0fd58246c3d723d2f146f9749c16d61f6b0ed987ecc11e6092b06758272d5d0281813d0382f8c2d8a15a313eb85e6414021f210ee8b3a93d9eb1fff06b59749c2efa0bcf040c8fb1c13b20a9b0b5d87aec2f760a7b051385c6c1136167b0ebd856e4a52ad2152c2c6c3d6194a1fff7fba826cc15961665041282abbfeeb1fff0f5982fcc13160b8b0fd58f4bcba4e0b6b0fb5876cc3f66092b04e5aba04155d87758fff87c3419fdbb758b04b0825f7ca0a9b051da7fc44c658b75c1baae9d43bbdb375bb9fb2254196a1f6528bf8765497c58375debaae9d43dddbd75dd3a82da5f2ea0ce50b728a0042e4e08a7065385c6c15361e9b0b5d821ec138e9e74fcbac7e1532e9b9758bbebf6d3b2ebba7574ba665d66796a1e4f4bac2da42d728974e4bac271dc9018975986082a6c137609c7673a8339450021727065385c6c3d36087b4f3ac7eec3bb2791b0b67739d63f0a8214c73ac7e8d7fe1f675860085c743ffe0815060a82bbc18be165f7d3ac2da4af7dba75f83ab29d43e1acbb50f5aa29d394ebffb5453ac7e1564e9f275848fb3ed364eb92090b048584c1a8a17450fa2826243b121e9305b487c342d7264fb054d8796c16b608db053d8289c3ca2e87504a8711d6196aa81510208581b70eb09dd0f6c82df41169e875860082e4417026d6b06487c1d62c1216130f96822b416d21f0d45daaded41439ffb58686aa4e37f6b08e50572953ed4f69efb58f8f875fdd869cfb5865282da4e73efb94dbdac5d1cc472773ecbdac32941966e094d3dac7b94c58dc7b58b8e82c6c1336171b0acd8581c2b8e7006d5daf9f45ada9cbb5e69c857bb176b1f0d0b5cb4ed3676b1e2d065f74ed732721747046385c6c15360b1b644a7f6d61412ac350b66b82d43dfa3d2f0fbe833f42b9a09e30b7187eac10d60c6b0535826cc3b6617b30fd985bcc2c960acb0b0d8322c1a96172b0bd587fcc10360a4b1e04ac2d5d56a0d31045885cc45b5616895d5a98bfd4d6a0b6945eaaa025f72a0b2ed35ac5c7411ba0b3f5a04a14e3756b0ca50552833147cd5eab5840083295456a0aa505fc87fe4d21617990f9082bc3456b080105048329414261fff0b3282894184a0893067685a25c96a1ed105789a7acabfde4b58400828243d724b390bcca30243e4209a1057885d2411a60d430b2182033616b0ca5041285ae50169e0b58bff85b7c3bfecf94c05ac200414120ca50b8e8284c2c263d2f067e857342dc61fab0435831ac14d6166b04d9876cc2f661fb30639829cc2e160acb0ae5878ac2f160d4b068d87fcc2b16081b0525821cc2cca08c5471a87ae43bf231e104cc834c411e217310fb8876042d1216c50fa483324894e0be904498dd642f820a330f0a87c542dea15f5063a8340c16d2ce35048187f3c3fbe1f0d040c832d410723c610f03738d717aada34c71ac2824194a0a131bc083314112637590b448576414660d29059c768d614120ca50509834c42e621689052485b14894e08931bac82a4414661f8505b6a87941acad5e514007b0d63f0a9208d61ac2da410020a090652abb543b5e3d2f067e87eac10d60c6b0535859ac13661db30bd987ecc18e616f3050582b2c11d61eeb0b0d8352c2e5617ab0ff9858ac10360a4b04398f0251baa08b10b98876042d1287d50b32b5b542d8aab54c3eac329414260aa5051287be46bee089306a985f8b17ab171d0b0982b742b861dc305e185f0c14ba0d5d05498264c2b7e0a7f061f87f343e1af510c6eac200414120ca5050987ffc2be21ef10660876043e420b21776a82a94144a0c25044985a243da217490f5c92ce43b4608e306768234cc5fe0d430b21b5fc43fe9eed5eb6a8b4ab5dab0ca50412a4d5505aafcd56b6ac2824194a0a131e9787eac10d60c6b04d9876cc2f6616f3056587bac1a961ff3040d859946f020cc504498d4bc2d1182d5d26abe353f9ab17ff0b6f877fc147e38af4bca6b3567a5e086b0535876cc3f660d4b052587ae566a9a4d5840d85ecc18d68354fc6ac200414120ca57eaa8f4bc19fa1fab0435831ac14d6166b04d9876cc2f661fb3063985bcc159608eb0f7585e2c1a961ff30ac58292c10e616650f5caad542d8a15d90b44899ac2e6209990f789260c2be1ab5585098224c12461ea30bf16cd5615621da318f064d56194a1da505d492a2d06ab3d2f7eaac5ffc2dbe1dff051f8e2bd1f29ad558b0485dbd4702c209054d8236c147609fb0f2382d1c118e08a70f28825445002f1550f4485724593ec1d8f8aac582418920b250b54be1e413c9a155e6dcb0824153608db04fd8791c168e08c70453bd1e39cab0a3f05b4b19546716081b0bd9831ac5b96561ee32ac32941426445f04fe8b72c11fa16b90fd5821ac18d6166b04d9876cc2f660c730b79835ac1916178b068d87fcc2b16081b0439876bda0aa090d04218230c3e0615d904498789470f63ac30fcca215413ee162d0b3f96acdbfe188559e0489bc55f2a0ca4e82ac7cfc2e1a0ca53e7b8a004753e3c09137887e1576f2176f57cac22157549cf9585b4a3e56194a8b954bca83195cf299795f04ab9e57572a170532d9bfc0543c9fb958f8685ae52412d0950b82ad4e3572ba2090bbebc253172b0a3f2786b82542d721e0d0652ba65461820a9b064d85e6c2fb609bb050385e1c138e9c950b8285e9594ca28012d639f3dc13ee1f3f0442b1a542ede177d72407a657c12a0ca50b8687cfd392a17050bd285ae594ca28010b9387c9c114e0ca70b8d8226c15361e9b0ecd85aec180e0b87064d8271d8d2a177d3f1771a56194a63cb2be5a2a95460252ff6d20835ac13ee09b31378827350882088504b582bad88d216630ed78210dae52) (ReplayFast.packedGroup 6 0xca50659aba948cfe405745d6a5eb4187e9d2ccbd6c5c75f75a0add7aa6878b42b7dfbadf216a6eb3775b086f05c289a2b375b83750f1682da417decf2cc5d6c7ffc15fe0a1f0b2fa37942d72e5ad6c66afab43f5609b306b587bac102682210fff8768cb972156f0fc282835e359e5ad8b5cb63357d5a81ad06b585dac136617b30af58304c10264bc741107c6b784120a9b0fff85eec14f688ad0eecb22b3035b8221559ca7ab37d5b08e56f56f0834dc3d9ead858e87ffd755a17eb04d9823ac3dd60c13040989cbc63ee09230eee9c2542e85baad840087ffd7e5a1eeb04d982fcc1296cde57e5682e142ade0ab10ed198dfcd3062f9efe56c32943ffec4ad054d826ec138ec2093b9f855bc3db20ab10ed187c657f020aaee256c7ffc2f760a7b0557877645cc20a0d4456b22b68d4ab0acc456c7ffd8672ff2cd856c7ffc1636099b0b8d8566c2d7615c73c967fcb6ba4e093edf96c284c1826081318fb8811b5e5b1697551673cb6194a0cb30ac2b1cb36e5b28016b96c229df81a0ca6f396f08245e22db2ce396ce8bc2d72c32d3693858fbb65bc209054d8236c13f61e4705a3bd1e3e65b09c5040c8fb1c1536cb4d154d8abab865b09cf4196c5c44eef209c5040c8f5233a5b0ca52b0f87a7c3fbe1ddf058785f9cc116952dc1bab64b4141a170d0f6fa9a94af96982cec96c5b35925a161f2b0f85bbb925b0ca56896822e4c1be0b2ee896d837c17ae1e9f0f7782c3c2fbe17e75d1685dc416d20ca5672a832cc2b0a16b923739015c5002c9013e7b82cbc61c2982d0f6f6e8b6194ace550659a9313d45b0a9f672a6a8b618021fff0f20825043e2e0a970acba70b42d9afc2d04ea9587bf85b1fe75e16c78b42c2ddc2dd61687f9b385bac2d41e687f9b585baea50bcb730b7885a0be70eeb82d7c19be1e9f7216fd9d43c5a0b9ee216e60b43c6e1f3705eb981e5ea99982d8b04bd734a98e802d0bc4832dc2faea02d042bb80b6165af54cd016fd5353b9a1db6c016e3f343fce1fdf061f8777c147e8b754ee6a93131f9bedcd71e6b2f350f9a157f05bfa9f363eee0b2d45ba61f378442fbcde7a6bd53415ee0d690f8687e15a699cbcd8b0487e242d2eb3cd8ecb8299c165ab94cf1e6c58253b9ac5cd7ee660f363b2eb94cfee6c2da43f0a16b96b66677362d9aaeccf6e6c5e5c2efe0a9f05b4bf353eb9b0ca50659876dc2f2e0a3f1c57be7338b9b1f890b4bbd533f39bcf4d7866a5ed3b39b1fff0ec78597c2dfe0ca50659aba951bca54c77f6685615299a16cd3f01a0883fd9b1fff047ba53343ffeeecd869682afb5d9b0ca50ac28204c4dee5cb9169775b362c2694cd76668214c18a69ccd0fef87c35c16a1eaf6f80835ac16d61f6b04d9876cc3f66088b04c582e2c3f5617eb04958786c1396a4ccce66eba95a499eccdfa66ab33616fe8b754666eba942efdf4cdfc66aba94153ed24cca66e379413aad8ccd266eba959e9a88cd6c667e33716eaf54d061f763363ffe08ff057f879fd729a0bdec466f4335e19b157f05bfa2dd3a19b0ca50b8e8584db7a2d9750b018240da69a3c090ac295b7dae9a1ebee7a6c7ffc143e0d1f044fa2dd3ae9b08435740875bc3f9e15d95e4087f0c138a081946a6827141032d1f8e5a6c30042c1208db051d8dfbba69b0af70b5c87f3dd6721ddb0bed85c6c153608db04a88794468360d113cd363536d0d60838faa6c584c3ffeb94d0fc98765c136e0aff0f8682da5b7a1b94d8fffaec35029a0a45057387b9c2dae080f0fb78307c194abfb5064f832cdf729814d8fffbb9342b2e1eb777da833fbdc9b0b1d0fffa9934173a179d044b82a5c116ef2750fbf69936194a1fff7126832cd549a09e70f6ba2dd4143daa4da83e876dc129e0b97056fb49362f2e15b7705a78936194a16b96626822e4881a08e70f1782da42eae1f85480473136180216097826857843bc217810fc2ae135711a0a9b046d82943709b0a510bad8236c2e360a9b0b63bfc355119f04d8fffb9c35c91a0d37059b8563c143e0a5f4b8682a6c11b60a3b0fc287ffc2dfea0b90fff824fd4f1a08f74ff8bcf934f1b0ca50ac29b87c3ca20a9171c6ace342efa1fff055fa36359d1a156ed9c6c7ffd6b729fa10bdf78e3678120bf30ff98302c136617b30639835ac18d60a1b1e97b5c331b1b1fff614685efc2b9a6d27067e8f4bc3f56086b0635829ac2cd609b30ed985ecc3f660c730b7982b2c2b961e2b047587bac2c360aab0ff98206c1156087366f2832357519ce8d8b8eaa05588ea0b1b04cd826542e36159b0b5d8581c2b8eb874dd46c200415621da355da87bc43c9a17e30b26aad5419821ef5044a82bd4d6f5c28d865287ffd6b72c7b51e97aa05410d60c6b0557855bc3b6617b304218209573c9e48d86008582516ea0c410ac4ba233711b09bb04838271d8e71e88d85b4b8233511b773f0b8e87fec120e3ec7065a832f418a9e08d851b87e15fe1a0a9b5b867fc362e3a09bb04838271cee7e08b5065a87b64132a4f3edb86c2d6dabb1d70d8b06b5b932e1b0c9b438679c363ffe1fa745ba85c5b0e1b090704e3acdd3761b1fff0506aac343e1a0b36d586c32943ffed30d045c87c34155dd30d8fffa8c343e1a0c1ed186c32943ffe87750f8687dfc2e2e1f17069b8563c143e0a5f0b7f82c341966093f44faba4342e0a15850642823dc2ade16b95dba7a4363b721fff4506823dc12d208450fff85ae576ea156f0557832941086082567068f4bc51be77bd580a7383614261fab0435829ac13661db30fd9835ac15e60d4b068d8292c118658290bc187a8d1cea45b2c506c5ae43f0ac20d370fa7034781274873853708361476163b7e06c2a6c3d3609c77f6c67036142616130fff825642d721f8564fa855bd84120a9b051d85eec14f609fb0453af7d54d4a5d2705b587dac3b661fb30b058772c12561dab0f0d8272c155e1dd90421b9fd411261dd30b2987714179e1613040ca29e419a60838f3fac32943e06bbf5055285b14a915bbf5865287ffc2cca162559408948483be))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b3040d8ce2c2dbed24d05b485b358ca9afddf8f2856db9fbb08010504a8f7413020b510ba88275c3c02170105eba3d7537bae02d0fcb66f7612b2f3dd04d987eac7a5e15b6f9eec79cc2de6e3dd0b66a2dd3c7bb08e124f168f76194adddd0af285b7c1966f61ceeeef13742efafadd0b4fa0dd42d9af9dd0bb8832954bba0cb3751669777d45a0ca50ac2b2fb3f3bb0ca50abb835a4147e4f070659831143f5609b306b585ae55dba2801040e85c9c114e171b054d85aec193633ef0b676bb7765b209c5040c8c1ede6f20b2f054d8acec2f760a7b0506af9b3f5bb9cdd41ba878b4145a0b2d7736a0b75943a0b690f86b0b7540bab9750b5cab55385bb17055e6e60b76194a0cb30edf6f377943ab97551c067376194af54d0b6682cb4b60e0adf0ac2832cc16d216b90fc2adbb389bb8f5d0b4f82b7c194a0cb3572ebb9b3d1bb0ca50b4f82b7c1966975d572e832142e0a09850f3b87ebc1ad2af5d0b728a004114e0a9b4f6c6bd762d721e0d6e0263d774ebafb5cfbaec5dfc1966925cebaec32cd9439975d8652832cde139a75d8b0487e2412ceaf2cfdaec32951aba0cb30edba8d74129e60df0b66941f42b6e0b97054f85dfdc169a35d8fff85bfc129e0b970eff856dd5aba38af70366b577f39a0cdf483663576194a1fff54ae8354413ae1e37069b87cddd2ba0bd70f86b80b4b7c69d9cf4aeeba942b6da95d8600858243ffe8e5d05a085e243f4e1657059b832dd7cbafe5dd752876db7cbb17d770168215c3b6eae5d865285615e1398e5d8b8e8584c3ffef25d0fae8237410a608ff452e87f7c3e1a9d9d0eff832942b0a896d057b629775d4a1dfef92ee897418be8ccd492efa875943a177ed12ec32943ffec79d4ece85c15a8ba1e0f0ac7bba941a1ee02d05db85614129dd45d8652b3e7416d2e85d0af39771c2fcee02d063385614172de85de82eb81b55d4a529f0b66ac176153ee0b4e82ec27555f3a16df502ec2a7c194a886d044285dbc2ffe16b94636a85535f3bca1d773673e763ffe0aff0b2fa379413aa507d73cef287542da08f6e3cec7ffc141ac03141ceb2e751bca0b0d6ce6824fb973b1f0d0b86b8e74a53e16cd58d2bb333c73b1edf535295f2d9859839d8fff8563ddd4a1f0d0687676763ffef99d70ce8315c181e1e0f0ac785e3ddd4a0d0f4d4eb80b5943a0bb6fccec20043ffe0c810b738579c2e2e0c974d4eaba95943aa9e548cef80b418cde19ddf4e8275c15de0b5f784ea6a737d3b1fff7b4e85b3588da889d784e981e41a6df69dd34e87cdc2b6eaea57aa6a22734d3bf09d0effab2742b6e9c6d054fa6a763ffed49d05b485b7dc53a0a4f0fafb11b42d9adbd0f14ec2e5c15bebc9d04a7b64b5c169bc9d84ea8253d20da16cd62366b276141ac0314e36be2743ffed49d8ac78297c2cbe8de56236a127613aa946cfc4ec7c34129ee89d056fb11b3d13b16cd056fac695e999889df8f2bc27610020b1d0fffad4742bca0be50bf28575c19de085f052f8257c3ebe0b69768e82755f63a0a0d63fc9208c3cee16cd6d2083114cff5fb1dce8e85b343b9a5aa30f3b8767da88a2af76d209e08dc08a1f650f068794518820a9104cf937ec89f617f4ce8ec78349045ed1d8b4f87c342d7276bf0f168767b6a3b1fff5752bd875123a0cb7047f87f7db23a856d057b764763e1abdb90b0695dfc51be861cc48ec7ffdc23a17d705ef8777d8c39e11d8fffaf874166e1e7f650ebe8737c3b1609670e85e25ea9aae1d8f16828db9c3bca1d750ebe873ec3b1fff0eeb8597c16be1e9f650eb19b38c3bca1d4382618774d4ae3ccfd0ec7ffdea9aee6d7766823dbd43b0b7f7a368777b943b0ca50fff85dc42b0afc1d062f879fc16fe1ddf59daa2dd3f83b1fff6a0e8247c1abe1eff0fbf85f7c3f0a0b690b5cb75b3a83b1fff740e8303c3c1e158f05278343c3f0a92090f168223bd03b1fff73f682bfc2e2e0a1f0b2f82f7d6fda3d2f063585ecc3fe63c090edc87e142d72f54d6106b5cb566da16cd7e766dfb7c8da16cd6c6665fb6145af54cf3f6f2fb42dce15e704cb85f9c16d21f0d0b5c9dafc3c5a0a16e5f6c5c742c26aded056e87e4c187e0b690f8685ae5b7a216cd6bb6b91b4170ab97505b76b7b616d2aeed060085c7553da0815060a821042c82165d05aebd9d4e11616cd7236ae5d57759a9edc1ba85b35c8da177d5cba85ae43f0ab6ed0637b7bb415360c9b04ddb25d3bddb08a71400babe42d9daeed857787bbd9e9a1e2d05f76dbb63ffe1db96106b5cb5f9da3c090bf987fcc3b6617b30555831ad65da0a5f0516addb5a5d9b2ed9e97b91b3a5db0801058e82f943fca179f710487ebbf9db0801058e87ffdc9da0be50ff28297c145ab76d0bcf87ebdb4da092ef276f91b42efa3d2f063585ecc1036e0ed7876a31b43e1af32d5cba85d3be1db1fff0ab782abd59aa8220f076f0824153617bb053daddb43ffe0bcf0fffa0cb55ada093f65a6828357be9b76dc636b9cb3aedb171d0b098570c2f8609970b5b85c7c3ebe1ef70bffb91b42efa0c2f040c999bca529b36d8fffb8db416d20afef1b6c7ffd06da0b690f3f60db63ffedead05b48287bbadb8c6d0f86bccb42f9dad6d8b8e82c6c1336171b0acd85aec2b8e09d90f6c82864573d856d8bb8be5b62c261fff58b68584c3ffe0b93773682bfb12db16130fffac5b742da0853047f82cb5f799a16dfa3687ffdea9a0b2d77666f9b610861dd966368230bdcdbb66d0596b19b5ccdaba6d7aa66d9b63eee09771f97bd533ccdb16090fc4acf338cdb0be70eeb8337dd8d9ba6d85bfbd1b3b4db0ca5041282ac5c4120cab055585aac13661db3063985bcc15960c4b05a587bc42cca690b59aa671b6121eae14f636fd9d4165a0976e636c340c10718c6d8b72adcb3e8db1fff049ba9f343cfd946d8b66bd533c8db0ca50ac2a7eb388dbf86d04ea94a7bf0db0b970adbab855c0da17ff0edb877fde0d9886da383b82d3e0db1fff0b7f8e2bd20dbf67545ba781b63ffe0bdf0f4f87f7c3bbe17d7061fa54b33f5b) (ReplayFast.packedGroup 5 0x1fff72bea83f42d860cff322fb14f341fb1fff6bbe82bfc14be1fff5a3e82f7c194a1fff0b7f832ccb01a1fff73ce75df6194a9fbd0652b0ef4194adb7d044f9f9ad8a79db7dcebead5f4194ab37d629e87bddaeba17fed9bec32943e7208b9059782da43e1a15af0fc282d3d18daf32ccebec3294165ab57d0bef830fcc116a3dcdabeeba942ffe4f0d629e795f62e3a16130fff87d742ffa160304818314c192e095f04ff823fd22fa0b2d6b3ea74b322fb0ca5057b967ad1eba177d452e832943bfe0cb30ac2bf6d42d721d6f05c2b76e43f9dd67d8596877fc2dfa1fded33ec5c75177ad27d046e833742d2e0cb704af827fda8fa0af7452ebe5b43fbdd27d8fffbf1f4162e093704c78217dc379fc7dce368300558fa0b410aeba34f358fb1fff4a3e8297c2cbe94ccda3ec27551bc9d47d8bb8a56f328fb0c0105b4aa1f412821de70acbba1f5585ae02d0ff37a1f7fb7a0a66d43ec30042e3affbd0af282054182a0aef06af8237c19be9ccd7d3a7fef6194acd3d57dea7ef63ebe46c3629e6bef76f7a091f0f8fa9af43dddb7bd8fc285c742c26dbbd0b618570c2f86e4097ede87bdbb77b0ca5629e822e4165eaea5278662ef6194a1fff067087e9c3cce1717064bb0ef6132e630b629e7f6f6194a1fff4ade8779c2bae090f042f8297c12be1f5f2361b28f32b7b1f850600832942e3a1fff435e822e5137a1ee90ec78213c3c9ea614c4dec7abc3ffec1bd058b824ddc37b0c5f5666879fb837b1fff0b5782abc2eae08e7060085c75cd7a0815060a82bbc19befa7504eaac693cd7bc6bd535eeba9560b9c6bdfaa682cbb0d7bae15455eaaaf42ffa0a97045ba08f3557b8f5d0bbebcaf3157b157f5a9e7caf6180292bd05a0b74f3257b0ca50b8e8584c3ffefb3d046e8314c2d2e08ff4bda877fd5d4a15851e9787f7dfb6a086b0635875bc3b6617b30bc58562de17a1f0d4e9e85ae57e7a3f6915a07c2f62dca1ee50f86afcf41636171b0b5d87b643e32b73cdf9ec3005502a08db054d826ec120e1ed979488d4036e7b0b1b0b8d85d6c3ca20a910f5785764b3fdfb3d865287ffde67a1f170b7f832cd5d4a15856a0e7ccf7a67a1797582e74cf618020ca50659aba942b0ae7ed0ff3825050799dd3d865ba34f33a7b0c010572a04554f69cd3d84eabd5331a7bfe5d7aa685f5b6a7b1fff058b824dc3cfe0b7f629eea4f43c6e085f062f875fd199af75d06526a4f61002be3d0ac08315c3c1e0c4f77528343dc05a0bb70652b5d74129dbe3d858eb58f43f3a08df7b1e820fd5d4a0bfefb1ec2754515eefb4eb1ec2005947a0c810b408579d547a17e7065282e5c1966ca1d48ce6a8f75d4a0b96e51ec2c75387a0b9d0b9b8357d047a0cf76e1eb80b42fbd823dee1e83295aeba15feee1eeba942bfd9c3dcc1e82b5c19de0aef621e85dc5b07a0ca5054f832cc2b0aadece21ec59ddb07a1eef0596b3d33b07baea5054f660f79fba09d557eeb40f42bcae8dd0b7e82b7ba07b8f5d57528b72c18d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcbfd0bb48259c2cae080f0ac785e3c149e2f87629e72ff614120ca50fffb77f41aa20c8904338295c1a6e1f370b5b9340d8a79ddfd85048284c3ffea2fd05228251415ce1ee70b6b8283c3ede08ef040f8307c2c3e1e1f058f85c7d13fa16ef57528327b13fb09d57016829ddfdfa0c9f0652832cdbdfa3d2f437e7fbf611ca0ae541b677bf610d61db306a582da42d7297ed0bf787e15ae5ac20d5bb6858bd66aa0baec37ee127546020b2d0516829dc2fde1f850b5cb5cb5841ab76d0b1782ebc600eb354d17ee99f42d9a9c6d0fffab3f43bce1f175e16b70b359fb1fff4a7e8575c166eae1d7f2e85f5b29fb0ca5427e855fcafd6b53cc27ec32943ffec8fd0b2f82d7c19be258b629e723f6194a) (ReplayFast.packedGroup 0 0x32943ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| pos 124)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 84, 90, 113, 136, 145, 169, 174, 181, 193, 206, 248] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 174 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 248).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h79, h84, h90, h113, h136, h145, h169, h174, h181, h193, h206, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b68 b72 b84 b87 b90 b96 b103 b124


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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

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
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
