import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(7,true,true),(3,true,false),(59,true,false),(45,true,false),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(7,true,false),(3,true,false),(59,true,false),(45,true,false),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48932092846103)) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 33537051025421)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 122606352326811) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628003266567) (leaf 56628540137479)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 64325255864341)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424767508503) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)))))) (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 135802505322663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 1646665) (leaf 57730333745221)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 121509793800333))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239)))) (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 61028197523471) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 62128917192783)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (leaf 114912858317001) (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594172850320)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 1744981)) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631495) (leaf 135804116164807))) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 135804116066455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 1843297) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 2023543) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185))) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4456841) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4456865) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4424133) (.fork (leaf 4506053) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4506085))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 10201292824))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16643981427))))) (.fork (.fork (.fork (leaf 16644989048) (leaf 1275125763)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 43433863536647) (leaf 81604190059559036492267526))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 46730922074117) (leaf 84023517546404981246148614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 128154696961127348041973896)) (.fork (leaf 106115288703129) (.fork (leaf 125908377182341) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 131405532684431) (leaf 111225898279995991999184976)) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4276501)) (.fork (leaf 4276517) (.fork (leaf 4325683) (leaf 4309347)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4407751) (leaf 4473303))) (.fork (leaf 4440541) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 15771762704))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6f07af41d7a06bc1abd055ec0578397a0cbd025e045ee00bc1f3d079e81cf06cf60b3c033d0e9e834f014f7824f004f43c7a0e3c063d828f008f4387a0c3c043dc1078007a1fdd07ee03eec37b817ba03dd0eee06eef81770277403ba1edc0edd036ec35b815ba02dd0e6e066ee04dc08dd006e87d703d76075c1b5d05ae80d70757783570157412ba015c1e5d83970197414ba025c1c5dc18b808ba085d002e0fcec1f380f3a1b9d05ce01cefc3b381b3a059d04ce00ce87a760e9c069d054e80a707277064e024e8227401383e3b078e038e86c741638063bc3a381a3a051d048e008ec3c381c3a061d050e010ee1c1c0c1d020e8207000761fec0fed03f686fb02fb7c07d83bda0ded02f604f6807b61eec0eed037686bb02bb701760e76833b409d811db00760fb683db40ed836dbc16d806da1d6d06b602b6c12d802da1e6d07360336e0a6c026d0e36831b011b6086c006d0fd683eb01eb7f0dd605d680eb43b581b5a05ad826b006b43d5a0eac06adc3558155a02ad0e560656c0958115a00ad0f960796f03960d9682cb406583a5b06960296824b402583c5b838b018b4145a022c1c2d830b010b4105a002c1fcdf07e603e686f341798079a1dcd837301734139a01cc1ecdc1d980d9a1acd05660166c3998199a04cd04660066f0fa607a681d343698169b01a60ea6835340a98129b8053079341c9a064c0a4d809307134189a044c084df801307e341f1a078c1b8d05c6c07183b1a0d8d02c604c6e018c1e8d074681a302a36028c1c8d0646812302237802307c341e1a070c1b0d82c300c343a1a0d0c050dc1218021a1e0d07060306c1418041a1c0d06060206f8203000343fea0ff407f50dfac17e807ea1df506fa02fae09f401f50f7a83bd01bd61af40af5017a873d033d7813d023d401ea1f740f7581dd06dd416ea03741d75c1ae80aea097500ba0f3ac1ce80cea0a75013a0e3aff063a023a821d400e83f6a0fb581ed06ed4176a03b41db5c1b680b6a09b500da0f5ac1d680d6a1ab5055a015af0e5a065a812d41168016b0f9a079a81cd43668166b80cd074d41a6a05340935804d078d41c6a06340a35f011a0e1a830d40868106a003587f503f540faa1bd40bd5c07a83baa0dd502ea04eac03a83daa0ed5036a0d6af056a016a8735419a809ab046a006a87d541ea80eab86d502d5406aa1d540d5581550255402aa1e540e55f81950295404aa1c540c55022ac10a800aa1f9507ca03cae1b940b9501ca8765036560594099500ca87a503a5781a502a54052a1c940c95812502254012a1f140f15c0e28362a0b15018a0e8ac1a280a2a0915008a0f0af838501854142a02141c15060ac0828102a00150ff207f2e07e41be505f280f9077960de405e504f2807907b9783b901b9435ca0ae402e587390339409ca08e400e5c3ec81eca07650db205b2c06c83aca0d6502b204b2fe01641e65073281990299404cb0e3206328119410c800cb87e903e940f4a1ba40ba580e9076941b4a05a409a5e01a41ea5075281a902a9602a41ca5065281290229700520f9283c940e48364b05920192874941a480a4be092401250f12838901894144b01120e12830940848104b800907f141f8a07c41bc582f100f143b8a0dc405c5e09c401c50f6283b101b161ac40ac5016287310331702620462803143e881e8b03a20da282d1406883a8bf06a202a28251402883c8a0e45819102914048a1c440c45c0888108a00450fc207c2c0f08370a0b8501c20ec2f06c202c28261403083d0b0742034282a140508390b832101214110a00841f0583c101c14360a0b040305f0e820682814141208020a1e05838101814140a02041c05c1808080a080500020ffcc1ff00ff21bf905fc01fcf0efc06fc817e413f003f30f7c077c81be435f015f380be073e419f204f808f9803e07de41ef207781b79ff05bc01bc875e41af00af20979805e079e41cf206780a79c04f038f20c79023c043cc00f03f720fb903dc0ddcf05dc01dc876e41b700b7304dc00dc87ae41d700d7386ae02ae405721cb80cb9812e022e401721f380f39f039c0d9c82ce406703a720d39814e024e402721e380e39c0c70147202390e1c061cc0870107200390fec07ecf03ec0dec82f6407b03bb306ec02ec8276403b03db383b601b6435b20ad802d987360336409b208d800d9f87d603d640eb21b580b5901acc3ab01ab2055904ac00ace1e580e59032c8296009661c580c59022c82160016787e603e640f321b980b9980e6076641b3205980999c03303d320e99034c054cc053039320c99024c044cf802607c641e3207181b19058cc06303a320d19028c048ce01181e19070c81860286602181c19060c810602067800607fa41fd207e81be982fa00fa43bd20de805e9c13d003d21ee907740374c35d015d202e90e740674fe04e808e9007487da03da40ed30db405b480da43ad01ad3815a025a402d21e680e69819a029a404d21c680c69e04680869003487ea03ea607a81ba905d480ea076a706d402d4826a403503d530754035482aa405503953e0ca804a90454802a07ca41e5303940d9482ca406503a53834a014a4125201281e29838a018a4145202281c29e0c2804290414800a07f260fc807c90de482f200f270ee406e481724139003930f64076481b2435901593f01640e64833240990119200c987d203d240e921b480b49c06903a920d4902a404a4c02903c920e4903240524f01240e24831240890109300240fc483e240f10371382e200e243b120d8805898262006243d120e880689f0544014487224191009120889802207c241e1207081b09c161006121d0906840284c121002121e0907040304f0504010487024181008130404000487fc41fe00fe386fc02fc407e21df00df1817c027c403e21ef00ef1fe06f01af1057880bc073c419e302780478803c43ee01ee381dc06dc416e203701d71835c015c412e201701e71e0e7006710538809c071c60c7004710438801c07ec707d803d886ec4176007630ed806d8816c413600363e1eb00eb1035886ac02ac405630e580658812c41160016387cc03cc40e621b300b3180cc074c41a6205300931e01301e310718818c028c602301c310618810c020c700180fe883f440fa037a305e801e8877441ba00ba3f04e800e887b441da00da21ad182b400b4439a20cd004d1c11a001a21f5107a803a8c36a016a203510ea806a8f02a804a8805443ca01ca3032805288094438a018a381140214400a21f900f9181e406e44172203901d91f06c802c88264403203d220e9181a402a4405221c900c91c0920112200910f880788c0e2036220b1101880e88f068802888244402203c23070803088284404203823830401044102200101fe183f801f8437c20be003e1fc3bc01bc205e104f000f087b860ee006e10d7082b800b870e7006708138411c001c30fb007b081d8436c016c3c06c03ac20d6102b004b0c02c03cc20e6103300530e02601c61063081180218600601fa107d081e806e87c174007421da106d002d08268601a01ea1075081a802a8701500e50832840940114300500f9083c840e403643c164006421d2106900290c124002421e2107100310e0a2002210e10830801086082000210fe083f001f07e1bc00bc101e08770037040b8304e000e087b041d800d8386b002b0405821cc00cc181300230401821f400f41e07401b4105a080d0075060d40054104a0805007907072003208290404803883062002208210400803f03e0f8007810dc082e000e043b0306c002c08260403003d0383a001a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dc91e4c200418020bf10bf882254166609f304c085a24168209491aa44db26166609f319a44eb262fe616889564c77ac2fd61feb0b9982acc1b660c730ef9826cc61931f911064ccd242f213f49849687db25e9317690fec4dd262cba092304e987cf42e053349840082fc43e220c9117b84d5261a820cdb0b6d82b6c3db60c0704dd8a68461e13649868882a443bde16990bbc85f6478932ea104034b12640621dea9a24c23341a46177d0b9e8277260930c7304b985ccc1b6637898bcd82a6c7713165d0f4982c8c2e4609c30ee18fc226b1317330fd549626180217f106238591c11b615db0fad85aec19762d2106a04aa262bb60cba9944c2f6c3c8d228985a68217279130b7506a04b226153a0c9d0b448594c2fe60db3052d48226640217ea9f84c2774188616529b84c29143ff1270986d9825ca76130bf10f49827cc2f363fb10b444b4266a420d409a84c236c168d25098b998e42615d60a5c9484c5fc4112a1ded0ffa8e8246c130d2905948792274130c010af8877c43d423fe09e04c77843f212c098bd882dd418d92409856d822ea70131dfb056d87dea60130da706494802615d617330ef58c9447ae127f186788efc6156616f295f8c200415d609eb0b9987acc16661e731c384e7c618e609730b99836cc3bd6179b054d884c24de30c910bc84ebc619e216c9062e4cbc6156a15ed05064f3c618021fd90bec833a413320d409478c20c43be130f1868887de415221dee97b8c5a243dc2098093b8ce0c411293b718600831842f420d4091b8c58c43de13d718b2e87bac13d60ab30f598322c1936327090b8c59742ce609730559836cc19160a9b1938c7d6411b217230591833f43d7a09dc9c38c5e443f220b111038c278413013fb18b4e8594a5f63097315584dec659621733063987c2c2e361f91046c834e42e4535b1840082fc43bd617eb0ff585ccc15660db30639877cc13662ab18bc887e4413c21de110284b2c61002165d0599877ac2f362cd1044d82acc191608d90fac821a418d20981048c827727a630aeb04f585ccc3d661deb0bcd8326c4263325116684f8c616da0a5c9718c25242d11363185f885c6c3e3617330459827cc101639d10b44830443e91383185dc83554137130318fb487f6240631733063987e425fa31dc30b294df462cba1e930ae182f0c67a309dd0b2985fac1566085a9ae8c33d43e1925d186198217273a30bf10514858a42d1121d184f9877cc2fe617330559836cc2e3617eb052d8b34279a30d4904824b3462cba1e930b9182c8c2c8609431068c27743d86165297a8c310c4c8137518b45836cc3e553b51869088a0256a3173305e54cd4610ba2351854e85a227aa317330bb582bac4aa31f6d052e4e54611660a7294a8c2f942f860a910fca82f2c2e6608ab0fd58a9463c1a08cc9928c59743c0630109e28c7c4413012c51844a87f6417b21df90b2c4a14613c608c49828c22cc135520518b4482c4413012f919970877aa6f230be1044649e4615d622e104f54ae4615661eea99c8c5d542d2523918600822543e7608bb055d8236c15b60bdb0fad85c1c10ce0d410449830c42eaa0b849948c2ccc1366173306d985c6c3fd625209c48c264c44c2169305498798c5e23081306694dc4616ea0da09388c57c476231f3b055d8236c17b60c670433895826a231feb06d9826ca72231edb0b338898262231e5d0eed8984417b61627069e4984613261f5b0b6d8ad8411b61edb04098369c2cce0cd30f3185a4a60230d0304ee480463be23fe18518835025fc339210be18312c6dc20d2295f0c7cec157608db05ed8319c10ce22610b0982a4a53c317f10af8877c4136217d10f244db862e66171a9370c7ec43dda15f09570c7b6c17f532e18b9982baa45c317330f59877ac193625209270c2ba419d228e1869e8c38617320d409070c20ac2e461eb3064d4dd863e7217690bd74ed86124e1e7c95b0c7d6c2db608db0f6d8369c2cce2561913082a4a72c330a10af84a58644c2169298b0c597418961deb04ee835f44cc31f7d053c4e98644c209d49530c7e543d66082a9130c225413260d3304998334a48c3096904824e1867a020c269430c30142f0930618b8d85c8a40c30ce905748f6825f4309bb069e89e863db60c269dd0c30043cba1f6904748f6861a822da1869e8d6863bb60bdb0b134e68611b61fc694d0c2c543c9131a184ee886862e661dea9f50c5dec2fb12ea1846d85dea6d4317f1044a85aec100e1e49058a835e2794317b10af84b2862e66174a9a50c5c8c1646164313204a2863f8e30a1846d87cea414309dd0ae182c8c14f2171b0b998312a56431fe90b4c8e48419dd3d218f4c834f25a4315f11a90c7ac43c91252190e08597272430af90be1829e262430b99069e484863cba1e830641834f26c4308010b2e857d413ea3421047e826041a6a09dc9a10c5974166609b30b99836cc1a56171b0ff5827d416461723047e85af413b923c19ae082c8a7b83171b16e0c5f0c164535c18b2e857d413ea093518e0c23f413b921c1859185c8c13860a4304ee49b062d3217d89d60c236c3eb52ac185f887a4c103a085c9e60c5fc43cba09a50b9b8213c12be0adf0eef87f7c11061683069e87f1c184e08db0f6d87cec137635418af8877c41b6208310f244c5062cba0b230b918e9042d7a264184e18277274831ef50f26821726483165d0f7c82c8c2e462f8104ae87af411b21759051285f0c19312f818b2e8277419fa17590fac8789416d1238185f887a4c18a60a530b444960617e217bf0baf85a2263031e5d043e82fa27d0308951740c7a94137d36818f2e82a0c3e060d3c9540c7b341a8617229140c273416061ef49640c5a0c11060d3c9240c576c19f538818f2e87d6c3bb608db05ed85dec2c4e1fd90b41834f256030d411980c79242db63d018f6d826ea5a03080105f887b7c3e7e1f7f13004c40610020bf10b17824bc3e5e260184c085a24196632018559877ca44030bf10bd7859bc2d113401840082fc4166609f304c0824fc2d11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab11aac20e43c1a0a9114724d5562cfe0a911aca4e5563cba16bb04dd89e9411b61edb0bbd8309c3fb217d904748c48244ab096306694f1562d7627a51a2ac236c2d323ea09c2ac5a4c50ab0b63069e4c15618260a92902ac5f0c1646171b0b9987a2c18961e2b045587eac10721e0d14724d656112a0a03192882cbc2d4a092918948c9a44d2936959ab2834f24d2b165d0f4985e6c4a3216c30be18770c138609ef0b2982774612b0ad3059e89c542d321e99149249c56112a09930bec85dec11b608070633823e42e2a0cd29c8ac59746c4a0d230f868270c117a09dc9b0ac7a4c193a0a9d1bf285ccc13e6179b12c08594c17c208e50f2182e44644a0a7317f2c22cc3cb537e5863987aac15d60b9105f08eda4138609231a744d796438a0d910bbd8236c127531e5846d8576c18ce1fa712b04db96125217909372c7f347e913ae584728274a55cb0d1d0ae94cb96113a085c9172c20042cba1f490546858b4137a2f189472c200456ca165c9072c5e8c11253f658b2e8ee241a46173d05a14ed9615b6092695b2c5f0c2cf208cd057e834843ce93565847487f624acb0aeb042e4e596193629658f598c59613d6085c90b2c24843b913e65856d877ec2f7136658543899962d0e08db056d8361c14ce3a609e32caf2416452c65846d82a1a68cb1e3104644919619da167e9c32c32742ca52865854e8317260cb0bc3060a879e27f4b17f10f3f8337c3c9127a5860085aec137608db0f6d85dec2db638449ad2c5974188628250b914a69673a20c5c98d2c7f4c18b921a58521892927d4b171b064d85ccc3d6609f304f58ca9673a20a5c9152c7a2c189608390f3c4d296670a16ba9252c240c2e4538a58bca8e7445e4a0b229052c29c417893f258b99833ca5e4b36e104f94dc9665c20c5c9392c961414b93b258b2e85e5473a20d230591877cc2e7a0ab30bf582772524b1e5d1dd0834f43fb22ea10fe34d89615d6171b042e8a896189a0d229912c59743d260d230ee18270c2ca609dd1412c7cf413a530258f4987a2c1896179b041c8594c17860a7895e2c2f0c2ca533c58b2e82bac2dd617330459877ac135609dd052183232438b1fd90bec87a64774136c58f6a82a4a4d8b16db0eed87b6c17b62f449162c336c10da0adb0ee34d3163eb616db0eed8236c3db60bdb06d38bd162cce16271da249d164a121dea9da2c797413262b6111308304c3fc6169312a2c34f4728b1e6306694a5164b0a368498a2c576c3f4d214586008797413261ea304d182dbc19260da70fd38236c2bb61f5b067d8e11660620d409422c236c3db6177b0b6d8309c3fb2278586a085ba41a792b858fe3834f2670b08db06d348e1615b60ba69ec2c22543bf20bf904d7496163d260aeb04f585ccc3d66179b064d8f9a26d0b2289104285e6c10b60a5b0b9982acc1b660c731e3c492162cba1fab0ef58cf242e992085840082fc42cba1e93042e82974193a0a9d05268594c3c860d230b8d87c6c2e6608b304f9858ac13561e5b0b4487c34191a08e5045e82304580b08b506168274a480b165d0b018240c13ba1deb0bf585ccc15660aeb0b8d8216c7bf209231dac4f7e647d21e9296fcc597474723939167c8580c120609dd0ef585fac3fd617330559836cc18e61df304d9898e259f30895043f823b43e220a910648877bc3bf208950b2e82ffc2d4a33d911e485ccc18e6090b04a582f2c14560d6b0bb585c6c47b20d230b9e8d1e410b60a5b0559836cc78f30cb30bf9898e268f31e93143c8b7a270f31e0d0ba64a1e618021e9304a185b4c3da6085d04b7896e41a820b4105308b4045f323ab9042f496e6112a1f5b066d8236c15b615fb0603836e410aa1f789d5cc200417e21f9106a487b843e6a098104b4832cc2d660ab30f59877cc12d625a90b1287e54110a1de50f8f8c3c43ec60807046d8e16272730aeb04f585ccc3d660b3304f9879cc4c7333490fc84e8e6112a165d0be18270c3bde1df9114482bac2e661deb04ee82ffc120616a5043f87c44192223c919ecc7e846c9123d98b7087e427bb3165d045587eac3bd61e0d04ee85df4119921d98575827ac2e661eb3064d8946275b31e93042e82a74189a0c8d0f55826ac17561733045987acc13e6179b050d8256c6f9216529dacc5974120609dd0ef585ccc3d560a5d12acc33d472b3085d062687c3262b30bf10f49827cc2f361653042e82a74189a16890f8685d24175609d30f598256a70b308950afd8369c67220db89fccc2df414652f99844a82a643c2a17d91e2482de26733080105f8859743d2609f30fd5877ac2f363719069187c6c1166080b0b15826ac6bd21653042e82974151a0a9d067a822f42d1208e50fa4828b45e330ac1045a4dc662cba1e930b9e8790c13ba16530bbe8327415993519908c888624a3308ab0fd5877ac3c1a2bc8908cc27ac3d661e730bc84d8662cba160304818a86613ba32690ef5488663d26266904bf8fba417220c730539825cc2e6608b306d9877ac2f3609ab054d897a447d30d230f218b7a62ca635e9864e821724bd3165d04e18248c13ba08bd05464fba617e20be11db48270c12463ce90b99827cc66a13ce98f558217469d30bf10b2e82a74189a16890ef982acc2fd609dd045e87c3276d30bf10f4982174193a0a9d0b44827cc2fe6173306d985c6c14b63e6986918b9a63c8616529b34cc9a42f35266986868ab24465232698b99889a618e617909e34c2fc43d261689050882fcc2fe61eb306d982e2c14b60c390b298eea63eca1f3895d4cfaa410d608b30af987e6c10ba25a985f887a4c193a0a9d0fe68e2a27d530bf10f4982334159a1e0d064e82a742d561fcd0f5982fcc18b638a98b448594c1a9216d31fa4829725e53166b0f35822cc1566086b05558a942465309f3045587eac2f361e0d1f148af2462530a9b138485e427c530bf10b2e87a4c13861dc30491827742ca61f3d042e82a742d1208e504e98796c405308b3053985e425f930a9d042e4df2617e2168904728dd22579334490b2e4cf262efa) (ReplayFast.packedGroup 6 0x8bd0f9e8df0c2e661eab0b8d8e4525e471deb0b9988a246fca085c9591c59743d2631c30ef585fac2e660ab3051587aac15d6165b042d85dfc4f861dc304e18248c2ca6085d1cac829746c4a34e9045e8323411ca1fe116024ff0e1a7a2fc391308c1526f8731591d6c49f0e3bd617eb0b9982acc2e36085b1efc4b70e528a3c649ae1c3434609a35d504948870a638732510f574870e2fe209931d218f60c143a161d0f0e824743f7e23bd0457857fc2dda38c386008a50c7d9a1f430b5a823a43fb238810fbd82bec15b60bdb0ba38791c2f1a080d0b088f22252871e990609835d42fb2086d0bbd8990e11b615c69d21c5fc413260865063285994477a1e2f18218fb343d32384c9821c7d0c11d21fd91c0487ae26f07165d0b9e87cf41a4609d317f287c6a7b072bdd12c14b60e18260d3c9ac1c35d41a7925839ede88ef4165e238d064887c447272080105f885fc45ffa17330599827cc11561fab0ef585e6c1302168919a487834168209490f57879247a060af70bf68a80a7a071e930fa887e4414e609730459836cc10160d1b054d8348c7eca1ed30fa44a80e112a1e9306948962450060c9d180182b4c2ca528039b1e85d326007089d06d88e58456192ffd8400830042cba1e5d048d85c6c1a4608430b9e82d0c15a6085d052e8227412da26ad04ee87abc12fa22b5069e85ad442fa1df30559832cc13020b4113be8236c188e0da7040689b147911277d86008264c3eb60c6706a08334c44c20b750ff182034152631450b23485f617e217f10b44825243c920b63183e8236c18ce2b0d1130857a42d261e7d143eced94174d307d86008311c3c4e0da70406879f44d8a0b750af483502477b2ac919284f6f63b8609c304918a6f47fba325094dec59743d260b2f1fee827743d5e0b3d0f9e882f42ca6179b042d8296c2e660ab306d9831cc78f22268905ec2fc415a637dd0b99827cc4a7a16eb04598796c42320c911d7285a224a7b1e5d052e825b44c7a22b5069e835d45869363d843a8b0d24c7b1e5d04c98311c2c8e08db0aed87f1c18ce1fa7069e8a0f619a622610bf182a4a7fbb1deb0b998df7618e60aeb1deec8a242f212bdd860087a4c3c460b9d0f2c8a4744aba17eb05598216c4d5a16c30ee18248c2ca63acd056989c543d3216991f66887143e86177b0fbd823ec11b60adb0f6d87d6c128e1747056383504121a17cd0b0885ed41719255d8600859745a5a167f1b8e8277412fa3ecd0fa1823a42d6a1fd90bbd87dec15f608db056d82f6c3eb61fdb04a385f6c2e8e09270f23824343cfa2e9d0b9982bac14ba096d040682dd41a82319d8b0887f043e5a178c974ec200418020bf10bf882ccc13e63dd9064887c442d12098104a482d043c920d410b4c831c46e21371d8b2e85cf41a462b1d8b8d82a6c2e660db30599827cc12e6263918944a47617e217f1044a859743cba1e93169689ab4575a17330599827cc11561fab0bcd8783459da1653064e89214199a0b3d0b9e832447d9a0d230b4487a64129217d90f2485dec19f60b15046d8576c7d4a0807063387e9c12da08f91130857f415252ced8b2e879743d26099306c982b4c7ada095d059e8c8b47d9a0bfd041185f64649a0cd29eb6c20041802165d04c98788c13ba3dd904be87c447d9a0981047482d043fb2388106a085dec19f61699046d8576c4e2a1ea7063387e9c18461633113082d8c3e252bad8b2e8264c15d6091b0b8d8348c2e7a0b4304ee82b4c14ba097d04b6886d47d9926ad8b2e877ac17d617eb0ff585ccc11660ab306d9831cc1836171b0435877cc155609b30691878342e7a17030bbe898e411992d2d8f4985b0c3b8609c31916877ac2fd6173305598306c10b61703184a8594a645b0bf10bf8822542cba1e9304ee82cf47d9a1e990bec89c542ef60ad3046d8594c100e179b052d823e42e660db3058a889a42fe61e4906488b8c27d9b1e5d069e8a49468aa1fc69d66c30043d261deb0bf585ccc1566165b042d8594c15a627150f4c85a64438a29251dd085dec3ef61f430b5a8236c15b61f5b0efd8249c1a821e7d0b0885e8c2f721e6504e949936199a174d0b10879d2649b177b046d8319a789b1f43056d82ed416c63b609c26c5f6478920d789826c9e346b1a3b8d05774be361206160304ee49e362bde3b8d8be188434671b0a9111c6c89a42e663129128c4d6366baa2cd515068d234105e218d9928877ac2fd61feb0b9982acc1b660c730ef9826cc73a230c89a46c5f0c421a270d0b9987a2c18961e2b045587eac46a9270d863982a442f212b0d86008264c3eb615c706338350419a60b75063887f8c3cd9210d8b2e85a5473a209f30af98f03417e52a0d8f2c88ed412523ff49e06c5ccc11661eb30b8d8292c17163b25041c899827feb37f5054887fba6feb39391dfa49fd67912080c9dfac200418021f110b7689dd42e660b3304f9877ac1302334905a088a2449ea2a75047485ad43fb23881057d8350417b60b751d3a493d62cba097d04ee85cf441eb0d23054d836cc12e61f9093bac30041836091b0b8d881d41a4609c30b8182cf454ea0c131a1a8ad8444c20c67046d85dec7fa93a758f238203254eb0c010f2e834f4524a1fc7046d85dec188e17d904d08b0d240eb165d0f2e8264c2e7a170305a1825f415a629b491dac9f54796a171b0b99827cc73a2312894dac8ad41a7a21b5847487f645d6b177b067d8236c2bb60c670fd38d352456b393504c94f2d62cba1e930494889a42e66179b128c85f0c3b8609c30ff78594c13ba0ad3059e87974132616ed1b1a834f4726b1fc706138236c3db60da70b338d3526c6b0d7506098d0d444c20c67046d8311c586b0ab504064d0d618020a9315b087e9c2bb60cfb1feac7f642fb21f69187049f563bd617eb0b9982acc18e61df31ce885e426bab165d04818580c13ba1deb0bf587fac2e660ab306d9831cc3be609b31ce88f3564c723618966aca35413dd34d591308935619a61fe305494a3566aaa0beb0bf5822cc15660a4b0495821ac1b16))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b305598312c135608eb0b3c87db4149a35d09bbdc2f2c2f961fcb041585ccc11660ab30f5985e6c135608eb064d87db419ea3df904918e5626cf70a950f4a87a4c10ba0c9d054e89eec2ca61f9b04598292c5ad6392106c782a3c5f7716131e718d6ea4f771e4310dd8363c2c263ce31add8bf84151d35bb844a877e450a539bb86008218417420d4090ddcb5ac184a2ebb845987a6c3cb6166304e94aaee17e21e931b9d8363c5ad608b30af987e6c2d1216530f21823944bb61f949b9dc2fc43d2616131e718e0ec2ca6179b0fcd8296c2e6608b306d982f2c149617f30fca8e4842d120d650bb282a3c7b0a1e8f04478d0ee153217690eec4e0ee3c8625db0fca8799416ca1f650f478223c2c621f630bb48324c3f0a2ddb85d382b6c2e0d25db8be587f2c105608b3055987acc135608eb064d87db44ab20d22996dc20042cba248b14a5894ac76b6224b0454832a4155216a90b8085d7419ba2e2a9dadc200417e2165d0f4982094152a1e95144d8ca44411625210512834943c4a171b0f8d8226c2e6608b305598206c1b36179b0405858ac13561e9b0f2d85cac11d635e90b298790c10ba09d3054e8778c2d12333304c089a6c12320d2104ee87e8c137a22810fb649a6e2cba349b0fd1830b413ba39590b3a85bf26937165d0b31836f42eb1289b84008597411520ca9055485aa417ce09d70fc787d3c159e09cf0b8085d7419ba0bcf197585db41a4a162504928793c2e1e0d8f0f4787d8c1306161306498369c11b616bb054388fac3b860c9d059185c6c2e660d9b06ad82f8c146523eb842e82fc42fe20895054e85a2412921e49048a829c43f8a29ab054c85ccc7b820a8e9975c2fc43d2608f71a4587fc410ba0c9d18b58b5ac11661f9b0b298790c2e46171b0b9985dcc2e960d9b1cb54b5ae3ee61f4b05cd8e5ae156209e305624c5ae112a0d8f0fd88584c2eb2170f14d585ccc18e6094b066585c6c2d360b230b9185f0c169a1e430547878541532292b0fe285e8c14c60a8706b68236c3c9e0da704c18324a535708950f498312c2f3639210b2982a3c3c861e15054c85c8c3f8a1f1b054385a1c116608db056d8796c1b4e0a6704e98898441c93b2b8f9d82aec11b60bdb06338219c6a5722610449494ae13e6288b18654a4ae17e20b250f828352417212e2b85f887a4c56960d930f2185c8c10ba171b0f8d8326c153a1733045987acc2ee609f3062585d2c13960d9b04058352c2c5609ab0f4d8796c1056168904728274c3f2a09e3146585db41ada0ab10b3182314120a161506a485f0c2cf20a4d06464a32e17c222e49865c7a4c13e617f30b99836cc2e360a5b12194ad2e6bd21e930b2985e6c2e66354b863985c6c72973bdd05914a52e3d261f0b064585ccc1566179b044d82c8c2e461dc317344892e10020bf10b2e8ca44411625210b8d87c6c11361733045982acc13e6080b0b15826ac3cb60c8b1945827745f921689042e8327442661e4304728274c66660981048c87d6265170a43042e83274706621329a45ccd4417e1248b8ef58e8cc511717330f218c1824117080105f8859746bd221330f2185c8c10ba171b0f8d8226c19360a9d0b99822cc15661eb30bd9827cc16161e8b06258272c3f561deb040d8366c10160d0b06a5858ac13561e9b0f2d85bcc1596172b0475820ac2d1208e504e98cccc13022273054a89dcc12ba09c30b3a8fdcc2e3216fd06a28791459e60c2d1c7987c3259e7166314798323471e70a4d05904a3ce17e20c1106a4891827ee71de30b0a82c642df92773840082fc42cba09dd0fd1826f4151a39590f86830441a92084d0526820e43dea1f6d0bb8832c43c4216790b0a489ce2cba1f951ad9827743f4609bd05468e5643e1a0c1104268293410721e7911d987bd43ed923b38b12835c43e320b209ad9c597412ba09c30b3a8e2cc3e1a0a4d155985bf43bc60c4505904aace2e321ef51a598f8c418c60b249a59c598c124a1f6c9c59c2004185a16630612858143bc61f490b7e82c34144208cc9999c7f84151a1e3511724b4ce3f2a0ce5056885c12726708010b4888594159921338f498e8cc2ca625211b7085e6a74671e930ef585fac2e660ab30b8d8216c48672fd105914e0ce17e2165d042e82a742d1208e504e9836f411b13bd3840082fc43d2624051fa98c9443c060d030ef585fac2e660ab3051587aac2cb6085b13e18770c12460a5d0b29821746c4a39591a74832341182174916024fd4e4a261dc304e18248c52a53b53860085fc43ca2095104f882b5a5aa716530bcd85ccc2ed61f6c94a9c5974562608bd0f9e8df0c2e661eab1cac4e94e3cba1f3b065d8236c2bb61fc7067d834f43d3217d89429c2a642fb13053840085f942c4a2f1297c9c79742ef63ce3046d8304c570933938f2e87d6c3bb62b61046d82f6c2ef616270bec8864e3ffa0d3c9f49c204411712e938f2e85aec13760bbb046d87b6c17b60da706138259c7f852493840082254104a1f25051785f945e2708b1066287724144208989589c597413ba17030ef585ccc1835351386ce879224a27085d064e89f0c66c53113840682254173a0b630b498324c1a660dad0f8e8d04a442724130f2e4f04e3c660cd29609c36b41159341385b1822b24827177b057d8236c17b61fc70f23834f43d6a080c93f1c258c77c70da70b494af8e12c6169299f1c236c2dd2177b0fec4b78e3f8e22b5046d834cc1b4e0a9298f1c259c17b60bba9f71c264c2d760bbb046d82f6c1b4e0967112a85c4a79c7177b18f2833ea69c73d2106bc4938e176215f09c71c797413261ea310a285fbc192616990fd3892042fb12b6386648792266c73d630b998998a7ac71e930b8d8348c3c8616530fcd821741166086b16e1829346fc9266385f8827cc2f36085d104282a746732346385f085a2248c70aeb04f585ccc3d660b3304f987eac3bd6179b0f398326c1a4626391b8c4f68e3b8609c304918f28c15d616eb04f585ccc11661eb30599827cc3bd609ab0f39883244bd13ca38b2e8bc8c13ba) (ReplayFast.packedGroup 6 0x9eb0b9987acc13e61e730fc88887e17e226f11a314b07e191a164d05c84907e112a1ea505e74a07e112a371705018f43c46de3bef174085fda77df089511778d7bc53de090f055282aba6bdf08950f7382a943fcd29ef844a8ebbc3d4a0aa50f97858bc3bae2b229d77c225415ee16a5058748bbe112a0d031db78e55c55822f6f0f528335c3dce1df71de94bdbe3fbe1f570bbb89c9a76df0895048787a942ffd236f8b2e87a4c569e0add0f918228c2d460a5304ab82d5c3cee0d770ae782f7c2d7e16ff0eff835743eba0b93063f8243c539e17ff0bf68debc698a3b709bd7c2004105a28d7045987ccc2be6098b0fc58352c3d96162b04d5898bc47020a9d042e82bac3dd609eb0af585ccc15661eb306d982c2c19161e73064d830ac1a4617c3061c8ecbc739e09809d97c2004140228cf129782a342e821f411897494be100216c105608c4be2e0a0d590672832646c5f17e50fca498be100217f1044a825244e9e1fe1054685b0415821705044f87d8c2c6233cf0ef887b541a523bcf8b498d2943c9133cf8f9d82aec11b60bdb06338219c52c139cf8b4885e42539f1703060d8286c2c361733045982acc13e609ab0f758226c10ba0d23054e83134622e0c8c9467c200410223e931fa7c5b0415192f4f8bb2830441971274f845a82f8415192b4f92478ab0410ba0a5d064e8d13c649e3e1704d5822cc3ed63c169f27c311c1b4e09670406889843f5a0a929927cc9443bd617330bb58f05a689f165d1ec78863c742e17cb0415822cc3d6609ab064d8348c6b0e09c3045e8ac4a7b1f165d05ae823747c2e170304d5822cc1435218f840082fc4451e0c51052887804105a23e69947cb2842e35228f840089c9c2c02082d1fb34923e2cba16eb04f5822cc3d6609ab0f398326c7c2e0d231cab822f440ee1f0c9e87c200417e2165d0f4982094152a1e951fdb858043c020d0105a0895dc5eee0b3d059a8340c3e7a0cbd122b858bc134a1fa5044b85cdc109e095f056f87b7c3bbe175f0efb87f7c2cc217ed1f7b85bac116609ab0af082a327def0c01044a8d3145f260d411fbb87aac2f56173306d98312c10962b211f4985f6417f217ae9fbbc20b445ad2f778b2e8e55c792e0a5d160b8d8942e661deb04ee820b47ccd257784168200451ae08b30af98202c13562c171a3b8217445ae0a9d046082b043e9223809a3bc27ac3d661e73064d8348c40ef164d0bc84fede1002165d04168a35c11661f330af987e2c2c5609ab05f587e6c3cb627e71f0b8acdc3e460b570f3b835dc2b9e0bdf0b5f85bfc3bfe0d5d0fae831fc121e0981045a877b4104222d70f7582acc2c3620d6959bc200418020bf10b2e87a4c59ae0b3d0681822f43e7a0cbd0f868274c2c1a22d704f587acc19360d230be18770c2ca609a50fd28225c1a6e173704278257c15be1edf0eef828241212175f0efb858bc3fbe0cef0f9c826042cc23d850af6888041042339310e283504136a2ee6916bc29746cce3586966bc597413ba39571f338297251af1f6b0b758954241af17ff0b818d3143c4a0a251db88227c18be0c011a628bc5c18620d4092abcce14152539578b2e82bac13d617330f59877ac19362096932bc7a4c2e361f1b0b99822cc2f361e5b04e98594a48af2f970f86826ac116616eb15608fd4a5f2f1e930b068d89477a617330b75827ac2f3608b30f598796c193609d318cbcbf441a4521978599826cc2e660db30f5585c6c3fd63914994bc5c6c6b1208cc9e4bc59743d5609ab0b99822cc3bd61f1b104bc277413860d22978bc7ec44b0d37178b918226c19360ab30f59823ac13d63c17052e4d45e158a0b24928bc200414420d2104664c45e3cee0be111c04f85e1002165d0eea85f543e193a1785f887a4c1b4a0ba50fca4f05e105a1f6c960bc20043e1a08c106464e05e11b61fe306338334a402f0d6905b48a99c3eca1f9493f3c200417e20d610fb08323247cf306718b38790c7ece216692f3c364411f139e78f2e87f1c2e4e0d3d06ba8300a5dcf1e2305ce85dec11f60cfb057d8236c3db615db05ed85aec158e0cbb0f2382f3452113f678b2e8f99c70ce08bd0fb685dac3ed608eb0b99822cc1566179b04d58226c570d316796a987a4a42cf36670b914f99e13860d231b33c226c4ccf0ab3047587db254cf1e19050c8585244cf1f6304494f19e16ca09049633c340c11661f1b0b914e19e2cba31a115534c19e2cba30a70f218fa9c434e08bd1ed385ccc3d56171b1ac34f69e2f3624a706918ae1c169a202904d54c69e17f217d690d3c929c2e453ea78b2e8aa9c2e661deb165382772554f0a2b0f5585c6c116a35869653c270c1a4624a7844d82acc2de617709853c7a4c2ca6179b0b99833cc2ee1272784008597414ba096d196d8280c77a61f290454832a4155216a905f38275c3f1e0a4f0fa782b3c139e09010b8085d7419ba33471f1885db44f8e0d250b818306c2e66179b1ba349f1e10ba0c9d054e8971c2e661f0b060d835642e0525c785f887a4c13e6179b0b448594c3c8608e51ba385c0c798e08b3044583562798f0bf106a5858ac13561e9b0f2d822d413a60a8d1e688598a6e8f0a1b0b0d822cc15662f8699a3c23dc112a0bcf0f528a91a6a8f23850f634951e13261f5b0b6d8236c3db60da70b338334c44c22be29d23c284c62212a479a628e61c1606082d0fb685dac3ed608eb0b99822cc1566179b17c3c58ac1356089b045a8ae1e3d26085d064e8594c3c8635879cac8348a4b0f2be104f84e61e17e21e930b878e6ec7a0e0d6d042e85c0c193a0a9d060d8286c2c361733045982acc13e6179b04d58796c113616890b298790c11ca0d2304e9830b472b13d079b3d8ddec6bd22107064a82174153a2aba9083c7a4c3f2a3bfb0b2985e6c14b6173306d9835cc3fe6094b0b4d85fcc14c60d050ee882fc410ba0a9d0b4489fee17c21f489dfdc790c10ba0a9d1d7d8c7ec2e661eab0bb58d8946ba21f6c98fdc5dcc2e9609cb06cd82ac450a216149d7dc5f0c1a46171b0f8d8226c2e66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cb0b15826ac2de6082b0b0a87e542e920b49054685dc4116a0a010b5855446180217f1044a87974132666a106d382e9c11b60adb0b5d8581c150e1fc706338239c2e0e1e491130878cc14e20cd30fe282f1412c61f990bcc820141a7a0d410f72877a4a8230d310fc25904617e20aeb0b75827ac2bd61733045987acc1b6609cb04d5879cc19360c2b069185f0c2c2a1f950ba48b07ab7c355e10575827ac2e661eb30599879cc193617230501857b4838244e0aaf0c200418020bf10b769dc8417de60a10557834947c626e61062f9b5842e460a031a6291d842d1209f30af9877cc2e6608b30559831cc3e960cb33a7082604168264e106a05d3862c320cb104625938691c20800a270c2004180250e106a092386104270e1ab6082602a1c3080105a08af7a81c30801060087fa4114208c506a0832c416820980a3b0c2a742fca08b10fa285d2c2e660cf30bc58252c2d960bcb33d05b5862e361f1b044d8326c2e6608b3055987acc13e61f8b06a587b2c2de6082b11c082a74cf416e61844a821142c261e1539308280c2e46171b0b9982c2c994172619a628bf2417e2168904f9857cc2e6608b306b9833cc3e1616cb05e585c6c2b960d230b0a85b0c3f2a66a106d38236ce3421fe906ac9d904554d67a1840085f9411621f950fa287d2c119608b3055987ccc13161e0b061c877242ee2169104c09d9042e8208b916995a6862fca49a1845887d12e3430c010543922843f8a0a050b98859c42ee20d4105a082f42cd431e5d064982a4c12c60b63113088ad414ce0d3d056d835d43f321f2706015328610021723044d82acc19161f59064c82804607d48a18b0382a1c100a1dc4b050c796413065d211a628317cc6422fbabb90c5f0c1a46171b0b99827cc2c161e2b0fd588e04153a57c0b190c300414c21fa106a057486824217030b9185c6c2e6609f30b0582c2c2e961e2b0fd588e04153a57c11829504861836161b0b9982acc13e6160b058585d2c11362381069182a742f863052b910c2acca4431eeb052e5888693820c5ca110c30043e760cbb1d298236c2bb61eb50fad833ec2c8e080d0fec82dd42dd20d40a810c5dec19f608db0aed85aec197655c1147887922af8317c3040a87a4472661e7505665af061b2e0c3f0f5b89c9aa7833583040658f063eb616db046d87b6c3e7609bb1370957062fe23609044a5170676e21ddb266090702d3831f63060f5270670ca1e92b8e0c264c10ce0967141e50706112a66c10f2e57b0618e617330ef58c944609156c18af087e42cd831f5b0eed8951c56c208db05ed824cc2fc60da70b138e152f9833b710eed8d31499830bdb0b138da02a9837a410f49593063f56179b17e885d32b18308950f2e9ad041a520db11fdf857c416c609630f9d82aec456a08db05ed834f418ce086717e15ad062fe208950f2e9e50416c60963174988ad43c920d3d0594820c418263b110ef85e5062fe208951fdf87b5416523bcea8a0d910473756141846c87d64ec821f950bf282054193176418434829a419c966418612825943f297a418575827ac2e661eb30bcd8326c632d62418bbd833ec5f2608db0aed82d8c18ce1fa714b0591063cba1f5b0b6d8776c11b61edb05ed8369c2cce162711308acfc152625470b4985f8c50a967819cdd8776c698a0bdb0b138acfa97033b2b0f785ce06463e45812ec093604121e5e00aec0c357c1a7e5e80a6c0c5974820216dd04ab89ffa8b0308951db7978043d4a0bcf04df87d5c3fbe177704ff8ba7abd03165d20009ea0415ba16dd04ab89ffc121d7a8185f8822542cba1e932f00904042baa1edd054b87a5c116e0ab70b278797c127e1f3f055f8f85c3d5609ab05d585eac2e6608b30f59836cc13e61e8b0bcd85bac3e36095b04258217414ba1723069183274153a096d058185f0c2ca61689049791804187216ef0569823945e9e1df904e9821bc2f4626bea080d60042bce2a9eaf00c23dc19ae1ee70efb8283c2fee2e9ea300c20042cba15d50eea82f543d2e0ab70b278f85c135608b3059585bd445021ef504b6824bc1406295eac00c200417e227ff06b089f9c6b3e3c96a000c2f3c137e0b0f0fab89ffe62be3edf151f8bbfc1a6e3c3e9effc5fc4112a2b3f1e608309c1a520b290f6d826ec3c912eff840087a4c73be171b0f8d8226c19360a9b0b99822cc15661eb306d98272c3bd6179b068587a6c1916172b0415827ac12e62ac1042e829745ede0c9d054e825b41ada23df042885b9c166e0cb70fdb829dc12ee1e0112028594c15a621bf199f8f6fc6f7e1dd69fdfccf3c7942319e9bdfc59742f22094d0f7a858d47f3e09dc9edfc2254567e34c51cdd85f842fae0bf9135f486fe2f461f63132b82d94146d26bf8f2e8264c667e2b3f105f8236c18ce2261066987f8c79c634351b4a482fe3cba177b06d387f64192608e916c14acfe59021e5c999fc264c3f8e0c27046d87b6c1b4e166711308b67c19a5213f8f2e87cec679e08db0b418220c57092a3f8f6b8213c119e2e9e9e1fc20042bc2303f0b918865c78a23618981fc20042e360a9b0b99836cc1666097315efc26043e22179091efce77c19361eb304f58ab045d3d39df8b918869472ae2ac112024fb7e3d260c530529879dc7ebe0be119af8dd7c2e660b3304f98cd24470228df8bc88c37e153a20df94b2879ca7ebf172305f08cd7a6ebf1eab05758d61c19ea0a5c99afc2fc42e360c9b0b9987acc13e609eb19a84a57e698a39ba98afcf17c10ba2a5f0459826ac191a0c4d107a4a97e14e61f90992fc5864183216149e2fc5bac13d608b30f59826ac3ce60c9b160f8348a7f3f339f046c87d64402e2a6705b287e52673f1e950f128598c4cad2d9f8ff18224a6b3f21a50b1a87c6c60a20a8c98cfc3004698a33cf10084ba7e4d3e3957139349a7e12063a9f93c889c9a553f16d70bc785d3c3d9e2727057585bac13d61733045987acc13e609ab0f398326c1a46221f160f4cc7e4d8221c4918fc2004503e1e810af385b5c2f1e174f0f6789c9c15d6) (ReplayFast.packedGroup 6 0x4f5106c9820dc2f862584bb34c5e6c9382085cb334c5c8c4f22089b1f1882acc2de67269847885db4c4d3085d064e88f9af8d3080105f885974d1520c09050485824c7521e810bae89c9c2dd654c104598239410161e9b0f2d8274c8f5227fabbd4c7dc415e216250b5851ea619a208d10b3156ea6112a0825065287a3c11a20904b1d4d66a42cba2727174f8e55ca9822791045e87cf41a0608e5122b566a62cba1e9305ae923c47c2e3e31042e87aac1b560bab064e85ccc15661eb30bcd8266c1416095b0b298239413a61663046889feaf9531e4918f18334ad95316bb17498236c3d6a0c470b6385f1c1b4e3112b454c20042cba62893f9487b74152e6cf0bf94c2fc42cba1e932994830742e9e2ac113c885bac72ae08b3045e826ac3e1953298400822542cba1e932fe487ca411520ca905548579c17ce09d70bc787e3c149e1f4f05678273c4e4e0aeb0b7587bac13d654c10b99822cc15661eb306c9827cc2e961f8b06458326c4b0a3ba90b9185b0c2f86088f050182a3c2bf27fc90b87900a41b1e0bcf06768d314f16140298b129b7c2ff930d2506ac57f2617e21e933c24826941b4a0ba50bd287e942e2e08970b9b8213c12be0adf0f6f8777c10a61fdf3ce4858bc1a4a437110d09b5c2f3931e592564858943f2a6d71041585ccc3d660b0b0ba58366c19360d230be18270c13c61f450ba2832c411314ac9844a85a7cb1924b490ef585ccc2e360d230b6185f0c19da0cef1a62877e4f16158c985018acfc2e461fc706138326c11b61edb0f598369c2cce082b06768584c44c23a17044982494d3814b49a6a4833bc2f860d230b8d85ccc18960a910f3c53526112a1df9054c9d1242ebe176d3d248348c3e360c9b045987acc3f16082b1d0b82494183e0ced3120877642f523760bd24c5974138609dd0481886942c6a2791044d8317415661e4d0b9582bd2e8930ced31208d314c64235babc24c7a4cdf122e9f13938e55c4f2254c106818364c7b462584b7c4c200417e2096106b082d842ec21f6105738779c3e2e1697042b8595c1aae44890ff392a243eae0ced32209c622cb131e930fd585e6c2ca61dc3064e83332e31327e7052e87aac2eda173306cb8312c3c561fab04c198c8451ca4b51312093d44142d4a898b2e8e55c12ba33c4b144c2004112a0825344482204190244890ff385a943ead448993f3826ac58ce3c96b444c2254f812520936b885ccc13e6160b058585d2c3bd60d9b258498c242f1e169f21b885c942c5d4b09844a85e7c3e4a09feb184c2fc4112a1689054e89c9c2dd609eb045987acc3cb60c9b0b918348c2f861dc304e195304dc120d8f0f9282f3adc1308951cab8c9446b4a15e305b29a824b41316a512495a826112a31c3045282a7aa413089504cf87c94137d7c09b8f8826fcdae2173304f98582c1616164b0ba5877acdbe2637104ff87f7c17e21689054e85f9411621dc90f4885a445ede165d0af58e55c1b66095d061582264a9821f9505a282d942ff16df1840082fc42cba0ca90b5485e3c2e9e16890bf2822c4168971f1840082fc4112a16a506529f3c43d02178f0ba787a3cdae227270b99857aca98209f306d982d942d120c2b1b175f3c6c1e208013678c797c1a021f0124788f85c10ba1eab054e9a3c62e663400a478c5bac116609ab1f0b583c62cba6d710b99877acc6e21f2f0b17830bc4e4e2e9f2a608e55c4f220b650431822f448ad6371aeb890dc6742e32511070575c640125570b6b8c2f2c15d63a172ab8cab044e4d6571840082fc4112a165d0f4982b742dba1f2304518328c154616a306298294c12ae0b570f3b835dc2b9e0bdf0b5f85bfc3bfe0d5d0fae82e4c3f2617ff2cd8820942d4a0ca50f9282abc113e0c5f252892ec48ec2168904f9857cc3be61733045982acc12961f4b06599d38413020ad1053485c129763080106b282344160a094b05a585ccc15660b330ba58302ce9c21f490ff082602b3630801044a9b8c42eda3ea50b918348c14060b030b6185f0c155e0bef0efc833b4698a78b1062f85894f662375f052e85ccc3dd60b33055985bcc19e20af1065887d44130178b1844a8785415320c0131208584c6b761dd90ee0835042ce217210fe2823e43d0e1edb05035ecc6ba620c5d057585ccc13e6160b058585d2c60a62380ae98c200417e20a9d0f2685a2413e61df30b9982acc19e60d2b0659833c415e216f5065882b0413016e31840082fc42fe20c7f2df087fc4129256510af694f44140609831b4085c8c155e0827061387c6c11360c9b069282b6c3db608b3055987acc2d0e09bb04d58322c13d61e49046c87d643fd25bd1062f9f1443fc23f4eade8c22542c260915053887f12a7a3089520e09890496a24ed10f4a834942c4a092505578317c113e632127a88f3c417de0bf90be1835bc1a463ea505b88d8c29da37d51055798c849ea20bef0be18348c2e361f1b044d82a6c2e6608b30559836cc166617730ba5858ac135616f304b9903444e9e0801050087d44c1a316b10bb85034610020be50ba283464e1c14f518600822543cba1df90fec85f643d32169913c252d46112a1fc7115a8236c1a6627e2bea8c796488a20c5f20a882174f8a21fe10fc8829cc12e608b306d9826ac15362a25160b5054615d609eb0b9987acc16661e7322705594616da0cd11f18878b42dd608b305b5529462f86081905f28348c651e1744be28c2004554e1733059985d2ca8a374e104c059146136a0d40a228c21142c266411042e822748b22449105f785f0c1a461f1b04598352ce72208db06d38324c3ec6089f06b282344160973918bf885aec1af60a870ae38792414e21fc50f36835d416ea0c58a2c8c5fc4112a1e55068a82454e3233ee30f2454646112a1e23334882a4c1b4e08db0f5394a441a2a1622b348c22543c46226104998299c2c460adb04d354a462fe21e5d0f1185aec150e1ea70f248288c14e20bfd0fe25124610020bf1044a87ee43c2a55110b618348c2e361f1b044d8326c2e6608b3055987acc2ee6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b0b298e85c86e21fcb0f5e82acc191608d8bea2c597463424844b6a2c59743d261e5f049f82d748a8b16532422965162e66179ab4a2c7ec4fc8949458fd4825941a0951458b75827acc7325b98bf22c22543daa16552ae085aec3d7609bb046d82b6c3db60da70b438241ca48b161305e28224c3ec60804ae22c27f41a796c45a1bc96304140654051b408acfc18fe0aaf041693e12908b1f0b05e58246c2e3608d90fca85c8c12720b42a7c2d48143e7608bb046d82b6c3eb61fdb0b5d831ec2c0e0c670b83904142e660b330bb9827cc1616174b045587eac3c1a0bf1224287fc4153a3965059185f0c17de7685062f91a14cd097685844a878549af166858bf287d128d0b080105f882b243e9a0a7504c085e4414e616730f39822cc15661eb30f658322c10566140a242c20042fe2238104a4879241b6257f926bc8317c90b20be505f79f414118a1f5905588222c2d160a01053a822cc1b66162b0f95832d445017d0584008300413261fe90b0c8260416820d4104c8820a41b420d9d0bd68334c12c63b2aa082c7c2c1296091b0b8d823642e4617a905a187ea41272089f2cdc961643ec62860a902c30042fe21df10af8828c410620db10bd88ac02a80b0c010bf887f1c184e1627046d87b6c17b61f3b04dd8776c3be215f106d885ec4eff346f90f2455fe6112a1de5058a8245417de0c5f040c85d12e7f30c010bf88797483827cb90ef8857c41462083106a087ac4dd7145f98f2e87cec157608db05ed87f1c18ce0867113082a4c71226ef98509834f29df31df10af885ec495f246f98be883502f5f31fb10b0989c42d5f31763069e52be6180217f106d885ec43c92467906a0573e64702335f04f985ccca9f30c7305758246c2f22085d05a1923e6169a0d22b87cc5f0c15221791063985ccc45495f798bb29bde647024f7984f9877cc2e660ab30639832cc96f15b7985918793413e94b79840087e442f221f11103850de61a1a1f8d2d0c8350ce2f14d798fd88584cb0b215f10f9d8236c2c0e0a87040282f12e2f36e79054e8217413d61eb30f3992ce2dcf376793e0c9c8e2ecf30c95293c559e615d6529904f5519e62d760bbb17498236c17b60db51f27549e6105a54790575827ac2e661eb3263cc2ccc3ce66958aa3cc200410ba0a5d2c608280ce07217330599827cc1396238105f087e4414e6167304b9822cc15660db305b98202c1916172b047582a6c3e921f6d059185f0c3c9a16150f7a878d413021dd138dc922e2b37317510b1882c14113d71b98b0c87d62a3730bf1259c9b8e43ce65b390fca5bae63c9216bb04dd82eec11b61edb05ed8369c184e0967395cc89842d260b6304b1962e2f9731e5d0f9d82aec679e08db05ed82d8c12c61fc72c5cdc7041a7968b985108260291730be1279c87e4414e608b306858352c12d20d04a79cc5b443fc20b050fa482d2c15660c0aad9cc7acc2b923164a59cc200417e256c10bc88272416225d39842e8260415d675398b9982ccaaa731e5d0418877c43e760abb109f8236c17b60b6304b187f1c1a7a2b3f38e05b8e617e2082b061587acc1b661e730af5968e62f226a3984e482172947316db06a05c8e6112a1f8d2d0c8350c1ade59d9055782fe487b255c131ec91f6410ba4039341cc27cc2e667039863985c6ccfb21790a01cc8e04adb20be10fca87e4410561eb30f3959f66169a0b22a3ecc2bac2bd6173306d9827cc185656d90fca58f66153a55d8a1ecc26ec3db616db06138e6ec567e3954aaecc2174cbb309eb0f59879cc4de159d9b96c82ccc196617330559831cc17960aeb0b8d877cc3f2a66d9059155b66ecb22380b36cc2fc410ba0a9d05a688e042e920b90b96cc200417e26d590ff882a74d2b20c910639829cc2ce61e730b99822cc15661eb30b0587b2c1916082b0ee4823643eb21f950f1095e62eeb328a11b4055d662f5267598b1887d8c3f0a0b070b838236c15b61f5b045d8edc43be17d598ee485ccc2c156d59a4ac88e0413e6173306399a5628ab308950fe28999491416959b18c8200292b343190fca820ac18561eb306d9879cc193615eb1ca55d96617e20d650ba48227c2ffe6c590b9987c2c15d64e99052e825b4ff3208d905575b1662ee6174b04f69fe64155e48593c2cc317cb0b316310fb19816290b317450fa285864156160598fd88584c97017f998b1887d8cc882213f1cdd877c2af33764104c059e66b7a21e48a3ccc5f2c10565b99845987acc1a360c9b05a185c8ac7331eeb04f5857ac15661eb306d98322c19360c2b046c85c8c12721f94b4ccc5ccc2e360b230be19890496a24f5105f757a663c0a0ce4b74cc788413014e9984008242c3d560aeb0b8d9b862f5334c992b8c87e541796082b294cc5ccc3d6609f30f3988e0417c21f90a64cc2004153a0c910bc8831cc2ce6173305598582c16161e2b0fd58322c3b921f59045887884af820c98ab8cc20048632238104f9877cc2e660ab30639832ccc63356c115ef50c6610020bf106b285d243f220a730b39879cc12e608b3055987acc1b660d0b04d58322c13d60a9b046c9b86610ba0b2305b4831342d82088ca30cc5c1c48121ef0ad0cc24a4d8316a198b99827ca9433333f1b405c8663be215f10618908662f620d40be0cc280cb1815c1997c685972d833080105f89ce04cae27c69054085a0410a20c51052885c243e1216e70f6b82cdc196e1fb7053b825dc3c0217773f749aba41406172313c885c6c11363e310b9982acc19da179b0b799c9a41a4a09250eeb828dc13062b3f0fb19af04667e176d056998882fdd30895041285a943bae556905b685db4c4d23957068189e42d5d34b690f4a834942c4a09250eeb878dc146e70e90b2e829742dd639572a6089e4411661f3d0f2d8274ae1d3089504b685db43d6e4b51312090704c6423cf127a882fe4106e17d70be185f8441e94b69b334890143d6e556904b682db4f2d21dd731348340c72ad55698478995a614ba456995c885bcaf2d31e9305b692d44c48241c1313498c84a982) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15fb0b7085ae2daeb45750b9b82adc10ee7175293a515d6a2ea09ff04df87f7c94ea7175861488ef2a2eb41752ae0929d282eb16bb04dd82eec11b61edb05ed8369c184e096739da5e9d63dbe1f3f0fbf8863294eb5275323a5c9d62e660c72a93ac30042fe208950b208794412a21f770f529f2e43de16475849493ed4bb6a7fb504df8c70c40121deb0b9985dac4aa17fb5844a87a94f98258c0a7dac59742c9e09dd1ea8877aa8f6b75b521da5eed62cba0c3f12c08822413b973b5844a879743d4a72b8a1dac22543d4a73f8aedac5d7c187e17bf11de5d6d6896a0894aadac5fc4b02a4a1520ea823d4156a7dd5309a82adc2c9e1f3f049499cd476e21f5b066d85b6c11b60adb0f6d85eec168e0a7b04dd8351c2cce55c12b9a87e442f2216e10688934d4f16a1e48a25ac7a948b8178b586d8962d6112a09930fc682a44121a16ef058a820a41b3a0cd30461834742f1957359333859cace6b3e812e9a51cd6153a0c910fa656cd63cba3681040685a4c15260b630bfe834f2fa6b08311a90574d697ca09beb69ac7c5419a54d35844a8279410624934b29ac7a4c2ca60b430bcd85ccc12354935858e82322e26b0d3b06038979ac26b4235209ace744fc6b09f30ef985fcc2e660ab306d985c6c83c946358b8d8226c2e660ab305999c8d619165235846c9e0943eb14235a81a85ccc3e160aeb0b8d9e0d42e45543584c98319c11ce3c12bc1ac5974bf2a08d922ca87af4e42950358ef585e6cdfa94035848987f12ffab0ab321ea57f5611363b88b7ead1f542cba36670b918bd44164547d58f498594ce7aa0b23064e8e592e7ab1e930fe98999c87ab1eeb042e5f7563d261e5f0bc98214c12523a1705e591e642e665744aceac7a4c2ca61e930fe989592a3ab085b0ff58ee2283ab08010b2e931542cba1e9310049ae94f2aa172305919935412ba5f95067e85ccc3eb21deb0bcd8222c11660d1b05a185e4c771164d585f8822542cba1e9322ca9c8543d7a0abd046c87c2c11161733045985dcc13e6174b06cd8352cc4aa0c29051485a54132a39d10bd287b7c10a60d0504f187f7c183e48590f52961642d3d79558b8d8226c2e660ab30599827cc191608d90fac9e0941452162912c096454db8a46558b8d8226c2e660ab305998322c2e565a14b12ac7a4c2e460b232d529b1563fa6085ca62ac775417aa1e5f061f88a041a56172b0b9982acc13e616730f758226c73a2394aafcac59743e16171b3bcac7d6419fa0b22b3cad1654e42a09290f4994c542e36089b0b9982acc166608ab2ba28322c3c1a0853046c96c543eb145958f498364c2f266c950b9185c6c3e36089b0b99822cc15660b3304f98272c14d61deb05b98202c16d60c8b0b95823ac73a208d90fac9c714192a4224b64ac59743d260c430f69827743bd60beb0bf587fac2e6608b30559836cc3fe61f0b05e58572c3be609b3046c87d6473a242250fca56c5610021e6904c082884cb1153158b9182c8cba2a1dc32d52574563d264799390a82d0c742e1ec3048d965142ca559158400859742e36089b0b9982acc166609f3064585cac4b0208d90fac82bf41232696511405685611b26c150fac52856127e4414b90ac597413ba6dc50ef585c8c2e6673a4b60ac20042cba1e6905de8ed44130144158494880245581581585f887a4c802a081d049f880242f394015a47297794156e164f0f9f91f94187d57e58b7596e6413d547e5844a826fc3d4a6be5a2e092f96b18273e59b4094f96184e54050f6d826ecab815de58f4997b942f2659e53172557967d4a1722b2f2c77ac2f363b88bcf2c236ce34959e59ce88fa943be617f30559836cc83cb17eb052d8ee22bdcb1e93367298b94714a39d104f985fcc2e660db305758296c2ca61fd30bce58b964a121deb0bcd8fa9477116ce585f887a4c1b4a0ba5049487e5418560db30af58297291cb165d0f499699440120a5d2a3285e4c2f3a53650b99834ac1236171b0b9182c8c168616bd0f2682bd2a6cb08010599877ac92ca089b05598322c2e5608d90fac915962bea09f506909a5962d820980a4b2c59742e460b23333282acc16360b430f5e85af411b237510afa599962cba0c8b2fd282362b4cb08010b2e8775417aa1e5f057a834ac2e5617330559827cc3dd632a4aa32c597473a238a504f9877cc2e660ab30f8585c6c2fd608d90b9197e963d7a09dd067e87d62ef4b1e5d3dd28264acf4b0a250b2f51e9613921688bdd2c7a8c1b4616acb5d2c31cc43422170b9d2c246c168553a593d08da02c74b72210b9550e963cba09930f1187a8c13460bdd2ad2c360c192565a58600857c42b821ef0acd2c36c43de169a58ee682832934b08db0afd5c6961af60807052c823e2834b0c0122e09cfe46d021fc70b138236c17b61f3b0eed88042b54b165d0f5e8310c11b257450b9987c2a854b080104c082ccc3e6617330459833cc3ee64fc4a252c200413e615f30ef985ccc11660ab3067987dcc2b960cb3192f8260419824fc4ab92c597467a21e92a392c2acc2fd57b258678915a418b96b25863992c962e661fab0fa654c961002165d0b8d87c6c11360c9b054d85ccc11660ab30f59836cc166609f304e58202c191609eb04b9823643eb22ac1045495f14c04a0bf10b2e96094844a1e0915339b7143d7a0dbd132b5089610020bf1042e857242d12325f04c0833043e821f48bc12d2094100158258400879dc904b1f910bc887d04d1716025840082fc41ac21f90afe2c319c174e352aa7e2c5dc4128a16b0abe2c97443d2567c5840082fc418a20a510bb88335a978b15f114f082ec41a8163c584008597411525dc5900482172db8b08010b2e85c6c113617330559877ac191609dd045482362e38b08010b2e8277418861e6905de859a41b7a172304c08326c1a421eb31140820ac3f2a08e51f52827444dc942c58f4987f2c11361f950f6985c8ae98b165d0f499b514918a178f0ba785d748a8948c58b2e8802455827d452ba285ccc3e16171b046c87af42e4557458b2e87a4c3bd6) (ReplayFast.packedGroup 6 0x1df1061887f445a1148dd8f2e87d6c3bb608db05ed8369c2c4e6f5dae8e85a4a9ebb171f3baec22543cba695d0b6a9f574ecba1f5b0eed8236c17b60da70b1391572fabb1e5d0f9d82aec11b60bdb0fe38219c8abb0a930b498304cd5f1695d860087974acba765d0f9d832ecfcbb08db0aed87f1c9cbb0cfb3a2e5d976e4320c00ab2ec79743eb61ddb046d82f6c3e76177b06d38589c3be21fd9057487a141a7a0c1306495d1763fb224e10bec5917615760bdb218e5e1762cba1e9304a18590c2ca62b130bbe9ce7416b6175b045987acc19560c6b1c3c59e763bd617eb0b9982acc15d61df314d25ce762cba0d7d1fcc58e762cba173d065e87ce2bb3b0a310418896229b3b094304e95d6762eca1de10b9c596767e4a1deaa2cec77843f22599daae6879cad33b08db0aed87d6c19f63cf0b0cec250c7751419d857b85fb43d5d5e9d8f7385fb43ead4e9d866b85fb42eed569d8b2e87a4cc53a0d2304a185cf42ca609dd060a8fe62c53b165d0f498248c1afa0bc304ee8594c3e7a1f6504e95127617e20ac90bc85627615da080eb44ec59fc3dda0b0eb84ec2fb42bda080eb04ec27b42dda080ebf8ec200417e21ee106a48260418421f70b38ec5ccc1a565b78bd8ec264c150e0c67178882f12e63b27a10b3354c762bea16bd0b9150c763cba33cf2e8ec358c2ec658b8a68ec225416aa0ad53af659476112a09250692858dc17ae0ae504c191872a23b08fd04fa5847640120a5ca08ec7a4c2f363025060a8594a9c3b3665044a5d8762e6609f30b4459876cdda3e30a30ec2254173a1e710b12824941a4a09370b1b82f5c3eee176905fc82614160e1707046d82b6c18ce167b0fbd82e1c174e22610b9487764152609c504ea5bfb68bda63ed042e5dfb62d8e1ec7046d82b6c18ce0ba735f6c89841526169305b1978b2c7db70390b9982ccc13e61deb18248c322ebdb08950f6a8595489d945ed8575827ac2e661eb30ef585e6c19363b88b0f6c2fc417c24b390b4457bb62e820980b776d9cb4ea9a45ccbb76d18d4729556ed86b188ad2cddb0aeb0f75827ac2e660ab30f59877ac2e560c9b11e050bb62cfa2192be76c2ccc196609b30b9982acc1b66171b28ea513b6105a5d6d247687f5ad1db0ab534d2523b610020bf11ad896db459a2179b042d8296c2e660ab306d9831cc196617f3155856db610020bf10b8d82a6c2e660db30599827cc5f615d6d8b1c96234136e62ad22d682edce0da710d0fbb82f5c567e1fc704138309c11b60adb0f6d87cec2bf616c70ee387bec2cce3b530f6c82764563a09930b9182c8c108616c30bdc87ae41472713534368258c16260cd30f4e829b2d0db16ad04c682ab2e0db1f773dd682f5c3c4a16370fb182e142e0e0adb061d822ec3cc23b52bdd6cacfc3f8e0827046d82b6c3e760b070b438ed4c3db209d90ae282614126e0c250b1b516b61a1a56ad0fbb9eab417ae1e250512858dc126e1f630b0982e14178a2c65058355ab6b7ea0bd70fbb9eab6567e1fc7046d87cecfd9a09d91da958ab6a29a4cad05eb933d4b7ea0bb6a656c79749b9a1f773e5c8ed4c925a624125a887764871a0adb04939ce34bc5a0d3d05498200c1b4e26430b3659cb62cba742d04ae914b410021f1b044d82a6c11660ab306d9858ac2e5609730afa87e4411820cb4a296c5974164608fd31d2827d2925b08e9056c938b411b60da70549978b63cba4b5116c1538b63cba093b040382a1c2b8e1fc70ae2834f4126e0c130b3687dd43bfa0d91047c830dc17ca70f8ba16c2004af9a171b044d82a6c2e660ab306d982ccc2e5609730afa827d42f221f91046085884130157cd8b9182c8c4a12165d0f49877ac2f3609dd0b5e8310c2bea16530b9587f4cffa94dcd85db9cb343eed55cd8f59827ac14b945cd8f4985c8c164621a50f2199b343d8661cd8b299651472117ecd8b1d857ec122217b904219d5342e4566cd8b2e87a4c13ba57250ef587f4c6e4972cd8b2e87974f9723b533aa685c8c164621a504218790c2d8637d1061b94d3415b208e93ba68236c100e1fc7047c834f41a22097d150c5dd36173a1f870b6385f1c1b4e1fb50b49832b412c61f1ca9a6dc03415b6438d0fe38236c2c7615fb30065d53610020bf10b8d82a6c2e660db30599827cc12e642f4a8a6dfc3417ae444d0fbb9f2e476a66a8d32c68236c2df60a870fe390e3415b61e3b0efd85c1c122209850b5c858dc14720c25049b82a642b89644d851c85ae2889b1f770f2e9f2e476a66a8d32c68236c150e1fc721c682b6c2e0e092704c2858dc184a09370ae282f143ffa0d3d39c6c7d0c176a0b630f3e50e363cba1f7b05d3877642d260a930ffe8a152cb1b1e5d04c985dec160e0da70eec826142d260a930ffe858dc12c60b63069e83094184e09370f6d8204c2cce0cd2b546c79742ed20ad90474858dc184a09370ae282a1c2d0e08db056d8369c104e6ef90549562368c1a0bb7055a95434de1a0bd7267a9fc363c4a57f50fbb5bc363cba16611da987cec11760cbb046d82b6c2bb61fc70f63833ec2c8e16ad0fec85f64101a167d0401834f2aa1b510d388682f5c424216610fe38c28476a5710d8f2c933d2a21b1f771b408260c3f8e0bd7046d878942d8e560d8b1b87d8c2d59460da406930343eee368104c187f1c17ae08db0f1282c1c2c6e1f6305c253036c81a3b530b309a032c81b1f3b046d87f1c4242680dadfa82f5a901b400d0fbb5c0363c761dfb3006c24442f71400dbe5c8ed4c2cc20bd72dfa87894afeb16370fb182e145bb61692adfac7a4c40127af535d285ccc8c6a5f950b9182c8c14861e43362a95c92abeb0a430f21883428beb08010b2e85c6c11361733055982ccc3bd60c8b0b9587d648caa09dd048c82bf413021e3511405ebd610020bf10599827ccd74a42f4a97ac200417e242f58bc887e44ad820be11028533d6180208950b2e879741a1a0aed2ada8280c16060d030f019e9d4daea1ea906d48575c2c9e09dd0ef5929d42e660c2905aa82b54ab820c730b5d8236c3f22))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cc2baf1c2fc43f220c730f3985ccc3d6609f304f59a8e44b0151e3840082fc43fe251233cd1831cc14e616730f39825cc2e6608b3055987acc1b660b330bb987a2c1896164b0ba58272c3c5608ab0fd5877ac2f36080b0f2d85bcc2c36082b054d97e8c92c6085d30b19dd8c3ea23c50bbb1c2004112a1e930fa485dc42eca08e506b28308414de1653048f85fe42d620bf90bb485f4c81c21dd8b2b1c20042ee21f95061087f942d614963842e9c98cfcc661638f4a82dc43e917e6385f8859743d26177105a487e54186616531ad28d8544a320d7d0b815c98e112a1e9306b8825c43e92176504728359414de08390b298247c2ff20bf90be98c1942ed209ef0eec82a6481c20b9eafd1c200417e208950f4985b8417c20d490ef085d243dc2085d0f06829bc1072098105fc9f48c6d921f950bb8830cccb470cb1147285852f347080105f8822543cba1e930bc887e442dc20be106a4877842e921ee1042e82efc14de0bf91b6485ccc19e6090b04a582f2c1836171b0b2d9248c13021f330659822cc15661f73042d9f48c3f2a1771061985ac42ca616451ad282d342e0609690691825f4120a0843069e8247c11d2738d057298c8e1a4e2ae10bdc5f48e112a09250b128247c173e0ae50bb48584c93061dd9054c9fd0a92470801361183002a2470801060082fc4112a0aeb0f75827ac2e660ab30f5982ccc2de61e730bc887e441a921de10f70829bc13020bf93611c20841842171106a085dc413de1dc10b128776415320b9eb811c2974a0470aeb04f585ccc3d660b330f399af0a9f87161326615df0ec48639090b9982ccca786599d35e1c5e443f2265693f8e54f0e10022581054e831743dd609eb055987acc2de61e730bc887e44893a51c2b4e1c5dec87ba1692b8e1c2b24a3870b112f7687dc28387080105f885db48d86088106408358412ae7302a361c200417e2758325a19b30c150216810628829443ee2659d2e0c5b30ece867342a661c300479c61dd90ee0835043e421fc5054385a1ce18708db056d8369c14ce2560bfa1c369c174e08db056d85bec3bf6644cb3a1c20042cba1dd505ea98e942de94b438ba79600ae687604331218297415d616eb0f75827ac2e6608b3055987acc16661deb05b985bcc3ce617910fc89a90cbc86178f2e0c5790e10020bf10b449f20c15927b250fb8824942e820bd0b521c2004848617013f8e5490e3f1a5a18b121c942413e5424385f887fc4b8870a5d3621c2fc415d61eeb04f585ccc15661eb30bb985bcc3ce61f9106a49dea2c087080105f890a0c2f1e17011f1882bac3dd609eb0b9982acc3d66177304f985bcc3ce6179136c187fc419a277a8b6c1c2fc419221688bac1c59743d260add0b6e8314c14a61e772b415260e112a1e5d06499b8f41ac617630b6a88ad41a7a0d990eec55a0e14ba0aeb04f585ccc3d660b3304f9879cc61915283844a85a94c881428393a297062f907235105f85720e91060b2f0557858bc3e5e1fe70eeb85c3c125e09cd39fe5220e112a77030ae782f7c3bfe090f05528e6ec698a17febb81c200417e215cd29818220419020d6106cb9cc0e58925c18a981dd40c3bee0a0f047b85fdc19ae73fd04075d40e112a0aa5388187b5c166e0a771cdd8d3142eed7103b70187ca43f1e0acf1cdd8d314179d6e03ac019400c134a084f0f2f87b7c2ebe39bb2e0c85b6c3fbe1deb0f6d9a4f456c217330b338307c179622611d0b83094748e169eac01c24fc2f7e2ac117c897062a0077ffd0b279cff4129d7ffd9cdd87d6c11b60da73dfe821fc3ebe34c50b3f5eff6e7fa0d5f0f9f89b14137d73fdae0c877ac2fd61feb0b9982acc1b660c730ef9826cc79a965fd8597824bcb83179fd86818780c16060c7f06cb8793c3d6e7bb4a0fec797413261e3d049e87c8c3d4609a305d18355c12ee0b7704e78777c157e0aff2bde975f42b9a09f90494933f617e2537d053f82c0cb83216af0fff877ac2fd61feb064985ccc15660db306d3831cc19e61df304d98236c3eb639bb068785db4cf3a637d1b0c54df6477a597cb1bec7e44fe3a47a4bebec7734f7795d7d849485b34f4fa0d0f04fc979f4a2fa0d252cbec7ffc2d5e497d8649956f4c641517da0be949f4c641417d8b5788024eb795e7d853f85db4ecf94e7d869298472ecfb661d3776559f6112a0ae50bb483612f4fb1e7104fc971f42d5e39bb293ec7d6c11b60da7064987ffab8fb0895303e878943ffe0c9f064982e9c15b61707247682dbc15ca163105c2581f640126ba5231a8dec4b7ea0b2304e199e52af7b082535de87ffa8f7b1ef9308e5eef612ea0ab50bfa5aef6112a1ea50b528343c2d5e1e290f7c85734401223bd3adedae94edd955bd9d608369acb7b176304f487d0c3cf959bdaae095372d37b1dcd04ba83032e37b0895205e87972c37b35130669506f6180208950f2e9aaf4dc7a226106998319c456a08db0bbd9d172d57b0c010f2e8369cfcba1fa6b15ec24a4ec7942bd844a879743daa0ad52ae085aec137608db0f6d85dec1b4e0c270fec85f64152642ed0b49502f6d67a1ed52ae085aec13760bbb046d87b6c17b60da706139bd72d67b7add113092374b9ba1e5d0f9d8369ca9ba169304dd82eec2ec60d630f6d82f6c184e58b8b49ec5b6c722248dcb89ec8984d7b9513d8fdf85984115d413d85eb85984136d5e3db04e9a272dc7b16932b7696f72ec7b1e5d04c982e0c2f061f83046997774195d4a3d860087974faba77dd0f17910f411b61f5b0fe396f743f4e15db272e510f61802177b06d387f642d265bdd067487a142c4e09f105ed85ec43bb60d40bbeed57045d2616bb0bb18236c77c55bdda2ae87972d7bb0993054985a4c3fc60d63066950f7611b60c671130577766a320d1116fc537763cba099327ae9dd74123e0a1f2ceed5014698a46dd0f9d82aec679e08db05ed8319c10ce2261054987f8c18262544a36ed3be418017add86338599c12ce08db0f6d82f6c3e7616db05dd95372b9bb08db0b5d87f1cc8ba54dd860085fc42be2) (ReplayFast.packedGroup 6 0x174905a4835942ee268ab2255c260416d21e2106ac5a2ae10020a010f6085ac412b21744a055c20043f2a16153a70826043dc21f510fa459cae3bc21765065c5ecae10021723046c87d64da560b430bb2821a43f2a325f04c05b4ae1a86431921129ea62aa570aaf044a928ac18fe17ff0b818260c2d4a15ed20e098c84d4566fb325a898904ede64f5104b982fbcf4570db3054d8b702d45769990599528ae2eda0a5cb915c306c2c361e1b0b9982acc3d660b330b3987bccede5542b8f498594c14c61fe50ffc82c12d0570801060082fc4112a1e5d0f4998acce0463e3104b69c7cc14064c0b059987ccc196609b30b99822cc15660db30639833cc1216094b05e58306c2e36165b0fb98216c3fd61f9124c98c9442dc21ee10ef082f841a921749068885dc4cac61f95042e85cc418421653044e85ac415a635a50fc682a44451216450b81825a41a46097d04828210cce96654b041a830d41a5e1e1f0637831b47b0a176905728571cae9749a50bdc59d2e18021e5d0f54826a41b5217e70aeb8313c199e1f0f064785a3c4ee23d850afd8236c6d41654bba459392c17fe1fff0fbb87abc2efe1fef0bb79a824d6163d851e2a8870a9c974e8b044a9162c889616af0657822bc3c5e172f0617820bc3f9e0ab5065287d8c2bf221c30b5d8ba4cc89708db183e5112e112a1e5d04c985a947b0a604b04d18e38ac097578b0f2e8264c2f061f830fa98234c59f1578b8bf88264c87166d8b050e87874123a1e7f29c5c79bcc71738c30af750e2e19be1faf1d2182bbadb176441115a989049ea241bd0fb75162e2fe208950fc4821242cee0b7705eb858dc3fae16a51ec2989045e914e8b860085fc4112a41fd3d858794416a21f890424859dc17ae0bb70b1b85a94b9171f63055a9dfb42d59748b8bf8822543cba0c4905248795c2eae08d70bcb8205c122e0c170b528f61415ca22b50bb485ee41a7a4dd339c65ec2e83fa750b3585c22543d5e0a9f0bb798c847b0a0ae50bb485ee4934a1f5aba85c2254f2160ca50b52830baf2171e5d04c99f82c2f061f830fa98234c59f20caebf05c7974f81663210fd087d6c3bb608db05ed8789c2c4e0d3d05b187ad43cfa3ba10574836baf81708af0f1788ad4f5e54c0b840082fc42cba1e9337d99dbcc18e60a730b39879cc12e61733045982acc3d660db30f458312c13961e2b045587eac3bd6179b0405858ac13561e5b0b0d820ac15363251042e9a7cc2ee20b490fa887e54d0e60980b4f9c7a4c12e249b2b8f9df3b4df6676f320f9c31cc12e6173306d9877ac6f1176f385f887e44b5660d490bb85ebce10020bf1044a879743d264973059987ccc19661733045982acc18e60cf304858252c17960c1b0b8d8596c3ee6085b0fc89264c2dc21ee10ef082f841a9217490fe785cbc2ee265630fca82ad4184216530b588d694152222890b2285c0c12d2082f0691825f4120a15f9042198f4a92e7080105f8859743d267bb337d985dc41a920b490fa8821743f2209810639829cc2ce61e7304b985ccc11660ab30f59836cc2f36162b04d58796c2c36082b054d87e54d0e70c330b298d6943e221703045a835f4570e2518b7d9c33cc2de617330559827cc2ce64b32bdd9c7a4c12e25ab30639829cc3ce61733045987acc3d160c4b04e5878ac11561fab0bcd8202c1056085d24d9d064c3f2a08010f4987d2410ba1ee10ef082f8418660981041c87834184265a2ad59c20043f2249930f7083084130162b3840082fc415d61eeb04f585ccc15661eb3059985bcc3ce61f9124c987b841a920981061085dc281670cd7069299f12be6773330eeb5bccea6660aeb04f585ccc3d660b3304f9879cc2b9a4b33931c9264ae66734c5319054cce17e24f9329a997e4c2d1209f30ef985fcc2e660ab306d9831cc12960bcb0b8d832cc2fd60a5b0ae69264c3f220d110b708d314946556338b1282494103d46338400833c415e20c212f76528ce100208950b2e879743d26632137c982274efda4b512ce99d74c3f2a0c330b2987c44169a4f79104282a446f060981069187f3c2e5e082f04ee85d043e8208430b6982ad42bf2097d044298f4e1a7a0c2f04f482b94c64665bca6e9cab841a4d75d38f4983274169a16530f698348ab3a70c010bf8822542c4a09250517830bc2c261f6306498369c174e08db056d85aec18f60a870ae385c1ceea678d30f2482c742dca09310b9787e14ad821dc11880820841a8178d386008225414e209152de8829b4105208a1069682d541a821dc10fc25dd4e18027d53053896f44ad2608a10efa835042b821eaca9a9cd314c6423b71057b5f54e180217f10b2e87974698a63210517830bc2c261f633bf692d4419260da7046d85aec3c9209310f5682ad417821eb50b97835041a7a754d0450825f473ce2b130b619094e2e7a0d22be29d264c19e23bf10b395314e10020bf10fca82f2c105617330f5982ccc3ce649930fc882b2416226d1304c057e4e153a6f938ae6821729f270bf1192885fac15661df30b4482a74ed256b9386238591c11b615db063387e9cd7d97d9384949ea4c16060c7f06cb85d7c187e17bf0f2787adc2b9a23bca4c9c57342f21719386ac8dc241209619385b483562832708e51c325fa4e11b60adb063382e9ce27976938b6682172ad270c930f368990c1b4d7a93844a9720c2b9a41c3063f8365c2ebe0c3f043f8253c2f7e1f5f0f2787adc165e77c30b3f94a0c2d4a4b5131209478c8e2617910639879cc2e661eb304f9827ac5f922580a389c200417e275e30b709004cca26258104e482b2416225d393689c20042e8217713fea85bcaca27080104f9877cc2fe617330559836cc19e6094b0b8d832cc14b676130ba08f142ec2708010600822542cba1e5d0bb88308413020b4104f087d041a820a6f045082fe43bb2176904748247c1a7a097d158985cf43e7a0d23044282d94b3a940138400822542c4a0b9f0b099f78c13de08910b88896043be60ab306598260413c20a6f05fc9f48afbc708950efc82a643c2a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b93069e82d8c3d6a0c930406828341b4e0ba70bd3825d411b60adb0f6d8319c2e76092705b382b1c44c20cd305e6834742e8615d30f56879f43dca1e510be082cc2aa8f1e5d051e858f43cae527aaca3c3004112a1e5d2e2387aa413520ba906278333c2d9e1dcf0f8785f3c131e0b8f0fb1833b42c266c4704a78260cc48f76872823835543bb15c47bdc39b11e2eda7786a623c5fc42d760c7b041487922888f17f1044a85aec150e1e49048a87f12a08f177b067d8236c2bb60c670fd3889843e257787852e82004a046170136215ee1e180217f104c999a1c10ca0c6505328325c3e6e0b5f0faf820fc3c5e0a1f0f4f8260cf30f16ed0b0987d8c1926768706d3833a411b61f5b05438350413321dc4bb43c36145bb60c92b343c5974b6761f5d066e825f412ba74870575827ac2e661eb30599827cc3ce64b32ba43c7a4c14ba085d04b682274eef617330ef585e6c2ca609c305699c7ece1f27b07050182c8c6092303f0f7087e42f60f1e5d04c99341c3c7a09a30bab82ddc2d5e1fff20fe8f61471c54d078f2e8264cc3f63d85345d9581c2f061f830f2b859dc10fe0bff0f8f8217c3bde2f990b0987d8c92f956078bf882254132670070fbb8235c2bfe176f0b2f87fbc153e17690f0a82a643bb2177b046d85aec150e0c670f248334c14e24034b803defec2e3e1f9f0f37857bc3ec617690b0982a6419261dd9124087e9af7f763fb048b8305c162e161731208d0eac7f7089522fd826dc13de34c505cf8785415324fc336c5517ee180217f12add879441aa26fbab8fdc250ca3f75b6d0691587ee2fe208950f2e82cbc195e0bd704578205c1a5e0c2f051787abc838222b50b0987d8c1a7a459106498369c174e08db056d85aec18f60a8739c885c1c3c925511053896f44561a09790698877a410520b550fc25ddee3cba0c730b8d87e44932616e10ef082f841a22673b0421994d415a609c305918280cfd760a91233d82cbc195e08af069785cbc185e0a2f0fe787abc156a22b50b0987d8c1a7a0c93143e996f28cf709931ec29a2ece916627b0fa9949ee2cee62bcb13dd21ec3eee15ff0b3f9ac2c2ede165f0ff785dfc6b7639551109825d457b9487b860085fc4ef7647bb0f288354410926fbb85c4994743fad77bb8fdf829bcc4827d22a3ddc5fc4132655bb050e87874123a1e7f0f37857bc71860ab5319085e346a121f5aaaddde6ecd27a632136c55e6ee112a56330fb787854153216131a629330cdb157ebb844a8797413261e3d0f518268c1aa6175705bb85abc3ffe0b6f064f933f419260bf9057285da471c61fb93fa15d2ee195e08af0697830bc3d5e1f63250c5a2ee2e7e08bf0f5f836fc18de1e1f06cf87bbc2ed21613054c8f38c3bb1673b8b2e8348c1afa1722ad9dc30042fe208950f2e930ec3e460b5706bb85afc2dfe1dff063f85ffc155e089f062f85bb4130616131a628f38cc6423cf10b6a83554dc7a0da705d38236c15b616bb054387f1c2e0e1e492de8826641b320cd906a0834f42ec65410a61dc59743d2656db0bae9bf6c15d616eb04f585ccc11661eb30bcd8796c193635a50b295bf6efbb673db059185c6c1536173306d982ccc13e6097325995cf6e2cba173d0f9e8995c1a457ddb8b2e9876c12461f3d32ed85ccc9db565db8f4985e6c2ca609d30f2d9276e451208b305399264ac3b74edb0b99877ac609222891b7253b6e18e6228924c955b6e2cba72db04ee8ac4c3bd66adb8b9982bac6a9572db8400822542cba08a9065482aa417ce09d7052787d3c159e09cf05e785c3c1b1e1e8f0f279626c2dda09830b098d31479c663211e7882fe4111e1de10b9c87e2c116616eb052e5cd6e10020bf10bf8822542cba1e933c8d87ca411520ca9055485aa417ce09d70fc78293c3e9e0acf0f678273c2e02175d066e92a6c1ab21f0b04458322c15161733045982acc3d6617730bcd87e2c1a961e9b0f2d859cc3f961eeb044d87bcceb3a1f9124c98f8c494560a5d044785b8417c20d490ba48793c12da0d4f048285dc4cac61f95042e82ad4179e16630f4785ac42ca63bdd044e96ea43ec609d3057282f9415a60b23042182a3c140615f9234d8236c2d760c670f249c4f4561a0ba70f748f9928d371e2706d3996f4bc5a0c92a54dc5c3cb1365c42a94dc7f642ef61f7b046d82b6c2c0e17070602959f2a9370a5d0f7582acc2c361702ac4dc225412da176d0f2782f3c2d4a098325a898904c882632127a882a3c2f86731b0b998312c15221678a58dc2fe48379731b860d85c6c8a35631b852e87bac13d60ab30f5985bcc3ce60af106a487e428a37170305915e46ee45662b31f18928acc036682b051f87efc172e09b7043f8253c3ebe0a7f340d82cbc112a702338f9825b414064c0b3d49859fc166616a5322085ccc96a2624127a8831cc13de581b85489264ad037702338f98c9446a224c0ab00dc300417e208950b2e87a4c3c460b9d0f918228c194616a305ab835dc2b9e0bdf0b5f85bfc3bfe0d5d0fae82e4c3f260c7f0bff857b4aa56646b0b9982ccc2ee609f3062585d2c139608ab0fd59beccede60a730b39879cc12e608b3055987acc1b660bb304058342c1a360c8b041582a6cf6560a0335d58348c1086516b0f32832542e920b4906b285d9410ba1771044f835bc1686089d0b98832943ec60d0d0fc69c3e483826b9305f7857e4e2d60b41345583504146a0b750bfa95a4c179a5e2d0663827a415b6700cb8b5d12ac1001516b840087e54f4d60be106a187d2411a21f5104c082da464be0d58bd35c20043c1a0b430ef087d243ea209810f888945ce9c20d590b0a878e42cf1546b932682002c8d7080105f8831cc19e6090b0f858252c17961f9124c987b843bc20d490ba482c142ee21f9505b483084854a0d58b5d5c2ccc2ee609f30f4585d2c13966fb33b79829cc2ce61e7304b9822cc15661eb306d982ecc10160d0b0fc5858ac13560d1b0645820ac15367b2b04919aaac17c2085d062683232d5571735040082fc42f860c393395902ac192a) (ReplayFast.packedGroup 6 0x1627046d87b6c17b61f3b04dd8776cab82720f04f695372b41f1de10f59879cc3f21720f844f827b4d88a5c0f06128317ab81f4bc506005b03e3ce249f7041285894124a17ff062f8227cc01e5682a407c5bb4d27a41bca807c36743c65600f844a825b42eda0c7f04c19890496a264410fb18584cc6420c93365b906f41b4e0ba70b72824c417f208db056d835bc2e0e5b6d0fc282c8c19b20ae90b618e79a93ef0bf1044a9addc2ffe16a5267b825b42eda0c7f04c19890496a26441319093d4417de7cf70b44827cc2e6617c3398d5f3de112249933d15825ca99ef0bf1207b85a2413e61df30b9982acc18e60cf30659943de3f22463324c9503de17e24777062e9ec9413d60ac90f59879cc9325477785f885b2413927c52b5bbc2fc496ef1ff139bbc252483ad53778f2e8264c3c461fbd04b18360c13fa1efd2de885a1c130e0adb05ed8299c178e0cd328bbc36743cd96177844a8797413261e230b5d87aec13760bbb046d82b6c3db60bdb04538369c2d0e090704b38898411261f630fde8258c100a0d830669827f41a2a1dc4ac3bc22543e4a5076a43bc235c13060816a83bc245414e25244a03bd8adc2fe17fb7844a82f3c2d4a170ea7dbc23a43ed228e0abdbcd31496a26b93060085fc4d1da080d365487ad4136a1e492f1683504133a0c712b498258ce06d65b7a4db8264a8b6f0c010bf88794416a2560ca4dbc311c2c8e08db0aed8319c3f4e2261054985a4c3fc62254ab5bc7d8c1b0966b785ac91adee4420c8abd5bc5f641b32099913c252ade5bc60894b95bc369cd33a1fa6b15bc5aec150e6798be5bc2d8c3d6a16acb65bc22543cba161322c8942dc19260a9305b185b541a7a0d990bec542de180217f1044a879741b4e0ba7046d82b6c2d761607054385c1c3c920a712de882f1413320d990402835041a7a1f63355e834c43bd20d550fc2514decfae739104bc9311ad26f09a106a0524de18021e5d041a830d4117e0d9f0b09821b42b8e70c30ee3558de2fe208950fad8336c2db609db046d82b6c3db615db06d385a1c13760d07054987924100a1e551052510de19260da7046d8319c44c25434b81bc797416c65e2d069e835d4e382080d05ed82cb4178e086cb3ebc5fc43cba16132a889ce4411b60da7064982a4c16c622611749834f414ce1e4906ba82b6c14e21dc70f365675e11a20d6505829c75e2ee251d78b2287e52c3af17a904425075e3d26735b041282a543d2a0d250b1282494b28e1f930ee98364cd88e62d6b96bc2d0c3b860d22b16bdda5c140640d7226b9235c2d5e1e2f0f5785bb4dead44d78faf829fc2cfe0ced37ab5235e13061fff041f823b4dead40d78fdf857fc130608aeb7abc2254baae094f051f821fc2cfe0b9f048f82cbc2c262b3f0fe387d8c11b64157199f5755e112a5e570657834bc3e1e0c2f051787abc6d0216130fe39d2ec11b61f6320abc34cc1b4e0892af2bc30042fe208950f2e8264c13060c830f4182f3c2f9e0dbf05ff87ddc11ae165f054f834f43f8e082706138589c11b60adb0f6d82f6c2ef60b070b63820ec2d0e09bb0b338776c3c920cd331908245414e20ae30f729fa5c3f8a15c530cb85dfc156a0d1d045687ab41b5a0d310542835042bb20da105fc834442ede3a330ef08c12417216197bbc382dc4cd4d7e97860085b6413324e97b7e387e12ed2f0c010bf88264ce92e0865063282994192e1f37062782d7c3ebe083f0f178287cf30e1e9eba4bc5fc4112a1e5d04c99ac5c3d4609a305d182d4c2eae0b77053f87ffc14be16ed06498369c11b616bb054387924122a20a4b58bc5fc41326778704b682dc4cd4e5117050e878743f7e15ff0b8f87e7c3cfe0ab50fb18584c115a354706495445e3cba0993373382f3c2f9e0dbf05ff87ddc11ae167f0f578597c153e177f055a9e05c15c616e306698319c2cce08db0f6d8311c2db60c27319094f02f02f0895307398c84fdce67e7046d85dec79e235bb05fc87fbc2ede0bc3064e9971acfcf0c010bf8822543cba09930b5d82a1c3f8e0c670f248334c122a0a710f7287f141b320999069e835042e860ae90698879f43f0a0b270aed8221afdcf08950f2e8264c1a2664e7046d87f1c18ce0d3d066985d0c15d21ee50f3e8249c1a4e0adb0f6d87dec2ece3cf10b6a95f1ac9cf0c01062385b1c101a0b7506d6835041a6216acb073c5fc4112a1e5d04c987d6c19b616db0eed8236c15b61edb05ed85b1c3c4e168704dd8599c2c4e1e4906698245414e20d1d0f569259c1a260d3d0ba182ba43cf949678f2e82f143f8a0a8506cc834f42e861e7cb733d2a9c112a1e5d04c99c19c2c7a0b830fc18795c2cee0acf065787c7c10be62bd0fb18584c91da0c9304b782e9c15ca0bf90bb482b6c3bf61eb8b833c5fc4112a1e5d04c99269ca14e0bbf05cb826dc173e091f059787d8c2c264b5106498369c174e08db056d85aec150e0c6705b38792444c20cd32de887b941b3257c7069e5269e180208950f2e87aa413520ba90f878263c171e1f630b099891acd4f0be12353c7e443e920a7304598202a954f0c010bf887974106a0c3504cb85adc3c3e0d9f0fb18584c19260da7046d85aec2b8e1e490538859b2a14f0c010bf88d314f78e67270f2882d442c6e5c8b05db59c9ecf8e161327e3830042fe208950f2e8264c96a277ed055a9f09c11c20ae105f38205c122e1f6306498369c174e08db056d85c9c18ce174705b38898419a61ee5068e95f1c2ba60d8d069e8210c11860bf506cc8300c182e16c328fd5f09e180217f104c998c84185e1f6306498369c11b616bb05438319c3c920cd32de88347411421ead37e3c34c41a814fc78b9785e5cc64157c78ba18ab92cf8f0a2f058b98c82f78f089524e38363c103e0937051782c5c837a0c9d0ee182fe43bf20baf04779971eb6da48ed05488348c6cd2785ca4e3c79742c2662c70aee835d45d266b93040682ad41a3e172f0bcb82edc7f4a1f6306cc829c419263385222358b1e180217f1044a8797413261e2305ce92d44efda))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d9f342f85b943de267590f9d82aec2f5208db05ed85d64150e08670ff490cfe11261e550fe2574fe7d4a593eb69fc20042cba3621047e8348413ba0bbd0bac564fe4e8a713f043f944fae27f40df052e544fe172e731eb09fc225c3dbe683ebf1fd28fc76e271bd1b4087f1c184e08db0f6d87cec137655c12e07528fe3bb64cc1349e548fe2cba3a1705e587f2c10561733055987acc3bd6574506458326cef2a09dcb41fdaf942ebe4fdf1d0b82f2c3f961733055982cccd95d4fdf8f1282894183e6d1f0b4f51f7ebebe5ddf0efb83494742e0bcb0fe585ccc15660b3329975777ec23a0d250f128783c13ce09f70fb18225414ba0aeb0f75827ac40123d310b9982acc3d661e25051285bdc3bd60c8b064d827dc2bee0ae505918584c2d8640df04079497c8ebe0da705d3824c411b60adb0fe385c1c6d021f850bd4827a42eb21fe91cf35037e2cba661f36cf57d7e141e2ac1069288022eebf1fc706338da0452c1475f860085fc4112a525f06d382e9c11b60adb0fad85aec2b8e1fc70633901dc2e0e1e491b4087fa4122a0a710bac85ea4dcbe1e6d229b82dd416aa4e96b72fc59741326089d06ce8317419a63d31056989e44a9821ebd2bf25497e112a08930649834cc94315c5f845d82b6c3d8d4c5f8b1887bc43e762391046d82dd42b8e166cb42fc22543daa55c11a528224ac0bf6b9f0b2e5017ef98273e538de57e7e143e1f630b1882e14160e08db05439ee7e2c261fb105e25ae7e14ba0aeb04f59987c2e661eb30ef58326cdb3f452d04ee5367e2fe208950f118584c3f627e450f7887cec19760abb046d8576c17b616bb0b0382a1c888e0ca70433879243fd20c932c3b85d641b0617552bac54a7e91da0c010bf8822541326431f398f8238419c20b17048b8305c2c261f632c2c82b943daa0ad504498369c174e08db056d8319c3bf60cd306dc8210c118617233aa685e5ae63f6be5048f9b47c173d431f84cb8367c3c3e6d1f8fd89f914b0b1751f860085fc43cba1ea905d485f9c189e0b8f04c787d8c2c621785058385c1cdc3f08db056d85aec117666aeb30fc59743dd609eb055987acc2e560c9b298e5487e2cba66cd04ee82c8c6dc21deab60fc59743d260add0b6e87c8c11460ca30b518314c14a60b570f3b835dc2b9e0bdf0b5f85bfc3bfe0d5d0fae82e4c3f26568f0f2c91ebcb3de096d0bff9b7bc9bde09ed23178243adbdf75ef26f7c3494f3dd75efa2f7827b4adde090ea2f7d6cbcf3df09ed0487567bebf5e7eef041285ffc112a1ea53b778edbafddf17ff2437943bc121e76efb9bb95bbe10020bf10b44827cc3be659cf0b9982acc908a0cf30f8585b2c1796171b06598aa0411b21f590fca9d90419ca09810f02878842ee150ef8f389b5bcab8209bb0f6d8309c6d02656f062f94dbc4702456f1aa585ccc16661773253754dbe13e61df30b9982acc19666faeb6b7c2fc4aade7f4f0b44555be8ade696eb2b7c584cc2ed456f84f5959e4b41e57e4b4b7cd52c2e660b3323378317cb0b2089f372783594be9e494525bc8e5441a95466fb7d785ccc2ee609f32537c5d2c13964859064a94c941646085d05a69264c14e61673045982acc10160c8b3c278236290df0d250512901bc121d606f858e87ab280df5b8f34a28317abf5f6aaf17e45bebe18e61f0b291a5debe19224992abd7d5704a80967afbe9a906928f5f5c2f3e57820941a4a1e25051285ffc121e089f062f96abc13da0bf122fc906bc15d609eb2b3c85ccc3d6657e504f9879cc78121688a0d7c3174dd5e683911c05babe2fe2094920ba858c4cd5f55c10f24826c43de15aaf94329aabe15d609eb15f885ccc3d664c792bf25f2bef65e64af04875b2be1916172b3a57c23648e5e1f58b257c5ffc76de09ed285785ccc15d67039062e542be1666522105598322c2e5608d90fac91cbc18fe75b53b6751cbe8aca0800bd97de4bcb65f552f0b9982cccaa1e532f840085bcc19160af10678823643eb20cc1374c554be17e20cf305758ebc2f25f462f11c0827ccb39e1733067987c2c2d960bcb0b8d9211415e208d90fca8aa04bd31462f84009488415660cb30b798322c15e20cf10fac87d44dd315c2f84008225412da45cf041285ffc76de0ca50f9287a94113e0c5f39e79cddc470209f30af9877cc2e6608b3055987c2c3e960cb33a7082364979f0a6904c05cf3e2fca08b124d085d2c2e660cf30f8582f2c3f2a08d90f0285dc28b9f48cf30e793b3ab39f09f30b9987c2c11b244a50fac5873e1a4a1e250bff8243ce37a089ea767d3d3cf59d76cf8487879c4d88a41752ae05eb3e112a09933467879c42ffe6c450f6a957042d760bbb046d82f6c1b4e09673267c5a4c15261fe31ca28ba4ad19f60cf04875233ece9e090f27a79833ee6ee23813fa7dab6c13e55f4fabf291e64e29d4f4f854e83244ae9f20df24c959d3e3ce217ff1a629f2e482ea77ed2ae096e3c9a9e598f06869c8e4192a51b8a6a7dce3c1ade584f044f9b93c8f3257e538a783594b9f1714f8fca94c941646172305a19276c1a356e4f86869c8e4ea9a5679064a82c8c10ba0b4d381c9264c2e660a730b3982ccc13e609cb045982acc10160d4b064583414f09f42250fac5613e180208950b1887d8c15ca1ef10bd8835043b820bc10fc285ab42e0e0bad056d82e9c19255b8f8f1282894f0b2089eb9c7c5fc49ef25f7911c0825243bc21e490fc8836c414e61ef104598352cb371598f8bf8833243c9208310f7885cc43f620c5f0bf282894cd0a2ca1242255a3e112a0aaf36078243c154a748f1cdd8776c17b616270bff8acfc13da34c4b647d501442414c8faa028acfae91f450f36879d43c2ffd448f8f9d8e684e11d588faa028d3148dba708f8f2e87cec19760abb19e78236c2bb60bdb0633833ec10ce22610fec85f6485da0a92a587c300449c21e5ca987dc6f4d88a089f06129ebe418bd6d0f8bff827b48769750f84f690af2aa1f0ab30f758a1928a1f710f0bff5e43e3c9215f10ef887ac47fc1710f959f87f1c184e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8a10f518268c1746175705ee820f43ffe0c9f05b79a17c15ca163105c2aaf042e0e08db056d822edeb81a8a1844ab2485d242b921054f85dbc17fe0ae30572b94842dc616310bf88797413261fb1639087bc43e7608db0b5d8571c3f8e0c6741a0ab5038e430c01044a8797415aa55c10b5d87aec13760dbb046d82b6c3db615db0f9d857ec2d0e16db0613827ec13e20d3d068982f143f8a1685045087e641a820a3904e085ae3ca4317f1044a8264c122a0d153e546e4863ec609630f8fbb903d24308d70fb18245b92430c010bf882255244208e106708795c1b021f81046b8245c182e163105728584c7656a181791087e9c2bb60a3b6510823d4b0b20895056a836e410861723044d82acc191679bee510c7ec43cc209f0f910c225411261ed52c2c648862fe208950f2eab0842c260a9f0bb782ffc15ca163151606b086112ad82106d787c7c153e3b2b342fbd7056c8208db6bc08369c2daa0892ec10c30042fe208950f2eb4f043bba1fdd05ff825bcd0be16310572aaf0411b61f5b0b5dbd7043c9208bb048a826c415b644470b8387fa43f0a17a90f7485d641a820c8b065082acc988e1eeb19726af063c461f3b04538369da68255a4e9e0c22550782176f0572858c5b18183c1844a9a17c7656f5c1046d8369c112617550fd8b5503eb830c010bf8822543eb616bb05439703c3c92091504d887f14cb4a8140f4e0c30042fe208950f2e8264c143a1e1d052b831dc199e173f047f87bfc2bfe160f0b8f87e7c3cde1f630572858c4155a16c70f638271c11b60adb05ed87d6c150e1fc705d38321c3f0a09e90f74834f41a820a1305d882164867da2c1fa6087924ab8209b17f2087bc411b608bb0fe382b6c2e0e84c0fa60c79742d7609bb046d87b6c160e0c274260c7e1413d20d13069e76306180208950f2eadd042caa55c10b5d87aec137608db056d87b6c160e16870b6d8309c3f0a09e90f74834f41a820bb1042c87f136e831fb10600879743de21f3b045d8236c15b61f5b0fe39111c2e0e1f8504f487ba41a7a085906a074d062fe21ef10ef8826c466023b70c1a0c797413261fc70633834f43c260cd2d6a0d111c3c920d3d06698200ca2edd5418600822547656685f0af899695c28208db06d38224c3caa16d51130938742cce1fc50f6d822849471e141860087d6c80ee8141845083503fc831f3b058387bc43d8a0b84f720e59056c8255c104dd94e9482e9b641a3da9dd653f0196418bf8822542c261fb13f22bf1043c92091526bcbc90411b6160704029ec73e48308950f9d8229c1b4e65a529bbaf1042eaa0a92fe20d85dc82e9bc41860082254a6ee09152b1b82a4c1a8216d5045091563a88317f1044a82ebc103e0ae50b18a410411b61f3b058382e14180a09070f6d826ec3c9255c12cd2641062fe216bb0b0387924ab820c0506d89186417099f81bada8938c8349af81860087974186a1e1f0b1885ab3af0317f1044a8ecacd0be838106d385e9c11b61edb0b5d8581c150e0c670bc38792444c2091504d882754178a0ae5040260e062fe2089506498224cc2ee1e550baa889843c924e1d0b33826c43db61ef105e28241c2c620804fcc0c264c44c22ae506696660611260c9311309cc746d0189818b7d827ec11b615db06d38799c6a55a1818afd877ec11b60adb2fe26fa06ea3e17ceef40c8024d74a8e810559832cce4698e81844d8216c16461723534085ccd5501a6818f4987c2cbf2a08d94d4087f4cc7899a818f499b2542ca5aa818ef58ee239503080105f8859743e5208a9065485aa417ce09d70fc78293c2e9e1f4f05678273c1202175d0bac87c2c11160c8b054585a2c2e6608b3055987acc1b6609f30bcd8352c2c5616730f758226c19d61f2b059182f3d3e0208f7069292ddc17e2f7010b4467c0617e208950f3887a95ce02e300fb80c217417e23b090ae490b13ce031e934580835b43c9e085d202f87f4c3d1e16530f1287b4478cd8b01c9808793c52960cb51d2064c0611ea1f6cf180c5a2546030bf1351c9264b060308010b2eab40411520ca9235b85d635a03b50104ff87f7cdfd9f5018f08934d36a0395010412984732a03427f0676b64034a031e930bc98214c3bee0d25291f764068bfe17f1044a879741326611d0f12828951402161d0f0e8333c2e7e08ff0f7f85c7c3f3e16130fd8829b42b8e1dc705e38236c15b60bdb0f9d8369c104e098711b887b542caa08932dee87f142ec65c44c500c30043cba1e235c008250413520ba9062785b3c3b9e17dd061e8263c171e41ff0b0987ec42f8a0a870b438236c15b608a706d38299c1b06713cdc00c5fc4112a099327ff971fc18ca0a65050f87a7cf73e16130fd882a1c11b61f3b06d388dc43daa2266a7ffc797413261e3d0f518268c2ea61757041e8327c14be41ff342f87ec446e20cbb055d8576c17b60ca7043390e928bff61ff28ff9c7fcb8fe4e7d06875c7fe9cfa0cf6a8ffd39f417ed61ffa73e8583a83ff17f1044a8264cb9fe161d0f0e8295c199e08ff0f7f98474144a1f9f0b0987ec414da15c7333f8771ab9ff1e5d04c99bdfc127a1ea304d18368c174617530bab9a17cc23a1e2505128327c14be1fb1262f5bdfe18021e5d32bf826a4175217e7062785b3cc23a1e2505128263c171e16130fd885f142d0e0adb0f5d95704b0b1657f8bf8822541326787f063282994192e09df308e828943d3e16130fd89ee7c150e1687333fc236c15b61f3b06d38336c104e3b711b408db142be1427f8b9b821dcdfd95c7fbc3f822fcc23a0d250f1282894863e1ff6bc3fd1f7cbb7e0c570fbf8ab0415d61eeb04f5880242e660ab30f5987894144a1deb064585cac19360b1f0bcf82c8cfc7e17bf0afa9b4fc13e95dbfb09f984743c4a0a252e9f823d48d6e79bf860085fc4112a64bf35f28238419c20b17048b8584c3f62529f2c2c87d8c91da0d1505aa82b54a4be0c1706d382e9c11b60adb0543877ec3f8a16b90ff485ea42eb164bf844a879743cae1ddd0fee8217c3e3e1f630b188584c3f62) (ReplayFast.packedGroup 6 0xb2306a6827d325a316f930ce78b461002165d0eea82f5415e9fcd1e9a883654152a0d257c688297359a30bcf04c18793b19a3768706498369c11b61f5b054387f1c961e1dc4c268fd944c641f8d18b2e82bac3dd609eb0b9982acc3d6609f3045587eac3bd60d5b0b958586c19360b23069185cf55ea208dd40a885c0b5ea3165d5ba883375eea3c1510b816dd462cba09dd0bbea6d43cea3080105f89af0c93261f9138e185a23b6a3171d0ae966d4617e28b51054eb2d46e6ee1688c5a8c5d34e73a27250f0674d4706a2935185f8827e481ee7377492860d461002165d0f6e834043e0209f956a8d03dc14ba0aeb36219a3c36aa30c0106068283416ea6450d2a8c20042cba08a9065485c3c3df20d58cca8c7ad451c1e95186a18348b52a309f96628725463cb21ef978a8cc945ffc1b1518afa827d41582092104c06854613f27376e0a8c27e4e68581518400859743baa0bd50b7a67946137639550f6d8309c42418e51a9f28acfbeca315ed20e06d946139a0b034008659462fb24b0f0fec6994613e61733067982bc3f4a31689040a87e53b4a342bd2c476694611b61fc7159f6a946180263c1512889b83e4a31ff90b826c9462f860a91046664946c4861688f128c250c1a45a2518fd8832ec2bb60cfb0bec87f6413320d9955c88350398a37023267b631462d9ad450fa28c7c2c1a5674aeea28c24a5ffc1945190908d684c641a4518f2ebe445b922175f04e6a0e443fd2099906cc82a6419de0af943c8a9e443bee1e29598887f7c2ef60cfb046d8576c3f8e1fa7069e82cf52c22173305e58e85c124ae391060f69e46ab829b910fef61e4618021e5d06338a1142ccd9b91913082fb52721ab918600879742dd217c1069e8a2842de193919888be843c72322610bb18584c3e258391844a87974132617d90bbd87dec11f60cfb046d82b6c3db615db0fad8581c150e1fc7063385c1c2f0e0cbb7d48824a413f281910fef88985e122081305098334c1a7a8b61744860646183eee910efb9703c17da1fdef748c5db4124a3a1705e587f2c10561733055987acc166616f30f39943dbf5230895061485954ab821df704fc85db43fbefc91060f82014124a15c51d0b85cc44fe21fcafe48c584c3ec65046ee48e14443bee1e290b66acc442ef60cfb046d8576c18ce1fa70fef889842bda38910b498f38c12c68340f448c7b9415d20d850b6282753e123089504c99411c1ac60cd3068a82754190a1dc4ff88c30043cba1fe904cc8366415320d41069e833bc167a16e906daa58442e660bcb0b8d8e85c124a1fdf060f85d8c3cfa08434588c5c8cce762b12d988c7f646b7617d95d0885ea419de1fe904cc83664183e0af91dd082494742e17af05e585f2c2e6608b34b0887e2c2c861f38c288d5705a221f9118600879742d7609bb046d87b6c2ef616db06139eadc3fb1d1118f2eb18443eb616db0eed8236c3db60bdb0bbd8369c2cce16270bec836641a7a1fdf0bf68e2432c23165d0ef58c5844141c6118fef85fb5f42345f92e076e8463cba1fd90bec8f3c415d20d9916d062846100208950efc82fe419de17af0fc89264c13c2171104c06f0462c4a0c250efb87f7c183e16614608c5fb4e379f411844a859743bf20bf9067785ebc2b86164304ee7e046947e63211e789cadc2ef63ce3046d8204c14268b613baf74046e13a0b0ec808c23b4c0be2464d008c77b42cfdc0118f769627300231e597ff0c2fc43d26830104b6baf84151209a5044b85cdc2f1e084f056f87b7c3bbe17930429a9404a47e082527ef87f7bd7c308956540a37843fda0c57043b8233c2dbe1f7f057f8ab04bebe09ff100487a943c4a0a25058f9b47c2f3d8de1c3b0b3b83ebc308950fd88584c14da15c70ee382f1c11b60adb05ed87cec19b61e0704c38edc4100a7b9f0b2a857c3a3c31fc50b3883503c3c316133dcf82a1c2d0e08db056d8369c104e368105496bb8615b60cdae770c2fc54dc27e350b446db8611d60ab30b3987bad4601a6e18648907cc932586e1853a82603f5c3169d042e6eb863d860b22ed70c22543d4a7cc0f570c30043cba34c532db92d441a825b35069e857a4789a0ba6e170d96dc101982e18f2e950146d0234c5236e87cec19760abb19e78236c2bb60bdb06338591c10ce2261040682a4c14fa2d82ec70c3004560217f0f470c26d43c62080d0f56832b412c609ad381b643863d26d5611658823642e660c690b8d97e541646172315408250d2ec18f618b9982acc3bd6179b2fea65d86ae4a08333ea269d863f52d561046c61d861292de81041282a543d2a0d250f12828951ac18b618f2e8264c3f8e0c67069e8338c19a5a3618b5d826ec177608db0f6d82f6c1b4e0c2704b38da04e2798d61a476ae583eac3176b72b0823abaac31f0b0645b95862e660ab30ef585e6c11362cd0dcb0fa705c2c2c461453099e942bee1e9f052f82c5c103e1f636a2078586180217f1044a859043c821e5106a887e242cee0b7705c0821043eee16370feb82b943ec60b85058385c1c11b60adb061d822ec174e3b533baf8798314c317f104c9b1185f8c20865063282994107e5f9f05fb7f186180217f10f2ea11843faa099706df8787c3fee1f630b18abe042d8e6e1f0f63711877d020cf6c230c225505420d0f0f078279c161e16f704fb87d8c15ca16134830741861186f980c830c30042fe208950f2ea26054302e3a10f6a82b5411260da705d38236c15b61f5b0b5d87f1c2e0e1e4905e4a2a84888e1f850ba8834c4cd4e0d41060785e6410b20a39069e87d0c3d71e3a1860085fc4112a1e5d4750b868411b60b0706d38224c19261e550b6a834cc44c26177270e8ccfc2cce1e492de887b6c13fa16db069e827a42f7a1f850f5c834c41472179906a0786862fe208950b5d8319c3c922261048a8224c2f4e1edb0bc3baa831d4317f1044aa66041b4e17a7046d87b6c2d760c670bc38792444c209157550c27542bf270f90f7b62a8618021e5d04f487ba41a7a0d41043882164888d82a1844a879741326))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e930fd2834dd48a2162ed844c7e34e701d0898600881843cb9e08985f887e541aca0b650b448ec243b91df09846c8222c19160a8b045982acc3d660d4b0fe587bcce3ae0904d384c5b347711c7098bf882254132616bb06339b4d43c91eb098b66baec3561309250b128247c173e1f631e789cadcd385e309869291ef34613d6f10b4970c26112a1e5d0b6a87d55ba130a930b498304c50a9ad0984008597417aa17d50f6e87a5c1abe0d3f065f834043e020b5d046e823b5441216cd7378bc425421209bef884c2fc42b921ec9062e92c9415d5a109ed04bb824104a0d250492824bc901e161ef704c2a743d260c5d0575827ac2bd617330f59836cc19360c2b0b9187e543da6e008ed04c22543eaaf65143b892d4481ee08950692824bc9ea20bf9441868826112a09bf0b66b0024104a0a950692824942c4a0d717b28a1dc496a2092f0b0f8267d17e24f511e7882fe42ddefd310648a802500623b090b99a2ec3e0135e2d0f5a8d04c1b5ac2e0f004d93043d25a009c1189264b80130bf106489264c18e60a730b39879cc2e6608b3055987acc3f560b730b79820ac13d6fbf10ae487d33f7e30bf10fca82174761216c905b282f442ee18bf1844a879642d4a52830b81a1dc496a20c1b0b0d93d442e660ab30b7787eac3f96d5f146f8cd0043d220a9d0fa6757c6112a0949365b8267c2c4a0be50fca835942eca161f258d821bb53e3daf10f14823b52de209f9044aa3bc4104a0d25049285894125e161f04df8267df0220bf90efca20c31de30bf1318dadbc724a20bf0eb78c258d416196f184fcb9bc650ca1eeb05598586c81ee0d250b8176bc62fee3e816e787abc63cba09935458a0b843e760abb19e7835d411b60bdb069e8319c10ce1e63126a773c7f1e209bece78ea94550e2520505ba835d43e760cbb21108236c2bb60d7b067d859642fb1f8f1844a85fb5b1e390f10f6a957042d760bbb046d82f6c1b4e09674a38643c63cba59dd04c9683c6112a08f50581826fc125e16a57db8addc516e1af71c3b8833b496a234c579d86ddc619f20af90b7c85bbc10de331f43b8c33b4c481fb7184fcbcdc376e3096d0bb685fdd96e252831cdd72dc617daad70c5b8ecdc5e6e30ced78586cdc7dae217f70f1485db419da34c5312092d449ea216ef0be1bf343dae309ed56b8d0af48769cd71860087974e11ee4b10ef8857c42d761ebb174985ec411b60adb0aee835042ef60b7b0be08b14312e30c9d0ee187f94cc820bcb0b99878ac11561fab06ad87834e73a546acf38c7a4c13e617f30b99836cc17960a5b332087f942ca5e6718f498fa942e460b2304a18770cc399da718fd48241334e349c11cb27a9c61802f3b1067d8576c1976fc70d938c30043f8e1627046d82f6c3e761ddb7e38c77c42be20a31210c671c617e215c9042e6b1c62eca1f48e638fd5844aa18c71860087d6c2b8e2c0906a0651c6c99e0992f238c30043e760cbb046d8576c3eb6164713fa661c6112a0aa536476a1c7df6255c12a02948143e7608bb065d8236c15b615db0fad825ec19f6164779d8b1ec3df6316bb04dd8e55411b61edb0f3d85dec188e16db0613b1ec63fb217d9040692c3c3d6a09b50bf47aec63ce2e3b0d5d8c7f1c15f6f3b0c5d8c31cd4601f3b18600879742fb24fb70fec78ec6d6ee83b0d1d8c28443f21c3b1e6d88264b076345ed5ed87f6c619222268ded8c2fc54dc2761d1aa57b6c615926d130508736c619a6096368307d6c62e46c2b10591756c690ee0b96cad8c2bacd432c7d0d2d8c297415d616eb0f75827ac2e6608b3055987acc2f361f8b06a585cac2c361e73064da7743436343d960d8c27b5c96181b18bf69f8fbfd631df12e2f832b3bd630c010f2e87d6c3f8e172706a0834f44242177505cc8300bcd630bf10b4485e44893a0b11044cb2ac43f2a0cc579288339395631e955958b4ac43e09b2b18bfc8d45ba5630c250ffc64ac68bda0a5cf158c5d043f21a2b1de58829738563165d2afa87a4bf9630a91102a6f2c62cba1e930575827ac2e661eb30ef585e6c193617232afa82c8bc9634c8f2247857c43be20c010bf8836c42f6234c53bfc6a2c6698a46dce458c591c5512b0b0f858c280cfb25b0b1aece877c3a16347251928642c62ca6e0b18fb29367341630b63131e702c615d616eb0b99822cc3d161f8b061ca4b435e630c0106238591c11b615db0fad832ec2be21df10b508ff830e631deb78a87ecc62cba1e930575827ac2e661eb30ef585e6c823a0c9b0b2987df41786425304ee70cc62eda4282c198c25b52021fd318f4982e4d4a61dd318674b47833a630bf17298be9435a6317cb0415822cc3d661e5b064d8d6951621e531c5e8887434a6308010b2eaa8c41a7e0d010f8082d7411ba16ef0437826fc187e1f6504a1bd94496a262413190a78c42e66ce3163188d0033c630c1b0b8d85c0c2e45ce3184a487784d96e1f9104cf879cc2c4a0be51530718c611220815371c9264c3f2a0a7304928baeb54630bf135bbb10c42d129431044882055f861e231a6299264c1ae28231beac831cbf86370f90fb28250cb6da4993247699cec14e62b1304598796c6b49943184d782a7457e2085ce218c27cc3be617330559831cc19664993054892de4135d8831c7e8b40c410dee7d0e818d23b42ddec03104a19579380630a5d4018c7a4c15d609eb0b9987acc2f360c9b4ce88594b1fa3165d73e882d7411ba67432a4d79f46c4860a5d63e8c2bac3dd609eb0b9982acc3d660b330b79879cdcea18bd184f985ccc2f160bcb0b8d87e541a46673b043c98e745625bdd185f885a7596a19dd18400859743d0208a9055485aa417ce09cf0bae833752da2f7515ce86174617e2a1510b446e747cda28ad154e86674615f20bc305916a7463d261e4f7e688770c2ca60ad349688223c179e7fb70b768d314c642f6d1240785e8c3d1e092505b283413eda30bcf3fdb85bb44d7d96d18501b2b43cda308950f49833e43bf20bf9059185c8c151e088f04a18af1395a3acd14568c27e49326) (ReplayFast.packedGroup 6 0x4f510bec8268410061658ca74f6944a80a16d57578713a6857a4ddcc274c311c3c8e08db05ed87d6c3f8e0afb27a8723a72912d010c474fc9a42cc2c9695fb4743a63e760cbb046d8576c3eb61fc7067d93d437ed308950b2eab5a4167a2b1306beb8da415aa16d50efc95015d5e21fef0f5a94814152208bb72388f76415b60a310b7485ccc2fb61fc1063985b841721e369844aa73c550e255c1069482ca416ea16bb19f1b63835ad395690f2ea73c550e255c106ba8be832ad308950f2e82b542daa54057578834f42efe0d75055ab22c41019c9698bf6a804312d3080171588574362d31e93146b822cc3f361653064e821742cba0aeb2a6085ccc1246173d0455878344909f6698f82b4ac41109d6698b7587bac2bd608b30559836cc1a961ecb0565830adcd61ea69850a9ce7354d30c250662729a63da21de156387c9a6105a9268d934c318dc161d269cad88f8c324d3bfa93190bfea410020bf10f49bd944d6eeb32917e485a2413e617f327bc85ccc1b661fb306398252c2e360a5b24c987e4541520a910b70828442e821f41042e9d74c169a0d23042185b4cd616092504427fea7eca20b0edfd4c23b57752171b044d82a6c2e660ab306d9827cc11d609731f5287db58f530bf135bb9debc2d11bba9e4d4bb6a4d6eed3a950546aea6188e1e47046d82f6c3eb6abb0e9d4c7a4c3da60d2359948217417e20a9d05a685a24d4322268f6d4c2fc4161ea5a959948a35c10ba08b3054e857cc2d11a5a9844a85d941aca16f704fb82fe42ed21f637c0894a6b9353b4a9058785dfc112a6b777d549a3b56652a0a96f54877e417f2fd30ef54c2fc45f92168904f9877cc2e660ab30639832cc96f249930bb78344472aa35c2fd54c311c3c8e08db05ed87d6c3f8e0afb27a887fbd59521fd90becbcec4961e176f054f8249552a2dca9dc548250d5a629d30d654c225417f2e7d17e98ae2a369530895619485b543bf20bf95f949adddfa62a0a8dc54c2fc51152168904f985ccc18e6581ac454c7a4c112208151b348594c2d3ae230d054ecca58153085d4054c2fc459121e92df94c5974181e1ef7055ab2ca5d51208750be182a441a4621d9128c8bca42e7a17330639828ac1ad6176b05c885cd45751cb298b238576c3f4ea308d994c2fc415d6173304f9997642d11c329fb28b34a306530c470b238236c2bb60c670fd3889854611cd298600879750ee24b51529485f64136a9950d294c30043cba877125a887f642fb2c2e106ba826844f09c92985018260d28a2ce294f14744a613e61df30bf985ccc15660db30b8d85fac14b6f5b0cf14c2c3c2eee1e2975d8738a63ce2c01170c47d8a617e21e9304d283694174a1fa5044b834dc2f1e084f0f2f87b7c2bbe1ddf0b66b272538520a0371148260c3fbde2298bafa9b243fbe096d0bb6877dca2823dfece14ea0a42ebe1fdf7214825b42eda34c50efb8e6ed96e1e429d364970643bd61feb0b99836cc18e609b34f647a0a613da295ed414c225411ead3c9056a85b5414aa1df905fc833bc2f5e092978e487e557822169f0fef830042dda34c50b09917e4c6423ce3054992add51620da705d3877dc11b60adb049282a1c124e0c1f7f88b74c417b1d3c98fef85bb4698a6321744485a7d7822da510efb878a43f2a0bcb0be585ccc11661f8b43b892d455ee21fd90bec93d442f5e17a90ff4833bc3e7216434b0872726112a16a50fef7c726179617cb041585ccc11661eb30ef587e2c1936c48931ce8c5833d93092939a1a28443bee09ed3a818d315d11242bd2a02b35c34d930bf141a483654172aeac90444832254911eac9840082fc5919217090f8487805c591d2c9855985bcc3ee1e2c9da648226c19360a9b055987acc1b66172b04f5825cc13ea0c5d04a685e436993165d0f4985c8c164645cd57c4a632412ba661f18d2b81233193165d290fbee24a239c8c9fba4859752192171b44248226b2193165d0591b3d2418ba0aeb0f7585ccc15661deb0b959447413b9cf49b38ea11242cb9f749b30f831742cbaeb490b9182c8c2d7a15f50b9582acc2ce60b4d24c97ad261002171b044d85ccc15660b330b95b152326930c010f2e87f5412beb788c1a4c2fc43d26a949040e85e7415d61eeb04f585ccc15661eb30ef585cac193609f95ca47152613ea15f5069aa1b837293165d0591827d4cc3e31c0d4a4c2fc42cba1e935224826941b4a0ba50b8b8225c1a6e173704278257c15be1edf0eef87f7df49216f9049487e541796082b0b9987acc3bd60c9b1a507e926112a17af04fcb71243bee1ea504f6b09242c5e89897124917d44a41e249846f820b499e9c249844a82fe487b255c16424771263c521f9505e587f2c2e660ab3059985bcc2e560af152c4833c3489309f96ac47112613da6780c224c77ac4c81f8498bbd833ec11b615db0b5d832ed4511c849a8a0a86c3109317330559877ac2e569388c824ceb05d4e1e0498b2e87a4d5f1216532b9285e6c2d7a17330695857d35f138d89062182974cddaa388dbc4c30043cba08350b9f822fc3d7e96890ffb7ee262cba1e93069585cac2e660ab30ef585e6c113609dd5d708594b271309dd063a827d347130aeb0b75827ac2e6608b30f59877ac2c560c9b62c482c8b1b130d2b47b085cab6b130929052e75626125292b0cac4c334c2bcac3b0d2c4ec5441001c5898b2e82774196a08fd057a7662610020bf106288294411e20cd6c4c4c77ac3fd6173306d9826cde8a1e189cc388848470c255c0c0c4c30043cba15d50fea820d42d2e0cb70527822fc3d7e09f94b4475a2615a60cd2cb44eea241b7de689846d8576c2d760cbb2ae0a8a23751308950f52827b55511ea8984c182033551316cd49448280c1252c2e139fe828fb2513413537f678a26c3da1f90d144cd5042fe1c289851b82595b4e1fc898512878943c6e5859051b7b22619e616f30b9982acc3bd6179b044dbd6c32913709d5008792263c86b088d244d07cdf111c4898b91bd0441645f889840082fc41ac20b6105c87a22617e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b0fb666ae6180208950f3782fe53ca2aba91ae182034154235e5765c68ae68bda3a9f6638879fc3cdefcb1557498e2bd97315ef0be18ce33997327275f0c8ea7be97315ff619c6d2e7897208db4638826d51672080ce25cc22543cba1f3b0bbd8311c101a1eb504daa82e41a7aaf3971cc85f642c620ad50ef8682e6180208270b1382b6c17b61dc70eed9086418d9af3986008797417321ffd116283503ae731e5d5938bfac41a7a0a314638b91c411b626e10bbd85b1de732167d045662ce6188e0a47046d82b6d18e21ec70518832b38673d23904ffab4e3fa731e294d1c8ae443f399d39849485734bb89ad398fef82f3c137e17ff0bbb87d5c3d5e1ef96f1c8e74413e61df30bf985ccc15660db30b8d85fac14b631c353846c4e63bd617eb0ff585ccc15660db30639877cc136652f4ef1cc5b34477affe0f71cc5ccdf471ae39fd1c85ccc3d560aeb1bc8b02a3ac730bf1068882b2411f21fe95534618e611223064fd1cc7a4c2f3638657004668e61966532ef51cc7a4c1326089d064e878cdad121652e91cc79643eeea238f11cc573552a1a23984fcb70e3847309f30ba5900a3f873acd90b3f6f0e78662a6c8ee1ce1b6411ea17ff721c6b0e63f1a0bcce61cc5f0c1522329705916d0e6c57add98ea1ce06243fed94398501aa7c3c873089505e7826fc3fbe177704ff87d5c1b7e0bff0fffb2e64104a0aa5045285c94161e0a9f0b2f878a50073eb090b2e87a4d5db20d9305b2ab76456260d7d05be87df58fb20d0d0f668790ca485c7d985f885734d6ee71fb59ec85ccc13e6174b0b4485f941162aa68d9ecc20043d261fb306398252c2e361f91339d828442da617410fa0822135bb30bf10b2e87cf42e7a0cbd50ec85734d6ee91d90b44827cc2e661fb3063985e2c12960bcb0fc8822143f2a0ad105f28f1a323b317e5569887e5343b30bf10f669addd5a6209d30fca8596c2fca761cd76cc5734d6eea0a8c76cc2fc43d2609f30bcd8356c7612168975348594b0db317ff0fab827fd79b28ad905e7aab662cfe09cd4e6c62b66137e089505e7859fc1b7e0bff0fffbbd642eda0aa505876f36612bef628ee6cd8e95c5a19cd984dfaee642cfdacd98bb682c3b99b3ef59486c827354f32bb9904b6bc2c509b217774944613661252c8d9159f8589c17b61ddb1cdda236391b3e829446cc335cdfd9f0d984749ce3361b308954ac48264b21b3167f0f5b824a42d9ac4490407baec4140624653d497bd66125215cd7c2c859fc3d6eb2590501b256596e2080f35bb822543d260ced43b892d44698a4f5104f7bdc650ab20d5505fcab2a5fa62c3090537825954532165306d382e9c123e1dd3046d82b6c3ec60c6705b3947ec10860d437cc082efb0ab3af714b28aac2414de091f54a882595b951c959d8ac8203de2b30b6d69346c5663ce2e15943cc90af3c2b308952f1eb13a4698a7af92a02b35c4173e1df905fc827bc14de0be5332082f2c2f96082b0b99822cc3d661deb0bcd8356c10161e5b064db29a564d23b092b4e6c967d762dc59040764966ab8242bd04dd89e84567d8259aa028acfc698acd70ee2cc30042fe2c8e93220b2dc4567e1fc706138236c3db61f3b04dd95704aa72790efc2ce9e657732096d582ca216419ae8e517df462166e7fa6fecf82ce394596e1b0598bbb82c3d40b273fd247668166112a176f05fcbde657f330a0337f677e66ea9ad1297144bc66418e659457ad87de6672aa55c151449501520921f3ad3ccc5db57731c79986a19490b0f33096d2f1eaee674d925c190ef585ccc15d6b588e5ccc23d42d9add98f9ccc300458a20d41577082debc73308950f3d85dec2fb20bd905fc85fa3bb33c9290494aefa41a1a961904b6a0465053263210fd087d6c2db61ddb046d87b6c17b61e270b338589d63d2c1991a6282c3be3331deb0bf585ccc15660c730ef9b8a2383330bf10f2e87a4c1326ebb135bb9bcccf092084306a18290c3c8609230bb78ac4c12fa0d3d1dd087ad43cfa08e306698774c2ca625850bcd8296c2e660db3063985fcdc601a2998f49bdc6457898299d38cb3c657933f6514194822543cba09930f1182e759a524b516184ad5442daa0d5505fc8369c174e17a7046d82b6c3db60c670b5382d9c158e0bcd04ba95eddd5121eb504da978b41a7a0ac36f5887f0c19a609636da873c662eee784958447dc6617e20a5b1b34836cc11223ac8d38cc350c14861e43448c822543c460b9d1589825f51a3217770bb782fe55752ad190bbd823ec442608db0f6d825d43eb60ac705e6ad5435a33331f528c87fbb1a3308957b28b34a417f23d850beba9467f6622726e28cc79742ef60cfb046d8576c3f8e1fa7069e82d8ceebd8919d88c8335c753db119844abaec42eee17d77b2882fe59a5181198f3885985bc31be199ed18918bbc33082d58448350dec322727133387babec33089565748c69d39e19619d158b3fa5b032e4890f498297415d609eb0b9987acc2f360c9b0b29b23a54431b219863387e9c19a609633baf68866112af4190b30b2dc595d252054e78b43a417f21fef5c0c85dbbe8330895058794d4c698acd290efc82fe43dee16f75c0cc2f0dd2a1d8198f388297415d6173304f9877ac2f360d5b05f8859743d26afe90b29af744d6ee16897534827742e7a54c0d7f4c790cf8d1cfe9840082fc418a20a5158f4b1fa414bad2c90f7571fa619ae1ded54f47efa796e20cd6ddf4e47a41b6eb1e978f483004112a1e5d0bbb82ad5eca2a52932dbb0b8465e287713bf692d443bf20b7506bab0c241a820d3d06d382e9c2dd20b63046d82b6c17b20d7b0493859643cfa6cb70b46ba38353d31777215ea53a41129f1e98af685ddb63d317770b7697ccb23d388e937f6787a62ef60cfb046d8576c3f8e1fa72d9a77ba618020b7506ba8ee84524a1fd90fa185dec3ef608db056d87d6c128e17db0ba38249c1a82090d18ce879f355d3fcb11ec272ba6180208950f2e82b54ab8216bb0f5d826edf222efb1046d82b6c3db6177b05bd85b6c184e) (ReplayFast.packedGroup 6 0xe944c9e2c27e4100215cd6ee2822dc1a021f0156a87771610020bf154a88780410121dd76cc4ad717760afd450679b3de5d911a5c5c7bcacb14125e170f0ff38775c2c5e0aaf0b76bc7143c52eac4f8e2c5b3413f20c0105f8a6b141a1aeac50f38baec414066b774194bd944156a080d5994821d416eabbb906a085ccc16820c730bc8821743e2209c9188066b17558aeac5d2fc82bdb558bebb105018788c173aa0c4d962c59743d261ef97da282b742dba0a5304ab879dc1aba0b930b6685bb5118a0d7f04949b07c1406d545419482ad4121e080d043a9addd7772173312b282a74def25cf8c462c788c173a0d0d63a29b07c1406a0c5c194bd94496a2b5513bf6ab0e4118e0ac7046d87b6c18ce17a711309dd7cb66a0a930b96bc0238e8b1e2952fc8243bf68b16cd6242a72141252080105f8bca15f50ab9450b4082c243c0208090b76a35154bf2fd45a05982bcc2de608b30559821cc2ce6a3b0c6a2e5515d91267c56aa2e3a142fe1954585018c9443bd617330679a17e4cf89b9458400aa5141902e945af60be223528b08010b2eb72143baa0bd50bea834043e020b5d043785bb59d0a163f041682ad55d0a17f705f8822543cba1e935fc282bac2dd61eeb04f5857ac2e6608b3055987acc1b6617730bcd821cc1a160d4b0b798322c3ce60c9b061587e442f220a1106a4834443fe217490bb887e542d6209450ef287f9417ca084506ac87d642ca616ef05b48280c2bf259d725a8b0b842f4616d306ba82dd41a460d3d0b6187d0cf3ca307cdfc2c79754f0a4b51617082dd41aeaeae1069e8898416c61f4332258319b4f0b089505018da059872354b0fe38209c184e0a270b7785ccc11b60adb0f6d8576c13e61fab0bcdbe8e41b4e0d670b438339c13761667068382b4c44c2b0d9199f87f8c2e2a17a30fb18587c8e6a0bf10bf885a2410ba0949751c879242d86587705918267c3e36089b064d822cc15661eb306a585bcc105659d6d742c79c4e219ce858686b5a131d0b85f956428da036d0b20317d1c75a16a4861e43571c79a1617e21ff1568471a17ffc2b13919287ea162e2e0d370f2f8e85c179617330ef58c94518a1f2858692828943c4aa0f94c7ca23e5b90a1df776428307b790b23bd495877216477a8010ce42fe2141001ec858bf6b1be3590b1fc706138236c3db61f3b04dd957043be267af0af8712161002df057c42c7a042bce16d70bc7824a5110ae5f9047b622163ce20d2552a887c2c191617330559827cc2ce61eeb5180a1743be0bf4f95afc879c43c52e7050b8b834dc3cbe3a1715a8a1cc3ce0b16ed0400bcc142d0267c55d82c33cc2de617330559877ac2f36089b10987cc1610020bf14182832041ac20b611cf882e43060b0bf142828f4c585f2873175d885ccc3c060d0305e59addc2d12a5054e3887e534a0b1f657d7095c930a0b08010b2e82f542faa0d010f8082d7411baa0056f028587b620b0c01044a8ccfc2c261ee5060283614170a17c118c0778170c0a1f650bb2a981546c2d6050b99a02a44ac9d6058bf8abfe456c63400d302c2db52872e670c302f681481ee459d5b78768162fe20b6d51b0b5015d80a173357fc879241992fa391a00877843f220a730459af0163d361e5b0b31b82c3d80b0c73057585c6c3f221791069cb1fe3a80b0bf15ffc85ccc18e60d73067987c2c17961f910bc8835643f2a1de1064882f442d124fc50af9822cc3ee5a00584b287ea537f217335ffcc7a2c3f56fa3904a1a3fe35ff3094960048d0031ff387f90fc5822cc14e616eb0f8d85e458ff32289069161fe6c33a0ab9061c877851be19bf985f8831cc3e16178b05e587e442f220d590fca8778419220c790b44857cc17e608b30f5985c2c17160c99061ca4b453ce1b5f9fe7cae7e42feee5f98bf6a97e6e7cad8f1044a617e682ea55c139fc6e7e785f28af97b7cbc7e419ae4e9d637cb5be3e3f381f9304ea87e43dcec6f90f0b687e673a2e0f94870607e612ca1fa9777c8e745c1f2a760f77cc200417e20d610bb085ce3edf3178b597c87e2badf3080105f8831442ca2c288e37cdc6f4947e36810fe38309c11b61edb0f9d826ecb3798af984a58352d65f317330459877ac2f361f1b109870be63be6d0b110e87f3e62e2e0d370f2f824a4742e0bcb0b99877ad92a1f4f985ca83494144a1e25507ca23e531f290f97c7cc5a7c3bee81b1060f663e6bd3a1ee7068b9f8fc3c2d88f9866b828dc3c6e4e9d3f1f643e70022e0f99ad88c94341f317f70b0fa06c4133dff7985e587f2c2e660ab30ef58c9453471cf7990d08c9431ef30bf10f49820743f2e17b70ba7824fc19fe1f2f0f7ca8de46d020c270f6d826ed66f20a0f0bf695ebb66f31e290b66a1cc465c22ac0d1bcef5e53a71c379fe9c87e745f223250debcc34943c4a0a0f460882c7b5af308950f2c85a941306b279433c82255f4f20ad50b6a835543bf216ed7b28a0ca574f20ab519788203418021e5d25a8835d416ea5b35069e835041b4e0ba705b185ba411b60adb05ec835ec3f7609270b2c879f4d96e1e8d0b468d1930cf316ed5e4c7e9e62ddac328dd3cc264c2ef60cfb1e71b146411b615db0bf1ac86364f317f104c987fb4143a161d0f0e8247410ae1fb70fa782b7c1a7e16ff0bc485bb51b72160f0f1485b3548f1e47984fcbc56348f31f8d69dcae1e5f0f309f94cdc6e1e63cfe8bb935bb82ad53572f079483c857bbe0f317c319afb8945415190798b2e87a4c3f7284e90406821d5777217330fd985e2c2e36a0a906c98250c3eca673b1589832f4157209e11e3482a744ac9bbb985f8827cc11561fab0b44878348e698bb9867c82be42df2538ae9dcfaec419f20af90b7c857bc3cde331f0fbd82b6c3d8e29431f6687ad468258db98f38824a413f2082d0ae6a8ae569720b7506ba821d412eae9b94cdcef8647ea5e9b9844a879fc156a8b396b9ca6ae43daa0ad570f487f642f52d0890b8fbd78412ca1f9f44b88309452a23d517b5cc7a4c3d16179b061c8594cc33ac0b10fc5829741166)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe19526238236d0729ac558f49bc15590aa1733067987c2c129617712ceb825142f4616d306ac8348c2f5216c35dcab865390ab17730b25a0153e0ab0a031b4085c8dbe121fc7042185ea4ae958055e6ca8348c2d86959504598352c3cb609d30bd1aee55c32a17a938c982414151616450f5987bcc2ee1bb958bf88797413261f4341ca8236c2d761fc70633879241a7a0cd306ce8304ca8698395862385b1c1b4e0a0d040685c4c2d1a2c12e6cac7a4c108616d370ca85ea593299595853982bcc111616eb0bc893f141ab222890bd48348c1086e194e4cafd9a41a9608b305798222c9f8a0d58f0cac79742f7215fb0efd82fec11b60adb0f6d87f1c148e0d2704069ce346b05b6958f4982f2c2f961fcb0415830ac2e6608b3055987acc1b66179b06a58346c2de61e73064d857ac2ee21f910bc885cc42dc21de106888217410dea525044e9311c451208db0691857ec108616d330eb85ee3892bdf156c4a85f95712b6e390fca7625617e216891a0085ccc3f660c730bc582f2c3f221f95050882f943fca1fa94f388250c78d1df15864a82d9412cad7151a0085ccc3f660c7351d875c57cd0a0a0328a2beb84e989c715846899a9b0e2bdb150b66824a57749db15844a825b5c62a17f70bb6826fc187e16a5322098c854549e315844a82a94137edd15061f859854549dd15ddb88acfd889292592a02734570cf2a5c4c68ac21fd99b20b2eda8ac30043cba15d50fea820d4186a0cb70b5b82d7c2e7e08bf0f5f85e0412528915fbf2825b5b90a0d2f5f0a879c510b2fe15051f60456e7fadf98ff0ac5985a871be15844a87fddd762c3310501836fcd6ee16a54b0ab58577c322726cb0ac2fc43c7eb329505482b4d582a1f630f0f8249416ca085d054e8cd7c2d1209f327bc85ccd67b2165b1ad28ac4b042b094b06a585ccc116609f30539b1ea3582b8c15046da8053182b0bf1059d82c1c2d8e0da7045685ab419261693058e82cc42c262261042e8599c153a1edb0b448241c9ef20c052b3e831bb402b09930ae38319c19a61fe31972821b33fcb09930afd8e05d4301cfe58b639fa4c3d8df7e5eb32a4f95f7ca1ff74372aee6523ca1661051f7ef97d762bc3954a8a56c414060a3f04128589418ba15ed044e924db27cbe7d149a478f96180217f10520829243cae175705cbb56c5cfa209e70bf6a4ac5f0f217970f2e820b4156a877125a8b0b841aea3ea5069e82cf45626673b58f28305c1286b168d8f2c225417f23564c8f2eee64102e16af0697832bc17ae08af6ed277b962fe209930b248219418ca0a65064b87cdc16be09df0befbeb943c5e86e5e752a4ac3f5cb08950f2c85a9577321f5f04c1bd394c64216610fd087d6c17ee08db54a882c1c124a16250af68287c3d3e1f632b5bb422414268cd0fa72ee3942ddaa951049285894143e1e9f0fb18584d19a1b8e585fb85fb52562082d7c3c8225419be0ab572b285ea5d6ca1ed5056a928f5c3c20a1f0f4f830954eca69bd0406b7ba410ea1faf04b2a25c452a225097b5c69d963cba0c470b238236c2bb61fc70fd3b7423d6cbb27141b2baa242c8e1e4757988576c17b61fa7057db0c242fb1836586008797416ea0d75069e85ba416c60d41723887d6c2be208db0fd68c023cacb1e5d7732ac9c5fcca080d1f52835d41a7a0b3d05b18ac4cce7608430f3e8789c124e08db056d87d6c11763a08ff32c791d5e620bdb057d82f63dccb08950f6a82b543fb20afb1944b87a3accb083f6d328235c3ffe1f7705ff857fc1b7efda4ed32c235c3ffe1f7705ff857fc1b7e8ea4f932c3004112a1e5d0f54826a42fce15d706278333c2d9e1dcf6832ac1943cb2bb9904a7ae19419ee0aa50f76b1194140692b0e232c2f642ef6e689067d6e196112aebb10be7aa544140616a5049285895ef49b065de4287c3ba0cbe065575287c3bc0cb1e595dcc8253c2cc20cf775d8aa544140608250492858942f9ef7a58af69269b6f4b09b7043f829fc3f7ebba4d3d2c23fc81aeb27904577ee961606a6c8ddd2e3a95fb4a092f0f7ca4a94187e09bf52d2a8e942fee0d25207ba3bc3474b08950f5285fb4f981fda5ddcc827e5bb4b08957752a66954b4a0b2f71848203c3d4a92b10501982750bf1a5a5844aa9714104a0ca50f5287c95244999a5d75282cbd634aebb14198b6b8415edb1a58501afa943ce26b774ad8aa544104a15ed29996fa96112a0af720ce912d3dd4b1eaf5752fff859d4b2745192863a963cb209f96d52b0ce4137ebb99556cb76642cc20825711c82c3bb54b08950b52aca941306a2a5319085bb46989b2a5e66c830fd254bdcd90501a83c3454b08f556bc70a961002165d0f4087ca411520ca905f385b5c13ae1f8f052787d3c159e09cf04fca92971a4a096d559285c3d3e4affe1785882f3db5c20bf1047b83494d6eea5510f858322c2e660ab304f9859cc3dd65a390b4467c96112af4b95d92823dc2eda0d250f27a97143e4a6b7706c7b08e42e661f0b52a86ec96112a1ea55b28bed143c9dab25844a87965464af4b90b52a78942edaf059047b68c97da4a08f70bb682f3cff6e1e4f322098c83da4b08950552b1124179d8d25f71285c3d724a0bcf044a85a950a49a5258f499cb5c2ca58525e224a96c411edb925844abd2e42d4ade25047ba449415aa09ed2a028acfd96e1912584f6a4965836209ed2a02a0964567ef910ef12c79c54b619e25d6bc8793bdc4b1e590f7c85b35644a08f76d1282094144a1e2505e78363c3d1e81b15b288793bb44b66b7120f82c0c179e1e4f0bf6bc897b5c2a5c4d912c79c41a4a9350c912eb094141e0af71db7877dc19ae17f70f7387be42d9adc84d612c2fc43d26f8254412820743f2e17b7049f833fc3e5e1ef961bc7e0962e2e0d370f2f8577c2c5e1ef97fbc8e85b104b0bf10b2e87a4d578a0add065185a8c12ae1e7705578317c113e1ef90b669adddcf8a16890bf2926842e9617332a9779f16100215f30ef9a994411660ab3056887d2c19665450d5e2c2005278a0c810ff387be42d9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0d57868a37d511b0bf105648272410ba16eb0f75827ac11660ab30f5982dcc2de61e730bb887e44da260bd0d786e3c34153af70cc786f4fd417e1f70d85f89b8e410ba1f950b75827ac12ca08b30f59821cc3ce6179176d887e43561b08010bf885975741a1e8904c4b0c35c61b0bd50beaaa3d3861b08010b2ebb43411520ca90f67a9293da1b08950b2e87a4dcc1a08a3065185a8c17260c7f06bfb6034d3420c5f0f9290705921a0aaf3190b3453921bc10d28dc832458f3249930672829cc11661ecae086c2fc567ea0c95054e83245042aa00924c9bd834ea720c72fb06c200412e21f3125e785c13cc1bebb155fa82efdb90ae7f4fd06f48341129ba0d844ab8835854af00d061f826dc172e0bbf65fab4836165e16a5468a788362fe208950b2e87a4c15ba0ca30b5182d5c1aee1e490b5d82eec11b60bdb06d38259c44c294710f928317c116266856c06c5d2c3e9617330459831cc2be6c7a8f806c5fc4112ac2a55dfab7fd43d2e0ab70b0f87924194aa360effac2255d762fbf54bfab2fd41a3e0bb70652a8d847f4997f5eb0ab9fd6112a172f05db85a95bb31fbf5d5fa85e5b77eb8bf50f4b85e5dd762abf5eb0ab2fd63cb2c684c5faf8fd417e2b3f5dc4ab4fd63d9215c92ba778fd62fe208950b2e87a4c192a0b6504b2b7bd5d762fdb10b998582c16161e8b062585d2c3bd6179b1d84a3b641072c95104ee8594d0c720b3d0ee9a87d419aa16a55f7a82f5c3dc67190d0fac5fc45d261e496b0a82edb7deb5a09044a77bd62fe20895055b879242d761ebb04dd82eec11b60adb0f6d82f6c1b4e0c0706138259d861222614a38831543e4a099f0458b13d585ea1733063982bad4601c2f58f49827cc2c16174b0bcd8356c7612e0890b29822443ba616ef1f7187b8c146616c36b1c713d610560c2b0f59836cc3ce615eb51807a3d7e1eaa8f5854e83244d64a4992f87ac22541326fc750b0f832943ec6a3615b3a858fc156aab751b4087f1c184e0a27199f8236c3db615db0f2987b943cf60b0706d38359c2cce0d074cc0b41856209ab758bf8b3f95a6ea1e4978baa4dd3a6eb0931303764dd617e21e930437a65d42f221f910ef085a24680215f30bf985ccc11660db306b9833cc1796169b0b2d87dcc14b60bd10b319958d216199758639829cc2e6608b35e02be8e3e2eb0c01044a8264c8d360ae5046d8319ceebe0ba7056d85c1c16ceb0d90f2983674561a1dc12a086d9d78cea379105f0826ac72a21f90e33ac2fc42d1234010af985ccc11660c7306b9833cc12161f0b05e587dcc3f220bd10fca85f849f8a6192fe3ac22543d26abb50fca82f2c2f961fcb0415830ac2e6608b3055987acc1b66179b1a008352c1a3616f30f398326c2bd609490468b1c543f2217910bb8858fc2dc21de1068885cc410ba086f529282274169a0ad3054882c8c1a4616ef05018210c2da615f9044285ea5d76a08552ba5b1c23d76bf335044a6aed63bcaf3b56b42858fbe76b0bf1068682ad54b6a08d16c4a85a24680215f30b99822cc3f660c730f8585c2c3f221791050887ea41ab20c79064c696d6112a1e5d0f498264d21aa0d930569b635412929b55043791a9c2dc29ad50b9985dcc2c9609cb0fd585e6d196a1f1b044d8326c15363965045982acc3d660db3044e8352c2de60c8b0415825cce326177127e285e442f5216b10fac82a44b3ae0a030b7785e8c2bf292354b1aa5f543e86a9d5046d87f1c18ce9135069e632d62fe20993505a8280c6d020a83059187f1c104e0c270b618236c15b61edb06b38339c1376166748ea8792444c2500f0669682d7016ab2510b0a602d6112a0be50b77857e57a6a0d4b05a5822cc15660a7305798222c2dd6b7d50bc885dc49f8a0d59042e8348c1a2217310bd4822741086f335cb1a82d8dc26a17b904aa82d542eaa5e2d12abbfb537a6b08950f2e87a4c1326e435069185d34108616d3044e822142f52963505b1b84d42f7209550baa92d44bc5a0d3d05498369c11b60c672a1aa44d610460cd2f09ac7974132615fb0bfd8236c2bb61fc706338239c3ece0d3d11308334d23aa0823751c658d6112a92350bdc877ec17f617fb4ff282b6c3db615db066a82e9c1a4e1f670b899ce3523a99235844a87974132609550baa92d442d260da705d38236c15b60c6704938334ce71af3d50411834f3c86b17f1044a85b0d6faa0ab30b798322c2ee271930b98859142f520b050bd1a5f5412aa0b550baa85a4c1b4e0ba7046d82b6c2d76fed50493879243f92738d79ea6df562ce61eeb1dee65f56112a17310b228f19c2f52bdd50fa68227547aa0cd579ea87d0cc646738cf9eac797553aa08db0fe38b60ca869a3d5cff2910dc2f721f432f166f7562fe21e5d04c9834455daa17b90fa1aa75411b616bb0fe38319c11cefed50f24834f444c20cd30be48304c3c65a9d5844a8369c1ace91d54cc0833542e2591d58f2e8304c3fc60d3d398eac363fdab17f104c985aec18ce61bd26236bb562fe208950afd87fed3fca08db05ed823542d760c7b04a38319c3e8e58b50f2466b563d260c7306798252c17960aeb0b8d85e442ee2085d044e8d52c14069cd52ceb85b4c91f19cd5844a8267c2d621f250b09823cc96a234c5419482acccfae7d7d0ee5946443f721614ec6ac2fc5b12a16891a00857cc2e6608b3067987dccc1a190d585f8a5d556eaa16891a00877cc2fe617330559836cc1296169b0f258296ca855b755cdaaa0d5410dd97558b8d87c6c2e6608b30b2585e6c1a961e9b2a1566d563bc21fa90fc8831cc14e616730b99822cc1566164b06a58322ce32583558b1cbb8e4a9f1bd5585f8822543d26b2c50faa8235419aa0c5504aa832943e4a161f04cfb3a142c7e0ab5624a87fc412920d650468ada543f2a1fe55f2a8594c2f36173306798252c2d360a632ceb6f95615a646a70b708778410deac550b8d87c6c11360a9b1cb285ccc11660ab306d9822742ee6164b06a585bcc1916097327e29c64cb3ae17710bc887d642f5217a30b98834441406) (ReplayFast.packedGroup 6 0x73770fb67cfb6180217f151b683104148208e106708312414921e570bab820b411ae86cd5176b7214102ebf995bb682fc411ea16615d3c8279dd7626b770b44827cc3be61733055987ecc18e6094b06598792c2f221f917f76b58542f2dfeed8400879741a1aa0a925bc82a4415a60c1705088585c7b0a1f410ba092d45d5da0d3d047487d0c16c69fe513b87abb62cba097d0f4c8ac4c3bb21f3d0bb48245c16caf668d176e6b3410020bf1044a879743cb2cf6d0f38baec4d6ee0a0339fe85a2506520b9704f9877cd74f217330559831cc19664b510bc887e4501da17972b6085f8413020c170b8882fe563cad76cc076c7974156aea8925bc835d4182eb1e5069e73db77f32832953b6addb710b20b96ebb6c34f42fb21e990b0b69db611eaba7971f2b6db599721796edb6c22543cba0ab57544bc6b4182e0bf958f285f6410064b51069e68db73ada096d7932ad455accadee57566675b63cba09935936878f4127a1ea304d182d4c2ea60b776e4287ffc2d5ed96d5fcc907f3b2dbbf9906498369c174e1fa704338236c15b615db05ed87d6c3d8e0cfb0b2382aed5cda0a7f665cad9b416fdae6dddcc85db41a1e685f29026d9b617e20895055abaa24ef4aaa6d056a82fe474120b6f068793de596a1aa6d860087f642fb217c1349b6c9b62fe2099347568592410ca0c650532859943e6e0c4f05af8277c12a6dc850f17820b4107efae5442c82fc43cba1e230faf8260d275a1661319082fdc3eb60cdb0eed9addc11b60adb05ed85a242bf61e2705538369c180e162704f9877cd861217330559831cc196617910fc8834442dc2abad066f85f843f5e0db90b5c831f41985abad8f2e92de415221faf0577bc36469c593ad85f8a96b417eeebb135bb85a2413e61df30b9982acc18e60cb30bc883445f0f24b790548a86b48715a5ad8f38b32e419be0ab537f687e35435af1ad0fd7aaea5bdd2ea88f8d6c2fc49ef216890ef095cd43f21a1ad844a82fe43bf21faf057796db4152217c324c99c9d44a318ead8bf88264c105accad050e8787418ee0ccf0b9f823fc1b12dc850457857fd715a1e7f37f69cff43f7eeb4d56bc82ad4c6420a610fad8236c167616c70656822b43ec60b30e656c30043cbabd2d04a087aa4135215d70b6785f3df65ad8ad0f876e2b7022accb8ec56c2fc4112a09934796879c5d7626b77050185a2413e61df30b9982acc18e60cb3505492de415a60c8f05fc8bad43bb18f2d867bb5cb510b2094eeb96c225413061661546682f641a52f848fd96c2fc56ca2c95165fa877ac2fd635b105a785ccc15660c8f0575877cdb99a1689340daba1419edbd2dda8aa50b5b90a0c010bf8b28b43ca2095106a882d442cee0b81042087a2417120bd76566bc4b43ce21ef104f893474e7fa413cf896c2fc415aeebb139bb8280ce7fa168904db827cc3be617330559831cc2e36165b0659a68b5cfea0ab53bf6916dc124aa0a925bc82d946b4ab3d91589668b61a1a77ed3e5ba87d3945bc22d0f38baec4e6ee0a0339febe835e59ae2cce116fb0b5c99a0af7442cacb34eb6af1c4f616c32bd185a88597d06630b611ea0983665cad0e4dfd9942dee4287ddc17fee4cd0f57610b61002165d0aea8775417aa17d50f4b82adc2c9e0d5f069f87cfc157e0d010f8082d7411ba87155dd2824bc12daf6cd62e6a5f34187e09bf75e6b6f342fed97cd858188a042e560ab30b3987bac1136394aede6c23d48b82fb44f5e6c2fc43ce20d250bb6830fd7aaae8f561e685d2411cab684e1e6c2fc42d1234010bf985ccc1b661fb3063985c6c14b61f916742828443eca0b392cea8348b8b9b0bf1044a82094137e1ea5065285fdc2c3e176d061faf555d1ea096505b2835942d1234010bf985ccc1b66091b0b8d8296d9d0aa524e766c2fc43fe2daccfb66c22541ada0b6d04df830fc2fee1ea5791261b3612dabb990af682e5bb59b0a9d7aa666b37b90a0816f566eee642ddab7a4e566c7ced34a27cb8f966f5854aa8db2cd85978203d509a8010f166f2e654b8a75b5057bbaec414066f32ee66c22541a4a0a250f12833dd88c20b8f04c782ca4b0b194cd8b52b93379732ccd8d266ee334159e1f3f0effb1d33719bb0cd0f948593c2b9ec74cd466c5fc413061661281082f63619ba0cd0fc78357c17bec74cd066c30043cbad74d0aea87f54106a0c350b5b8293c2e7e16bf0f5f85e051229d74ddaa687d3c1a7e16ff63a6eed351e1a30df42266ed36dc728f0d65a687e53d69b1fbf289ea9e93969b1e937f2687b4d5a9a16730f39825cc15661eb306d9823ac13d60a9b052ea21342e45ad4d85f885e441392f54dd994821736a9b08950f2e8264dd09a1f230f518268c1b460ba30bab82ddc139e0abf05ee9b8e51e1a1f950f32a09341a1e1ea5342faf935fc9be48d13786f936180217f105b287d94193e0b6f0b1882e14160e17070f838221c190e08db056d87b6c2bb60bdb0fad85aec1176087b04238271c3c9254dd0b56bd40476e20bc10fda60936112aebb10501a113418e6e48d0b9982d943eca1deb064f82dbd92a20ca53b4385da42d5d844d85f885e44967209c97b86aa233d09bdc8d78266a1361406f0b12c6062136e7fa1f6cf826db8e51e1a1f9545c68280c4de20c730b39879cc2e660ab30f59877ac11d609eb052e87db411ea0b036dc682d5c1aee3b6f048782abc910658c0edc6f0a94e7fa65fd0f4b82add0e298b8d8f499b07d6dc2c2a55cc6b763412e6e48d06d987b4c15361722eec6c2fc43d2617910fc88272410ba16eb04f5822cc3d661ecb064d85c8c3da60b3906726e63617e2165d0f4982d9412cae48d0bc887e4413920891042e82bac2dd61eeb04f585ccc11660ab30f59827cc1616164b0ba5877ac2f360b730b958326c2ca68969059185c8c17a61ec3594695f9416ba1ebd055eb2545acd1b28d8400859749672170d05ea87a5c156e1ef50fb6aee93b91b08010b2e879c481ee176d5c468280cd83ec2a57186baec3c91b0c730f3985ccc3d663b0918b26e237561a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x90f674e831fd09a2ad78e74ec5db4eb058e9d8f38a9a7411ea09ed785890af4a61da69d863fb1a762cc2ad78c34ec20042cba829d0f4087ca411520ca905f385b5c13ae178f0fc78293c3e9e0acf04e7a9293053bf09d04d28225c1a6e173704278797c12be0adf0f6f8777dc93abcd90b17792776ca2c9510baf877ac2e661fdf05e58e85c104a0d25051287895f1f1f09d840082fc59c3a1681042885b9c3dae0b37065b87edc14ee09770f00820243c12fe1d066ba84743cb21777044a87a95b63a096d0bf6bee943d6ddb1dede69e7f5d23a200935d287e446a96173304e5877ac2f3665e50f8d8226c193608b3055987acc10e60d0b0645820ac11b21f59528e828441a1ab11cd28ec59743d26a7610634a69c413ba0d93100b7a477f9120a252ae0878dccade4174d88ecd52d611217330f219d9a3423b08950eeb82a95c999fe1d844a879c42eeeae1d4a668775b5c3bb5c520597387617e208956766a10b5e7da0825790eb28743e1ec9510bf585f3c15661ea50ef9b2d4419edca1d844a85a942f9df21d844aab0743cb216a50552822942e4ad6657e1c823d4161e0a9f401c8597b583b8c1d6e4287abb183b08950f52832943e4aa41d6e4282bdb483be47905f8a5fb415ee0a2f06179addc2d1209f30ef985ccc15661fb30639833cc12960bcb0575832cc3f22272725bc8200414221f410ba085dc541520b6528eb8f19b2fdb0bf15b28b254500221deb0bf5b3a942e660ab30bb5877cc2d12) (ReplayFast.packedGroup 3 0x9a5de52e970642edaa6c8e52ec96055af2945142686c97610020bf15bce8220419020961044482b9c3bce1f170b4b8215c2cae095706ab858041602f8890639829cc2ce61e7304b985ccc11660ab30f59836cc16161deb06858322c2e5609eb054db3e741b2e1f57044aa3e742dda1fe70b52ab5e528a27332e7ced706462818f9d9cf88c9446481b79d844a859743d26869d056e85b743e4608a3065185a8c14a60b570f3b835dc2b9e0bdf0b5f85bfc3bfe0d5d0fae82e4c3f266c1f0501a86743cb20b03063f85ffd2b3a1ea50bf6b6b856589959d85f88243cd6ee0d25267b825b416dae19d0b44827cc3be617330559831cc19664b7934ac973e3c33b0cc9526668676155e17ff044a85a951d3a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8770ba78233c2dbe093f059f87dfc19fe0aff0b048342455820aeb0b99827cc3bd6c9510f97827fc2d4a9a5d0507b19758d3a2580e32ed70650662cacd6224a4964a409) (ReplayFast.packedGroup 0 0x27e42b9a092905f88225564ba1fed0fcb8315c2f6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b4 : f 4 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 65, 79, 86, 92, 97, 106, 113, 120, 128, 144, 213, 215] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h65, h79, h86, h92, h97, h106, h113, h120, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6f07af41d7a06bc1abd82af00af43978197b822f002f406783a7b069e029e824f004f7838f018f40478387b021e041e800f03f7703ee01ee87770377605dc09dd00ee0f6ef81b706b7415b805bb046e006e87d703d7703ae0dae82d700d761d5c0d5d02ae04aef00ae0f2e8397019760a5c025d0e2e062ee045c085d0fce07cec3738173a039c1d9df836701a74053a049c089d87c703c740e38063b8347014741238023b0f0e070e8287008778707010741038003b07f603f686fb077b706f602f6827b007b60eec06ed0d760576f80bb073b401d83edb07b603b686db02db701b60eb6835b015b6096c1e6d07360336f05360136871b031b6046c086d00360fd6e07ac1bad05d601d6c3b581b5a05ac09adfc03583d5a0ead03560d56c1558055a1cac0cadc0958115a00ac1f2d83cb01cb406583a5bc1a580a5a092c012d878b018b41458045b870b030b40858005b0fe607e681f306f37c1798079a1dcc0dcd8273007343ff81ffb81ff06ff417f807fb0efe06fe817f027f7807f07bf41df80dfb0d7e057e80bf073f7067e027e823f003f61ecc0ecd03660d66fc1598059a1ccd06660266c1198019a074c1b4dc1698069a1d4c0d4d81530253402981c9bc1498189a044c084d801307e341f180f1b86e302e3407181b1b0fbe07be816302637c1d18151a1c8c0c8d81230223401183e1b83c301c341618061b068602868243004378183008343818181b0206040681df000370ffa0dbe83fd01fd61bf40bf501fa0efaff0d7a057a873d416f811eb0fba07ba81dd06dd705ba01ba815d025d601741e75033a053af013a0e3a801d07ed60fb40bb501da0edae0db405b504da00dac3d681d6a0ab41cb5f025a045a802d07cd60f3407350d9a059ae0334037d071a031ac1868086a08340035e1fd40fd503ea0deac17a807aa1dd40dd5c0ba813aa01d41ed583b501b5435a815abf016a0e6a8335411a801ab07aa03aa86d502d570eaa06aa8255005561e540e55032a0ebef052a012a87150315604540855002a0fcae07941b9505ca01cac03283d2a0e940695f054a014a83250125600941f15078a0d8ae0b1403150e8a068ac0a28122a01141e15e0e140615050a0e0ac1828082a001407e5c37c807ca1de40d7d83790179413c803cbf87b903b940dca1ae40ae587390139411c801cb87d901d940af836cb05b20eb282590059787990199414c804cb0e3206328119021970fd207d2825f01e961ba4017d0f3e04d2f806907a940d48154b0152065281290229700520f9283c901c961b240b2501920e92f0692029282490389606240e7d033e0512e02241c2506120212c3f88078a05c409c5f807107b141d8a06c41ac582b100b143988198b823107d140e88368b05a201a28751035178151005143c881c8b0522012281110211700220fc283e101e161b840b8501c20ec2f8361016141308030b0f42074283210121704420042829f07c160f040b050e820682f028204828041078160e04060505020402e00041ff907fc03fcc37f017f203f81df9ff06fc04fc807e43df01df3037c0d7c82be00be70e7c067c813e023e600f81f7907bc03bcf0dbc05bc80de075e6097801790f3c073ce06780a79013c0e3cc18f008f208780079f0fdc07dc82ee076e60db805b904dc00dce0eb806b90d5c055cc057039720cb804b9e1f380f39039c0d9cc167006720d380539c127002721e380e39818e028e404703873f061c021c820e400703fb307ec05ec80f60776702ec04ec807607b660ed806d90e6c066cf026c046c803607d660f5807590dac05ace03581d5906ac02acc12b002b21e580e59f032c052c8096071660c580459042c002ce1f981b9905cc01ccc3b301b3205980999e0e980a990e4c064cc0930113200980f19c0e30163203181d19809f0346412303c33f808607064183204180819800602fa407d03bd3837a017a413d03dd307740d7482ba00ba7873a033a409d01ed303b40db482da00da70eb406b4871f025a601681e6907340334f829a071a418f83f5307d403d482ea00ea70ed404d4806a03aa606a802a90e540654f02540454802a07ca60f2807290d940594e0d28052904940094c1c500c520a280229f870a030a408520828002983f206f2417900793877203724139003930f64076481b206b2782b200b243990199304640fa483d201d270da405a480d2075260d48054900a40f24f83920192414900493062402248212001270fc407c481e2011f61b880b8901c40ec4f06c402c48262006261e880e8903440544e02881c8906440044c1e100e121b080309fe1d080d0902848242078260e080a0901040e04e000807f101f80ef8c1be013e201f01ef1e0ef006f10d780578c05e039e204f008f1c01e03ee20f70077182dc075c41ae00ae3e09701e7105380138c38e018e204700071c1f60076205b009b1806c07ac41d600d63c10f8356208b000b187cc03cc436600663874c014c4126002630f180718818c028c7e02301c310618820c000c61fd00fd10de805e8e03d00dd104e800e8c1da035a20ad002d1e1cd00cd102680468c01a03ea207501b51c16a006a21d500d518254005443ca01ca3e06500a5101280e28c18a008a200501f91c0f2037220b90039187640164403203d23c152000fa0c9004918224002443e201e2381c4074441a200a2304880308828407f87f03f00df082f843bc01bc302f004f0807807b870770037086b802b8602e01ce106700470f0fb007b081d806d8603601d6106b002b0e096001610f300fdec1cc00cc20a600261f02300430801807e860fa007a10dd005d0e03a01da106d004d0c1f780d420aa002a1e0ca004a104500050c3e401e4207201b21c0f780a421bbc092182ef004841840077bf0ede07e086f0403801d8303600d6082b000b070e60066081300230600c01f4107a003a0f0da005a087500350601400dbd02de0f20e06400a4101200e20c1880108200401f81f03c005c080e0076060580098100c00f40e0e80068101400e40c190009021f000f01e1b000b0101800e80c120002021e000e01c1378140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd41074d83e6c1cb60a87040387fec14ba088d04ea821d273530c0107788fa241a2e21e107aa82dd419120c7104c28295c19ae0c5706ab8235c545124a9860083bc42fda0de31fa487ff4192e298913248b0a47d1221e107aa82dd419120c7104c28345c14ae0cd7044b83e5c18ae0d57046b8389c54530d9707308350412c62dc09614cbb241a2e0de307218335c152e089707cb8355c11ae0e271fa08296416760cbb074d8316c1a8e0ec706638290c79820c5305714fb26150e0a5c9764c30042fda0de307218215418aa0a55059f82ed417f60e9b04838351c4e4208cc9064c3a6c168d3f4985ab8325c1802298912248fa2443c20f5505ba8378414ae0e97054b8345c112e0c5707138398455e20d409324c2394190a0b4507a2839141d3e0d8f0628831c2489308e5066b82a5c1a2e0897062b8235c1c4e2e8907a28fd0470120a59160483cec1bc20d9b06dd8ac42531308e5075c826e412dd3e899d448295a5d1308e506cb8e2241d2d3a8984b082c5a551309e3045583aac16a60ed30ff583bac47a1388986228e6c251130801077882fb413c60eed06f6835b416da0bf505098340c168608eb067582d4c11a609b307258372c1a360a0906ba83dd4164a0b5d0460888261eaa0e8d04494b02616ea098904c683d5270130ee50672828126013080106c08344417c20fd905ba833941582098899f8c2fb414fa097d064e836ac1f560b530569822ac11d60c1b13788250c4ce126f196188278a75e30a7504064abc611ca0a9b04cd83a6c1b3609bb07dd827643fca09389878c22ac1d560b53076983bac5461277184f183bb416da0df507ba8272c1b960bcb05a98234c1da609b30ff5825ac163625d10509499c617da097d064e836ac16a609cb06f68d1c61e6a24718776837d41ae9287187788278c13661feb050983bb416da0df50504835d41d120bcb044983b4c163525b1871e8214a736308e505f48399418b23ad1071c4bac610020ef105f68278c1366082b06d587fac52620b4306758234c18e60e4b06e58e0c414260eed06f6823d416da0f3505ae82824164a098904c68e4c615820f549498c2fb413c6095d0681832741426093d06b68283254630ccb0415836ac14ea31d09618c2d0c68630d031218c284c70630d6d07764a0c61de20bed05b6837d414120bb3056983eac193a0b5d06ba48f4616863dd186818284a5ba30d2507ac4d74616da0eec92e8c3bc414120b251f684c74655a20bec90e8c2e3418593ed185f68250c11260d5d07be4eb4672820bba9568c30341686093d04ae8327259a30bed04f183d0c1186098305c18894241a30db906024fd4617da09e307c28f04416a60f7306c5823ac13320e99046183d0c19ba0f3d058182d64193a17e507d582e4c43213a51862882de254a30fcd1fc84c94664020faa9128c327414060a129628c27e41771345187788278c13661feb11088282240a33e4106a04fe461aa62f9185a9822ac1bd9279185a98ab82772309f10472832b41b6a259116c8c232419920f0892c8c300419e20af104d08f48243230ad3060d8284a5d230a090528835c24d230d9b046d4ea4610020fcd06b8825c41ca2083106c04d24611560b5306d58c1846a213091866a822b410e93f1186008296418b20ba9040c83502562336e104724cc4618020a6107d0835025a2309d107b84d44617da0aab075582b4c1da60cf3077583a64133208c307a183cf419ba0c9c9108c3db414253c11840082fb41aa60dab0ff58d98415d60ad30679826641d32092906948360467c30ce9064e48f8611560eab05a983b4c1b561feb07758c1846cc121e187e6837b27dc30a090428835c26dc30dd9048a83b6275c309a9052c4ab8611d632e1846183d0c12060b0312704d38617060a129270c2fb413c60d8307c188386193a0a1307d582b4c18352761842182d0a76c30f3506ba4ad861de20d4905a4828227ac309b305d983ecc16a60ad306e9823ac1f560e1b1b304b98619120e789b30c2fb413c608c307a18240c16063c61864e83a0c1425346186908ec0248c30eed05b68282250c30c2d06f64c18617da0e7d19904fe8613460c0497d0c234c1b9537a19410836aa4f4308ab181083aaa57430ad305554ce86180208e507ad8236c15b60e9b06cd8396c15360d7b05638350411c60ad1058a823e255430d5304e982d4c1ba608eb06358b90249430d5306c04e28618c609129450c3d6c15b60e9b072d83b1c158e21c09390c314c14853b2187cd8371c7981332186be8327246430af11e90c3b441a812d219b208210c1016342105a14a4861eb60adb074d8396c1d8e0ac71e608258c15c52a2184f8833c415e20f3107a883c2268430b530475490861d620b2d06784a08616a608aa9810c2d4c1da60dab07758b9026f830fa905d48ef0614ba2bc1850c835026783084b046183b4c1dd52dc1854d82e6c1d360f9b05a38371c43833cc105714fb0679820ee29760c2fb410160dab064e828f41a7a0fd89160c3a54798308e506f18254c1ca609129c60c32a41cf128c195008261a618308eb0461483061f3609869fa0c30042fda09a906d48350414ba3341852d8396c170d3d41874d82a1a5a830c9d05a9836aa4a830b3b062c4e5061d360b3a94a0c2ac419e13141854383a6c1eb53e41859883c225c83298105f64d9061e72084307ec4e90614320a5c9520c5fb41bfa0afd052e4f10610020bed04da83ad47f020b3d06c08355419393f8185f68354c13a60b5306e982d2c11d60c6b075a83d0c11860b3d046e8327253030f4304618260c1c060c9c9740c5fa418b1368187788278c1b5a0eec9540c260c1939328185f6832741e7a0a99074c83614155138818778821fc1dbe0a089040c5fb41dfa08fd052e4dc061a1a0f0304614ec06161a0b7d055a4cc0613fa0cfd052e4f40618b60cba9680c5fb415360a5b074d8396c16760b87052c827f414b9360186a0898061e120b9b1500c3e6c1bb53201856982eca44030ef107b7833bc14113401840083bc41aa609b306c083cfc1411) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b16e083a6c1cb60b3b05c3831647ceb0bbd052e4b9d62fda0edb06ed83f6c1d360f9b072d82d1c130e0bc71f62491d6100208e5064282914155e0da506188281418920a2106f44aed617da0c9d07be836ac16a60e6a9adac3bb41bda096d06b682db41b9a3ce512228e2d4544926b585da8239415da0f2307718338c12a60b4d07368fd52716b3c351f9a8335a616b38550bf6482d614a609129f9ac23941e8a2335068b8315c112e0b57126c48cd64a6a0c2f071782cbc5ea925358bf68378c16ae3435042e83b0c13860c17057b89da412fe24651f6a89b12786b08e504dc82a5a686b09f106f18bd541f5a0c6d04f3825dc185e0cbf048482bbc18fe3ba51f6a8cb5414c60a351542823341e220b0707cd82d6a7dab0c010750838d415420c591a428333265ab0c011fa08a0e414b22d01079d835041b3609d505038fd561e46084c97aac300411ca17ed06f1891541f920c29062782b3c72ca0a59043182cec1e760cbb074d8366c18b60ec706dd8331c12263cc1075283b8c19260ad8922ac3e5c77293855859d82aec1d360e5b054387fec14ba2795856a82ed2772b0a97062b8389c5b292395869182d1c1dc52d958600827c4662a0d9107c8831041c1208771a4a8298c550a0acd049b82c1c4d8a0f9b05ad83c42692b08e50bf689ba41d360b3b05a3829641b520a5d15fc8254c562b0d2307714cc5679f23ba50608820041de20bed04f188854168608eb05a98354c13661feb175882824554a0a12910ac3bc413e20bed04f1825741a060c9d0509830f41a7a081b050d8386c11a60ed306e98302c1be60fb3072c82824107208890784899a416220e969772c300478ca2dc1052c8316413520ea106a04f3961de20f0305a1823ac16a609b30ff582824511217e117584dd96178e0e5b07ed4ed961bc60edb07ed83a6c1cb60b4705e389de41ec539658600823942fda0fc9041482b3c185e0e2f0597822bc1f320f451e32c2cec5f720cba9a32c32c419e124658bf68378c158627690ff78338c2fd20cc71e8083162774b0801077882fb413c6383906e68e29416a60d5304d987fac14260eed144482db45d620a091552c3a2417c2388506c08327410420c3d13344e29617da08eb05a182574193a0c3d077682db44d8a0cd7074b8f8141b520a59059d832ec1d360c5b07638331c1f2e0d571e6083b8c124622049512cbe141706098304a18395c684b0bed04f18c8141b560fab05a982b4c149609cb04558246c18360a130776891c41bda37d9141882d741eea0b2505f0888227d8b0a5d1762cf3047af136c5943889dc24d8b0ef105f68278c1dda096d06b688d1416a609b307798202c3fd60a09072c8a22414260b25041c8e2141a7a0c9c91a2c2fb413c609cb04758d1e412ba0d03064e8284c1a7a081b050d8234c1da60c0b0615837cc630a0e5905fa820e2488b0dab07d582d4c15a608eb060d89bc25f0b320506d583eac16a60ad30455823ac18360b4314c28395a4b0b0d11041a83032530b343104f14c61678b22f3890c2c2fb413c60a8305c18260c6af13a859830839ba550b1fe90531828d418b208cd1a42c2cec490b0e9b04834e21617da095d06ae82d0c11263fb906754dc1614c60a5c9382c5fb41bc60bfb0bfd83a6c18b60a8707638331c14ba290584898f3041f460ae29f02c5fb414ba28391dbc82a1a740b097d053e83272640b3061064b488162fda0de306f68373457f20a5d06d48296416760cbb074d8316c1d8e0cc7157c4afe61bc60a8704c383a6c1f360b4706e38abe273f30c0105718b704198e0c5b065d8296418b209a915e04abe6798232f984898218c15c53cf98bf683b6c1bb63339074d83e6c16760987052c831641b523a4093bcc348c12253b79874d85fa44a813379877188de61e460a5c9ebcc298c15c52d79995c829726af30a13064e8344c1cba2e790bf487fa450712e7984728378c18b20b3b074d82eec1d8e0d3905b28244a68f30bed1bec82d0c1aea098305ae832727f7308d3068d4bee61d360c5b07638331c43812bb98646887426773096d077648ee610020bed04c4823d41b1a0add1c984a6e610022eb905f6486e6107a0d9b07c34bae6108608390606822f41a420834995cc36a414b122b9845583bb279730eeb076983aac1dd924b987bd8e2e611f60e9b06cd83bec138e22c0979ccc7441e853739874d83dea4e730dd106c44ece61c5a0d7e959cc35b414253339860083b6c1bb60e9b07cd82cec17363e68949cc2fb4140633d904614f8e656c209ec971cc380c68713639847583bac16a60ed304d983aac56c20dec961cc83241db5343984be8230a48730db105824e0e655120dec941cc5fb47e820a5d052c8e504150d37d98455823ac1dda0df505a14cf661aba089291ecc278c1de6080b0ff58396414260f8307ec4c76617da08ab065582d4c11a60dab06e5832741c060f74916cc296418b21fe91fa04d366152a0ae2926cc300414ae0cd707cb8355c11ae0e2707308218476b30d4115acc2a6c17360a5b074d83e6c1cb60b4706e382e1c42b1315997c8836aa42b317ed06f18b70479820a63043183b8c64b30a5d112cc248c12253c598400830041de209f105f685fb41bc62a8906f68a2241b9a1feb040d8306c14360e1b05a98234c15a60ed306e9822cc10e60e7306858292c139608eb04f5828cc1816088b066983eac1be60fb305a18c18414120c0304ae83c0c1a060c9d072c830f41a7a0e3d18048208414020e110610832a449520c2904128278410060c970600827c4531226491cd4899a41c82099106c883e4416120a37057b827dc126e26e9074d83d6c167608f1062c829641dae0be90754887841e6e0d3705118e024130a3a509374c5fb41bc60907054383b1c159a0a5d1e608218c1b520913052c8248c19760ee3062d8331a4ed30c010bf68378c15860ec304f78338c168e0cc7074d8316c15360cbb1f34ceb841a812e6986a0821a414b92669860085fb41c860aed052b8335c152e0c57046b8fd0414b22d01059d822ec1576) (ReplayFast.packedGroup 6 0x8c3057583bac15a60ed3079583aac78260dec9f09c200417da0d9507ca835d274270ef104f182b141d8a17e49e09c2a3418592c138400835d411820f749c09c20041de20f61057083dd27fc7296319b18340c79c623629df1c5fb4150e0847052e828d410f92de3872182bb4167608bb065d82aec1d360f9b062d8396c1db60807066d87fec111a3b909e71c2fb47ac633a305ae830b41a560b2b079582d4c11a60ad30ff58372c15d6270299b1ca7d413c523639ab18230a7ac7098305a18d58e15d62563856983cac18592963877b8da8c40c62e629f31c328c11c52e6385f68278c431a0a13069e87fac18360b5305698272c11d60fab064e8257468f12063868189e8a7f470d7d0469833ac118527a396118ce8c7b46212299d1c2fb45a822a229ed1c2fb416ba0d7d121182d0c7a06084304e5837a416a60b729b51c239417da302306818f88c3fda0e5d1091831f416ba0d7d07eb83d146eea3b2305a98272c11d63d029d91c3c2c17d609a3060282cdc48460b430421838dc49b2223c9891c26e4186d212392118230a7c470bed151182d4c1b562c23064e4a88e149609cb047583d547a052c2384c182d0c48470aeb056982acc18e1302384f18284c3fd60b530459831c24f87080105f6837b41b9a279d063e88c3415920ec904e48372417920ca706eb8233c1d9e0fcf0517824bc1a020881050e83474670621e1041689d0c1f0a0f7d073582d4c3fd6378293a1c3bb41ada0b6d12a182d4c1ee60e6b064c83df24a870ef104f1826cc3fd60a0905098340c164a378307be8f10c648708d304798326278870ef105858392c1b960deb068d83d54112608f517308388a6f07096b06b58234c15a6208299c1c37dc11ca0f2f046289a0a6b070de3054d82e6c1d360f9b05a38371c12263cc1158a49a0e56b2350305be82a34185a0d2b059583cac16a608d3056987fac41070e4b06e582bac1eaa270384f183bb41ada0a1306818f40e48e20b429681ca48411e1350387788278c171e2c3d19fe82f341dda0f7d06b682db41cd6096b06b582d4c11a60ad304d987fac1b960d1b05758282414260d03059282d0c11260e8d12384cff6417a21bd1c188c7f419ca0eed05b68df7253fb09631e324c7f613c617e5173e8284c3fd6081b070d82d4c11a60dd30719821cc1a1609eb07998222c2fd60fb305118268c12f20e4f06a883bc41dda0b6d071882824180a098906a785f8412c63c351e328fc425cfb0d03077682db45f7a247d05a98272c1a5637d91db0830b248fb0b33078583a2c17d60e311fd0829925f7b084305a1823ac19d60aeb05a98234c15a6080b06e583cac10720c2d05fa8ed82437b0d8b05c583e2c10960b53046982b4c1da61feb06e583cac1dd60c2d079a89bc412862470905ec2b941dca09e30776835b416da3e3d05098206c11a60c0b100e8d9041a9e0a4f04b18f19444793e3d86818e0f41a9e09631e32888f45a420a4e911ec23941d722f74961ec300418c20ba106a04e0f6403a0a850469837ac1a360e2304494df761de209e310ee8353c403a08d306d98206c14120a13068182c9478ba17e490eec3bc413c609631e328b57414261feb040d8386c16a608d306e98362c18160fb30bf28d90414120a2504928293c53120e4f042782fa41d520b9896aec340c78ba17e50612838941a4a0e4f04278274419460ea9067182be41e8e0d9b06bd4f17617160f8b04258234c15a60ed306e583cac1dd60c2d1a3882d0a4f3b2fad1d76897b47b3a0f1718764f67610020ef105f68278c1dca0f1715508aeb45c820e8507c28361411d60ceb057582d4c11a60ad3053582fac3fd60c7307258372c1bd60d1b046583cac70620a13068183bb411260b6d05d182824731a0d81150e833a41a420c9d07e182b7476020c2c950ec2fb4703a0fc307468327448e20fd5065e4e07617da0e23076e82a62403b0f33044585fac1c6209a307024efb61eb60adb074d8396c1d8e0ac71af6cf30411c525ed84d989eb413c609b307d982d4c1ba608eb070d8923275db09e307b9833cc16a60ad30ff582bac1e8608c305c18f74261db0801077882fb455422bad1720823ac19d60aeb05a98234c15a609b306398392c1b960d1b06798a1b4193a35d1050483bb41ada218d068182c941126398d06c0833a41d31286d870183bb41ada208d10c64beb61b563a8d13d6c2d4c1a0630c095d6c20041de20bed1c18886341a0608c30776823ac19d60aeb077582db416a608d3056983b4c17a609b305b983bcc10160e8b0415836ac14d60beb0639825cc16160e4b06e5837ac1a360ab306458232c1e56084b050482c941126398d06c08a33415ca2dcd0ff68260c1faa33cd0774832f42ff20df9101683a346f9a0d749016c388c4f9a0f751be6c2fd4164127cd877885f84191238c099e6c2e8c14ca0ae9065e4b73610020ef105f6832741f860add047a891c41aea17e10644827d417ea0e59055a830b418e20a310710820e414c928cd85f685f947c9a0c9d07e182b7411ea247106ba85f8413ea0bf5072c830e4529a0ab506164a536130a087104f482c827c9b0bed0ff68260c1faa378d06ba82fd4489a0cbd05d183be41641244d877482ad47f1a21e10611821127f1b0e2305c2830b26f1b080107468388c150a0a7905d182624197a0975051083032731b0be1047a825544771218d84f18ea3414262e411a1087faa751b09e306d583eac16a60ad304758306c491b34e107a14e23613323f51079483c92411b0ef105f683bb416da0a0905928224c1dba09989186c20041de209e3063e8cfc477ea3061073e835f41b560fab05a982b4c149609cb048d8306c488a0b8304a1837b414260eed1bec891c450620f75046083a2444113bf59ada82e0c13060943177a4f7d6180209f104c88364411e20ed694fac284c3fd60b530695830b25deb0bed15da82d741aba36c505a98272c48e13cf58bf683d6c19b60e9b062d82a1c19760a5d0ff4831625eeb0be9062c4ddd62fda0b3b1e3283a6c14c63ec891bac5fb41536))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbed04d58de4c1ba61fed0625837a472b617e50ffc838941b713d87840083bc417da09c905e483d3c179e0a0906d2830c43ff13687840083bc411ca0f4506a28cc1c13020f4f05e78393c7df627c305a9826ac72b609b306e98389414120c4b11254cc1e420e3efb1c0382d4c18fa0dab1cfd83ebc1d5e354a9083c20047c0f0f5f058083204580e3e1307768272c16da0b531a004b01e195608d306e58f84a700f0bed1f7d82d4c1b5639fb07d783abc195e27c311a58e56c6f2627a107128208c16ba2d929cfdc87ec53f73a1318308cf0243f73491137d4fbee1b1608ab1d0989bee6d0227c29d7dc23941cca0be906008b26c12c6223d05cc82f041a820bb10790822141a720cfb07cd821ea76f708e504b1825941b6208849ebdc300411ca17ed075c8296418b21fe90bf48b9a27cf708e505438afe41d36095311ca4a9ee1daa0d40993dc27c41db6093b07bd8241c1e120db1044282734146a0e35058c4beee13e208e5070a8359412ca3b65078448eee180209f1047285fb41bc63d3b05a383d1c1d360d9b076d831ec1ef60a8707638209c1af60f091e608294c1b620913044282c141a460919070c83ee414ba0d410552839a41fa20af89e9dc5fb419c60ae3069183c8c79822bf904e3829741b360a35048c8311c10f92a3b863d83dec1f720d049e1dc30041cc2086106a0490ee15a60aab06f64a0ee18020f5b066d8f3d41d360c5b056a82a6c197617fb05da829641c6a086906a04976e15360b9b074d83e6c1eb60ddb12108db6e13e22d9104724eb6e66220a5b1aad8936a45b72b3904f14f36e1bc60ac705e38a41249b708e50bf682a6c14b6358316e083a6c1cb60e5307d182d1c170e337891adccc4414b62b591aadc396c170e20809cadc9a6c13c5295b847285fb460b608c904588a4ac19e20f23069183d6c15b62bf9074d8396c14ba0ec705638bb1260b709f1047285fb473360f2306918b9d457f20f09052e8332419a20a63145082bc2733709f104728a4ac152a0cc91e254ba6e12520b29079249a6e11560eab05a983b4c3fd60eeb1c494b26e16760cbb1bba83a6c18b60f2307638331c7d812f1b8bf682a6c17360a5b074d83e6c1cb60b4706e382e1c79822fcb05718d60c1dc60fa311bc4b86e587a0a5b15ac8396c170e2fca990dcefb41ee1221b9b9c82d1a78370f250bf24b06e72963feb180d8337c117e35ea980dc2fb463d623aa9ff5c23944c963dab046283cbc177e0a17071f83bdc1dfe234a9af5c2fb466563eeb058e8c7ae1e3a17e716954fbae1de208e505f68278c7b5623ab04ca8227412ce0b67075b836dc139e0f5f079f82afc137e3e1304e58372c17960fcb05a98234c1da60dd304d983bcc3fd60cab067582c6c3fe60eed06f68230c16860d6d05b68373416fa0843050982824135e31ab04ac85fbc1a260b251fc583ae4112608ef05e1884aa47570f171f954f6ae1bee0ad706938383c111e0d0f11a54c6ae10020bed04ca83654172a0b6706db8273c7c260dcb046983d2c196a3b01055a83734135e0c7d1c654fcae10020ef1169583d8470263f4b18494ccae1e5e0bbf050b8b4ae1eae392b045b8972a725709171ce54a4ae689629411da5484ae2fda0de31be58bf2c48560e9b07638f304122608631e328e7e45af1242b8bf682cec168e0a590671836a46e092fcb998085fb26f970de305438261c1d360f9b05a38371c798220cb04894972e172e39cb976583bac1da60eab1b4088d2a5d9708c3171c8de4c6d0233f09565c3bc411d60eeb05a983b4c13660eab12304e32e56b22c3c9465c3da416d20a649065c218c11c53f4b971c8395419d62fa1047a4ed2e18022b591a2588c8246972d4b1bc989f0a5a97097d1aa5c9e844f85254b974088b6272970f171e89831f440e6324a9f25c38fc142e0ef713e14992e11ca0e8f046285ffa64970f571ec54892e1b4a17e49e25c3b8c58720f089a25c3d6c15b60e9b072d83b1c158e3ec09fc5c24942fc208d89bc5c2fb461260c9d19d1836ac51262c129ec5c8fcc6d020eed06f6835b41b9a308b1a458f84c1b9608d305958f04a75170bfb05a382f1c176a3cc107a682b8a6917306106d582d4c1a563c129845c2fb47216260b1d0982e2c109608d307698372c1dd60b431e818260c16ba2bb49c85c2fb4183a091d1f0983df41b9608d304b54982e10020ef113f98224419220a9107488275c196e09b7053b835dc11ee0901078082a347fc527f3840089f0c1c020a8d1e7148fce17da09e30455832ac1d5609ab05a98234c1da60dd30599826cc14e60b73050583c2c17d61feb04198372c1a360eeb06258e04c7c260b431d098de4c10860b8304c1835f416ba0d75047a831d42fea0df505098a4e419ca0b250712834943fc2080107788280412020de90504836e450e60c489c39c2584192d287384d18201412612073840082fb4190a0ee511598380412020b0107ab8a6cc16aa0d7d06ae82e5c5b2529b385f68de4c61260ded16098df6416a60dab064e82a347ac522b3840082fb4151a3a53046983d4c1b6617f307258372c1756081b068d8e04c7c26383306618205c1eee0cf70697830fc1b7e0cff06ff820741c3a0e7f0747836041eaa0cad04108c54c15560ad306b58c94a70670801060083bc417da09e31f29839741afa0b5d06ae83d741aea0893063a8c54c1d560ed3077582d0c10860b83050983314138a0a67045b82adc199e08df04ef82f7c107e17f1040483b7c1c1e0eaf071f82fbc1eb20d8104b08a624115a2201041088dd445b20d41076a8b78a62a70ded1ab18f40a7ca70bed064e8de4c7ac60dec9d29c2cac195628609929c5ffc1efa2b5906c283a1466220c9f04af8300456b223130568835026f270bed045583aac16a60ed306d583bac56252d9390c9835d41b9608d306558da0477e9219384f1831d46fb2230d05a9832ac1d561feb046983b4c1a360eeb04498e24e69c20b429449c2d4c6fb1309385f68272c1b960b530469836ac19d62b13864e8260c1685231387588b40a7a27) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d075a4a17e69220dec982fc278c3fd623d904328284a6f3f24b9047249e7e180e0a07074d8366c1d8e0f4716cfcf30415c60ee307918a27a533f08ab075582d4c1da60dab0ff583bac59a13a9f87788ea445d21329f85918afe2453f0fdd1f3a4f27e19aa342e964fc2fb41e860b3d1c9783ad2513f17ed1f3d8dc12413f0eeb076983aac1bd9371f87018340c78c13b1f877a8d52a563f0ef513e14cc7e1db60ddb07ed83a6c1f360e5b05a38261c178e3a1e908fcb07c443d3e1f85f6834fc71023251064e4e87e11ca17ed04628b1da443f08e5046288fda583f08e51a0fc231475b5241f8bf688204176a0ee3057183c8c1b7a0a5c9bf7cab2c1e8527ef84628335a77df0de307638209c416923ef855583bb27bdf20af15b04b7be11d60aeb05a982b4c1aa60cf3046588eba7ddf0bed07b9823ac4ddf0e99079e83d0a55df09e305f187f8c7cde08c30475833ac15d60b53046982b4c1aa609b30745838ac1b5609330639824ac19e608cb07958ad8413320e991f27833946d9d3e6f85f68278c14060f13064e836ac17560fab063582d4c11a60ad306e9821cc1ee60d8b04c582ecc13a60999074c8ad84675f36cf0bf248ebe133221af074c4b6be17da0c9d19a7836ac11860b531a97486be10020bed04548277468c20d809d57c32ac4a6e0eaa9957ceb6c455f295b1e57c8204595f0987110783e6c1bb636da9457cad846c7220af85d983ecc15a60dd307d58386c59a12b2f84da83ad41a420ec106c04b4be1d0a0b5e9a97c2dac1105252f906088202725f243b04654a4be1b0a0e85060f484be2fda0de3072182b0c1d860e9d1517c5ff419c5322f8600833c41b820f709617c22c41ee1342f8786821d2485f0c011d6d88fdc41020a8705c383a6c1cb60f5b052d88c82579f0bed066e8280c13323d8f05a983dca4b9f0bed10708278a539f09711e1b827b2439f0b5106c083ca467c136cf840083bc41dda084905048a32c1b020cc107a082622499f0ec707a38d7b2519f0c7105fc834c2419f0cf11510832c41a81374f840082fb41d92349107764cd3e10020bed047582bac16a60ad306d5833cc193a0ec904cc4f93e10020bed064e8280c115209dd079483b7411860d810775834841da63b01042585f94164a363904a88aee24f1f09e307c582bac2fca0f1304614f63e17da09e306d587fac14263a1314fd83e2c19ba0ad30679826624d1f0bed16a088c3a551f08e5054a828546db60edb04ed8376c1d360d9b07cd82d1c11f60a7b1b87c258c160a08e3065183ee2661f0ebd052e48c3e1ee60d8b05b5823ac133217e5046182d641105210f8600827c415e20cf107688334411620ab11b004883e180209f105438261c170e0e9b07cd8396c1eb60ddb052d82bc419e208b105588cfde65ee0f0891fbc300413e217ed126d8a1dc15e20cf10768833441a820b3110bb4dbde15e20cf105588f3dc65ef0f5106a048bde11460a5c9e7bc300413e208b1055883c245aee0d40987bc3d0c3fea0eb49fbbc3ac412c63337067883d6c1d360c7b07bd83ee416092d77876d83f6c5cea0e9b072d8275475152177878483b6c1bb60fdb074d83e6c1cb60b4704c382f1c58ef3cc1077183c8c1a4633b6943bc5fb41eb60adb1a2583a6c1cb60f23069182a1c676f3cdb052e48ede16a60d529edbc2e6c1a812db7840083b04155125b786ed83e6c17360987161e8bf2c79f12eb798a0882026d6f0e29135bc274419460af904bd835ec1d360d9b054d8236c66220af0945bc23cc19e608d3056982a2c1f163c1a939bc2394110a38b9151d4ccde13a20ca307588258c643535379dbd83c224a6f08d3076983dac1dd6088304614f8de1c420d80971bc35ec4d220f70931bc25541b013a379be588202546f3a0505f64c8de1ce20ded1e1bcae8415652c3787788c35c17e217f10ff883c5c67ad20378528831441c452fd78472832141a8a0e4f0628839e267af085713e18d75c18fa27a09aebc2fb44f86234b1bc98e56c4f420b5d06ae835f4164a2d929d6bc3c246eca0912996bc3b6c5cea0e9b056a82fec180e088705a389ad261af080105f68ec9c76ae089d04b38f81a76af0ef105f68278c5cae0bad05e78da044f420cab1bc98234c16ba0dcb06ba4b95e100208e505f68278c562e0ac90764827241b920f2706538375c1e9e08cf076783f3c145e092f13e1822ac19560aab07558e56c16a608d3056983b4c17c609b3078585fcc19e60eeb15448b74411860a8304218213c18fa0a4f055c8ec5c171e271706a783cbc1c5a2b591d7d49c5e130a3d869d8bc3e1419312b1785cb8cc5e10020ef105f68278c60ce234b13e1822ac19560aab1bc989e8472b60b53046982b4c3fda0e5d05ae8357418fa0d7d05f1826cc14e60dab0ff5820cc1b960ab316c98aa2414120d75047a83b9419ca0d2505418210c506217f50ff08312416820c3106b8837345ace08af04fb8385c1f7e0bff0fff82d7c1cde0d7f06f78207c49b23c3505f4888f47c0a0b631ca08ef8a5acf34251e1a8365c18ae0b57044b8345c2fda0de3126c8c99c1d860c1712324c99e1aae24d904b183a5c152e0f9707138bb9443093067840083bc416c20f6104708338415c2092704538319c1ace0ae706f387f9c524e0ea717938285c1c5a2f1b1c09837b41396082d05a98239c1016094b041582ff4787629b91f3d8b26c7af60ba69793c2fb46f261fed18ec4ec9e100208e506428f89c15020e81149383a9c1e8a0a169493ce04c1b963fa318494f89e11ca334713a38fbec16a609b3053982dcc1e160dab05f58bf1c778e0f4f04cf8a7ec188a0eae97e3c239418be0a45077f4ef1e1de208e5050482db44f860cab07558234c1da60d1b07758230c1686084305c18260c72b63cc706a7829141e5d3cc784728de4c60c2293906d1838947e8e0f45123a4fd1e11ca3a85072283a7a4e8f08e505cf82914177d33479b4382efc7df60b5304d9829cc16e60a0b0785836ac7b0e39fb077f838fc1de20a0905b68369418620c490488828447c96) (ReplayFast.packedGroup 6 0x8d3050083ccc1a615491840083bc416660dab183083d0c15d60eeb056983b4c15660cf3042583a642fca0a890638838841a614711ad888335af623243b067956c46cfc20f57318852c4618b20c19040c8b9a2c6230b572e8850c461db60f7b1a9b574467cf608973ff08315c56b22c9b07138345c49b2691186cb9244611ca17ed04b18beeccc220ce3057183c8c192a0a5d060c83162cc230c0104f8823942fda0b4707a383a6c1b360edb063d83dec1af60f0906d88edec160a0819060c83ee41a820a5d065189bfc1fa20e69048a82be2ffc30f173ef083e14192d4fe1a4e08c9ec14724140b3f0c27c411ca17ed06f182b0c1d860dc3060b82bdc81820d5ebef0c300413e20aed2a3099984ce826ae104c883e4416ee0837043b834dc1e6e279f06518258c1c9a0a4d06719338419aa0f4706898366c190e0e6cb570c325c69220b5715ac8f9ec4f3e6bc106cb8389c81c14ce184f18284c3fd60c1b05a982b4c11d60fab18308fbbc11862bcf12e7503865f7609970600827c411ca17ed06f18328c19c60b4707a383a6c1b360edb061d824ec1ef60d7b07c383c241b623b7b19dc9ec041b420fbd06a08297416320dd507e8839a4129a083d057c82a4c1a2a73c1051c83922ccc30c010bf6820a414520aa705eb838bc129e0b4f04b197182f8c3349110f0571865f760ca306828886c19c55461860085fb418f20c5105129de8410520a29055382f5c1c5e0b4f04b18beece6020d04bbd0c27c48d42085f05d782cfc19ce0877053f8258c7cf62fbb1a4883bb412da5aa104f8823942fda0ce3057183c8c162a0c95054a8f30414ba2e751bcf8271c1e120d9b06d88edec1a0e0fbd04e651a86151a7ca1064b56a86168e0e9b076d831ec1ef60f0907dc890e2f94362c106899c282d9430d5306698274c16a60ad306e9823ac18360c6b18308b342e1430c0104f88d2441dda096d2d90934841b220f9105bb83cdc12c65d21056656c86180217ed062a829541d7e0f9f04b182334ba43090731808341a9a430e2705ab91882aa4309f1047282a6c13360b9b042d83a6c1b360f9b062d82d1c11f60ddb073d82b8c1e120fb9070a890e28c4309f1047285fb47cf62b5935e0980841d360b47067182b8c1e460e15058a83254152a2e75052e92f046f3e0f0904de8edec1b2d602184f8823941bc60edb063d83dec1d8e0f0907dc8244c1eca243906cb5af0612c60d96a5e0d27041b2d73c1867182d1c1d360ec71e608efbabb8317ed07918a27c14ba0a351e6d82ed41cb60f8d078382332938309f10bf68258c4776327b074d82d1c19c60ae307918f3045cea0a5d04e383c24146a0d9b06d88341c139962c184f18284c3fd60c1b05a982b4c1ee60d0b06c5827ac1c1617e505dc9d2041af20f29051158306f2820af8a060c338c168e0e9b076d83dec1e120965121c59d06180209f10bf68315414aa0f6705db8247c1f3e0ca304b18338c168e0e9b076d8241c1e120db107665e5061fa20d40aca0c30042fda0fc9041482d3c53fa0858a0a0c27c41db60c3b072483c229c8309f1047283b6c1ef60f0904b282212b4830bed05a1828f41185724184008360415520e21064c5f10613c60c51051285f94f0820b130581832a416f1784184f18284c14460ba505dc835e2a0830e233020c278c1ada0a1305928224c2fca0989324094202cf03080107788278c18a20a890428880dc1dda17e506c083e4c51960a13064c8224c16060aa8b2c0dc6041fad4581a8c0822ac16a60dab183093a02e3032b591e1d54606ed024e80b0c0cad64787633110bfb57a0678760c96b740c257416854e81926c8325aed030ef1183083eac15a60bb3050482db48e014a8185fd85fec1d360c5b07638331c5b3d5c81b50092c0416fa0a56ba40c326458a20e78b240c200418e20989061083604519e0f41064c542061002094305818340c1cb20811053a8a6e414022584b380c2c9456714701848683bb2f6030ce304e689214168d4b01b68092402e6030f7b047d98c061d360d9b05a38271c43816d0187ab83c5cca020a56aa80d640411c965018586820b410ae6900ac80c3d145e35690198ac8a8da92030c97058b8300411ca0c6105d082d14112e0cd705ab83e5c76b16601879f821fc6d0237a1151b5a8061a920b4907a4940041e2e0f5705138245cf0020fab056982ecc12ae0b9715b05e00690023e89042b8a8da90030baf04d78a8daa0030d7d073e82df41cfe08e706e783edc7c3d3bff87c28a17a57ff0cb9142f4cffe11ca2d7f0bf64f7fe180208e50bf689bfc7b7e3cc104a983b1c57f20e9b059d89f7a4dff0c010bf682d1c507e0cc6917fc2314168a0e6e967fc23942fda0a95044a8db6c1db60ddb074d83e6c16760b4704c38296418b20ae3114f83b8a5aff3a7f054a8db6c1db60ddb07ed83a6c1f360e5b05a38261c587d3a7f905f8f3046c7e3d3f0bf683d6c168e393f07718376c1fb608a3059183e6c1cb6098719db4eefe17363b211b1f4cefe798225be91dfcc57c6abd3dbf87718ca7c6b7f343f0bf6496fe1bc60ae307718218c164609129f5fc883c56b230bf07ad82b6c68960e9b072d83b1c158e3cc105718218c14c63258985fcdbdc180120bf87638371c178e0e9b07cd8396c1eb60b9b07ed8e4fa7a7f0e9b076d82a1c57be393f8600827c419e20af105688234440a1363f8bf682a6c14b60e9b072d82d1c170e2c3f9a2f83b8a687f0ae307718298c45ed283f874d8316c150e0cbb13ef4bf7e7d12387305d749f7e14b237c1062c4af7e15b60e5b1e2f48f7e17da09e305818240c14262bb5049e8937c11360c9b046983b4c15960a2b1d784ab7e1b560fab05a982b4c11560bb31f1c4937e17da0a3d12d84a37e17da095d07ae83d627ebf0baf0437839bc18de0a6f06d78847c46bf17f70756839ba5abf092d07874d57e1afe0b2d06c74e57e155a08ad07874c57e1e5a0d2d07874f97e16a60b4b187b4d97e1bc60f7b07638e2841609325f84da8237411853c5f8bf68d12c68bf0b2304518ceda70bf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca304e88258c1d62584920a4832941ee226b707ad82b6c1c520e9b072d82a641ef60ac706b490ea611c60e150442576a66c7259a8b6d4c200417da3c41059e83484193a09dd054c566a662b271a9053f946a2e353402906f6546a619ce4d88b0d4c299c17be68a8bf54d2aa4662233ff104082a1c130e0e9b07cd83d6c1bb636db2b0452aa614b6355b1ddf54aa617da3a1306c583e2c10960b53056983b4c1b563d8f067983bac4dde0c9cb454ccabc1dbe4f291d098362c1f160b5305698354c91114f2986c283a14143e598904cf51ca6bf925d29070783e1474260d8b07c582d4c15a60d533f84574a650be0f8506c282a3c164e0c0f0651823941bda08ab055583aac692223e105a982b4c1da60d85074287fdc1b560cf307758303c141e08a507a18258c1506402907879d524c5920b4707a382f441d360d9b0543835ec41020af90714829a415320d691df1500a617da7c892a2457f26111e368107c28d242ef930a870763882047d8147c984f88239412f60b4704718338c1c2a0b15064a9afc46f3e0af90784838a476f60d69054c51726180209f1047282a541a2a08e305a383d1c1d360d9b054d83b6c120e737106bd83c241ad20db1052482a64139a0e2906d098302c5930c0104f882394ea920b4707a383a6c1b360a9b076d8241c150e0ec739b8835ec1e12208106b4825941b620a99071496d24139a4fe1071a83454c1815b4985f68378c12da0ced04f68244c47c20d1313d08e56c19ba3aaebaa4c239411c60ce304a98e8daf29309d107b883d6c67420e9b071a8241c1d994149847282a546db62c39047153926a4920becbb24c387c194609d1047c825ec1d360f7b2524c258c1d620b04a924c37b411560eab3e4482d4c1da60dab077595126593e0c9cb224c227c194609d12c24c27c411ca0e4304b183ac4551e0f7107ad8336c15b60e9b062d8396c1db60c7b07bd939041c8e0ac70784835a419c67b71054c85ff4162a36b6a6c4ccabc1a3e5989042f596261ece0f9f048f966261d622a8f199b526261c4e0c57214454626180209f10bf683f2414520aa7056782d3c129e0ca304e8833e412f60d7b2544c3a6c1b360edb046d9e222851332af052b5f22617da0aab075582b4c1da608cb07758c97a8913096335f85e2266db60f09079883dc291130cf30465826641d322b2f04005fc2610020ab30679835c412e20999074c833047c6d7b09844494dc2b6130ee305718218c44b22e74a984c883c5481630991078bf2a86130f5b1ea09d422ba13220f15ac8c2fcea1317ed07ad8336c15b6344b074d8316c1cb60ec7065d82b1c79820a59062c88a7c15c54e0986008df042fd95609906783002cc1308ab055582d4c15a60d5304d982acc753d520986968bc6ac4130ef1042482e24539d5c098400825c4136a0921131b55026a6e20c7d07ab9e026ade20a56ac04c5fb41bc60e4306ee8348c2ffa0ebd055e8edec11f60afb06cd8396c138e0f07048996fc619da09ccb5f8c23942fda0de3072183b6c13b60ddb07ed83a6c1b360f9b072d8291c168e08fb053d82f1c798208e30651837741a460fb90bfe8244c1d7a0d65068255bc613e20d17062b8355c1c4e089705ab83e5c1e2e08d7066b82ff41a5a2081064b82a1c1d0e098706c383e14d9420e9b06cd83e6c18b6349105a3823ec1bb60dc7073d83c2479827b712e188365af6e308e50522825941b62370eb9b8d0c4413e15371bd38832141eae75712eb8c2394192e4d7187a28335aeae308e538b89f184d9420cd71a4882914f0620d96b8b8c200411ca0bed07648272417920f2f06a28393c144a2fd7192182c2af4e37c5104c283d5ca4e14a7186d4826a477815271a228904c41e2e4d3105ab8315c88e20c97068b8225c49b1447187cb8355c112e08d7068b8325c1c4e0cd737588ad647cf62c9b1ebd83a5c134a084321d882d4c1b1617e5051282494132e3c351eff50ec613c60ef30ff59e6c41dd60ed3042585f94164a2430bcd8c2fb413c60f4305a1825745d820e59078182c0c567223deb758c200417da09e30455832ac1d5609ab05a98234c1da60dd306198282c1e160dab0ff583c6c12e60b0b06f58346c1dd60c4b166892cc414260b25149c85f94193a379304d28260c1c7a0d3d06818c3c41a220a0105189f10441a14b3185f68278c17c60ba506b68e56c49be095d15da534c643c22a51045582aac16a60ad304d982accdf214931bbc890142e2632b591f3d92a049c614131878b9f184d94234913c18538c6180209f11e4f82ed465ae0ad5076a83c24513e0d410476826c4f6020d232ee0570c6fca208c307a182e0c13063e6f2670510c6a3a20de2bc18c3bc48da20eed22e88c1841afa0e7d06d582eac1f560b53046982b4c1fa608b3043983dcc1b1609eb048d9a94414660f3306058352c185609f307658306c15120a2528205174613c67e51046183d0c1a060d9326705474617f617fb074d8316c1d8e0cc71e6082b8c1dc6086313bc51b461002715105a983f4c11660873073983dcc1a160d8b0475827ac12364d511830835f41cfa0bab07d5821ac11a60ad30769828cc1e660c0b04c58352c185609f307658306c121667810638828c41b026351302088fbac6a30a23071182c94165274810bf25354617da09e31fa88fbbc133208c3066e8b6bc17c63e6eb8a8c36ac3fd6306116689f94610020aeb0569833cc1d320999047483da4669e08a906c05a94613c60d8b0bf283e4c99c20d032e285f14688a25450ae28c23ac123629392d208de2aa8a30f9706ab9e14288a30a2d1d9c5e14613c6471104098264c1e2e7f9107c295e4280a30c6f21c85fe469f2234912bc85be461f9a3a9ea7c8da644af217791868b89362af230a57066b99f8416ae358336c88315c112e0d17071397a0287230f8f06d7820dc9d016d91864b8d60c7cf60c572ca08b26c1a2e0e2734885a646d9420eed38c8c20041de209e307c98364ca9220b530459839cc1ee60d8b047585f941e860a8905128249460c20d7d063882eace482) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ec526a29c3145a5e0a0f06cf8357c10ce0c1f06519f8e2bd8b0c0104f88239414820e4104c882e441a120b77057b83e04188209f7069b828dc114a0ca3047c825ec1af60e9b06cd8256c11b60f471efa9df241ac170c584f88378c9a8a574506e282f141f8a093f3b248243aae8b0c0104f885fb4ea8a085507b383efc123e0b0f06518274490720c0725448281a9a8b6ad905fb5d516162e08e50bf68378c948a0ac307618370c182e0e9d05ce87ffc153e09ef20a48229413a208f925fc835ec1d360d9b046d987e2948b08e539429aa148d0a0e9f06f782ffc154608a5374283a8c13a209f10bf68378c1d62778507b883d6c1d360edb048382a1c1d8e55b924dc5de16180208e50bf6822546db60edb04ed8376c17b60e9b06cd83e6c18b60f5b04dd823ec17360987075d823c414ba0b630582822141ef208a1048c835041ab209c1066c5ba1613e208e506f1825941aca3ad6a342c328c1a46089f345c5aa161c2e0ca307d35ca16180209f10472974141dc209e105f382e0410820e1707d38369c13a208a504b18efb4cdb2630506638316c1ab67305059a8ccdc11ca089504ec8300c11860aeb0569833cca8d1730587588358411e1630584728238c152a3336ae82c27c411ca17ed24828258c1d3e0def05ff8229413a24d78a482c2394f40a0d6f044f83a7c77da414930fc902e41d367fd905a38325411c57a058600827c411ca17ed3efc82a741b3a0bff07779052413a208a525fc83a6c15360edb30fc83c2411b6096507988366c9c820d7b06b482be41c520c69054c8350419e60ea1056990504155633b8a5fcc390c1eb60a4705a39f6e4545d7df98472957e41bde08a504e89e9e2abf308e520a48efb4c3f20e9b05a38238c162a0eb13f5c587e6180209f1047282a6c1db60f7b2b0483c2412ca0f3104428c8bca9716af98600827c411ca17ed06f183eb418da09e704bb830bc197e0f7f057f827fc191e0f1f052f82bbc194608a504e882934180e0a07070383a6c1b360e5b054d83dec150e0f4705bd82be414d20c69052e835041cc60cb1068c90ea29af3617907848db6c1e6264b907b883a6c11b60a8706cd835ecacf161798bf683b6c1bb60e9b07cd825ec130e5679857c829a416c60a5cbd3cc300411ca17ed203c828546db60edb04ed8376c1d360d9b07cd825ec11f60b9b04c382be414d20c69052e8350419620d190442501e61d620c010bf683dc41eb608db074d8366c15360a872720835ec15f20a690634829741a320d40bedcc27c41ee20af1079889804662155b98bf68378c150e0ec7052e8358c122549b9a72083c2414ba091307de96fc2fd730c0104728efb482920cf119179b2e41d360b47047183854192a3cc11bcf8371c110a0f9b04508f6dad9730c01054d9cdc4a97308a106a0592e61eb6097b07b88241411f168b9af9c902e46db60ddb12978cc7a8173211f175b960e2be7309f104728258c1d622a8f329c83c2412ca3f77319c83a6c18f60fb91b2f58ce611ca0f5b052382d1c645e5809229c82c5415c56539b5f88cc7a8a730c0104729602412ca5521057183504192a08a1139b5f8e613e208e505b78307c114a09d12e1c83a6c1eb6097b047c821e414f60f9b06ed83c246db62c2eae1cc27c41db60c7b07848db6c10f208b1171b823e2b0732c1f1a32890ba90730c010bf682954123e09d107265ff6613e208e51df690524abb20b47046383a6c1f360edb063d83dec1d8e09fb07848f30412ca0f31074a82c14114a0fb8aaecc27c411ca0ce304719afc41c2a0b151e6083c246f3e0dc7079883e6c1ee20b05053d827441f7166d984dd836ec1d360d9b12675ab66a31208aea56cc5fb41b3a6448a96cd6624132d62d99a4882a3413c6425905698334c1ae60cf3046583cac1f560999074c9c564118608eb067583bac16a608d30769826cc1d161feb1e08831cc10960eed29ac82f8c164a33aea9acc278c14260f930bf282894aab22def2a04830b2aab30bed064e8b6dc117a08e9055a9c64418597159840082fb419ba0c9d1f7783cf419d20b5307a1836043fd60ceb07a08330411a60c7304f183bb4ce020988a12cc2bac18360f4304619516416a65058aa2cc278c1ee63eef04cc921641b26374ea42cc278c7cde0a12a82cc36ac59a1605987788d1441092278eafccc200417da4799076482724f6220a98a3ccc335cd7320c85142f5ae661a2e0e2d2ecc5ce6613c61fe306098383c1f0a52a8aeccd906413e208e50bf68378c50be0d8507429926410da0c6d0617832fc1efe0aff078f8297c12c60eb105668241c1a0e0f07074d8366c1cb60f5b05a383a1c15f62d11054a8285411c635bf04428228c661d6499860085fb41c867d1904a0820a414520acf071782cbc133a0f9d04a782d3cc0320963075883c141ef608fb074d8366c148e0b4704e385ff4677d7d1984f8823941bc66e1931b482f141f8a0e1f06cf9292412c60eb107bd83a6c1eb60b47168882a547cc56e198bf68378c10ba0ac307618384c182e0b9d054f8357cc032414907588b44419b60adb062d8396c1c8e0ac7109759066a0327019240c98da477fe098ea40cceffc17ed70199dff8243aa0333bff06475806613e208e506f19f7a410da0c6d04f3830bc1efe0aff142f83a1414be0963075882b34120e576906835f7a62fda0de32f748317415860ec304e18370c1c260c1720a48a17c1b0a0e85054f8357c1d627948af74c30042fda54e90414828a4154e0acf07178a17c1b0a0e8504a782d3c12c60eb10782823ec1b3609db1b6d8ccdaa9d309f104728378caad20bc507e28399c1fbe285f07428367c12c60eb1252483dec11f65769874d8366c1eb60b4704cd83a1c662220811a6c833c2c6d35569075f8a17c1f0a0d85074299624161d5569a394989a41dce0b7f1b40822ac15560eab1a4882d4c15a60ed306c283a141b560cf3046583bac163e0c5f07a19faa410fe09b536d483ad2c4d361a9142f836141d0a5da9059a9ec44a8d34989047285fb417ce0a9d06ce8397c113e) (ReplayFast.packedGroup 6 0xc010bf68316494e20a58b006d3954192d400d84449e0248b695ff5878b9f7d2dfeb25b70796947d2efeb36db12db82a5acfeb0c010bf682a6c150e084706a08297454820935050c821f2fbeb299f06f6577d61bda0bed04f1822ac1d560b530769836ac3fd60eeb04618dc7c1e8551f5b18490c2419e20af10600827c411620ab115ac8cfdacdeb2b59185f51bd618fa5c80bd7ac252456c209b305d983ecc16a60ad306e9823ac1f560e1b2a7a831f459a154f596688a8dcd1e944f5846b82d5c443e0cd6b47acb34460c23f5f0bfb543d61de245b51230503d61de209e30504836942fca0e25050992ed44571477587d59af52f6eb0f23138256dd61b566bd4b5bac2fb413c608ab075582d4c1da60dab0ff58c17c1dd60a13069e83e0cdd020c9cbcbac20b4d201597586e698552d2eb09e30bf18f0d41d2e085706ab8335cef220a57069282c0c8b6a58d51f3d929d4e0ea40750425529d618020b8504c28265c1b2e3dbf300a8328c12c6661107a382f441b360d7b057c8366417527814b83ac3bc4e1aa5fb51eb0501d61da60eeb13b057ed613660b5305f98362c11d617e505a19690417b228df15da52ed61de20f6d3c5a54ed61cea2c36b1dac200417da0d9505ca822d2db6b70b504f282b941f0a59b506f6516d61de20df13d84566d617da08ab055583aac16a60ad30769826cc1996082b06d583c6c11960d6b077583d0c16860c7d04ae90ad4123a43d507be50ad61e2e0bed348083274127a54b4ba5ac29b41d2554b58778962d416da78b5bd8482822b16b080d126f8e0e414e970b5904f92f5414ae0897339a831f41e860cb9064b82ff419ad6735842b83c5c57fe5535068b8315c16ae08d7064b8389c1f2e0d572f408335cbae25208aa9ac3bc457fe0ded068b8315c16ae08d7064b8389c1f2e0d57045582aac16a60ad304d983bcc3fd60ab304b88335cbae2783506968bc6c1b2e3e7b164d8f5ec92220e97044483ce4f362620905045e0d618620a313fea5a0d618020fb5043a838d454f56035856a8ef02806b0f0305a15ff5610020ef1045582aac16a60ad306a9826cc15663ee106c05af5660c24e54a5eace4bc87aa0f1726ea58f56197248d4a1eac200417da0d9505ca832d29bab0bed3480826d41d6a0d43046e837b4100208ab065582aaccc120b53046982b4c1aa60e4b0559835c4b8120ac1046a5eb5617da690104da83ad4167a1ff5040082fb413da2adf14e7822ac193a092105a983554494178d596578bf2ab1ab08ad126d5a356161a48d585be9b952e1ab0a0907d285f92c1ab2cff2e8450356180225db121083ac419b60c5b065d8316414b20819060c94d541a814b5595208cd0478755355860085fb410d20fc1052e8c50416e14d55860085fb41db60ddb074d83e6c16760b9b04c392c4414b151559caf8363ac2ab0a2d27248ece2fcab0cad06bf57956165a2d5eb72ac22649cab0ef104f197e641b9a445506048331414ce0ab707a78333c13be0bdf041f87f8c182673992954832149e520e3ea22ac23941e2e6b9504d683b9c1cee082f06ef82dfc11fe36812fe483bfc692208c506c283a14163e5989062f5ae5613e208e506f192994b82a0fad0436831b413ce09770617832fc1efe0aff250a8323cc32a0945078f97a541de1619587789d2541e3e5e9586c28d2449cca0a09040083bc41dda084907b69ed9499c20999074c8abbc4f1e0b29067482b4c19a60d80ba4ac31e4ea2a0a5f07589a254194609feb44ac300411ca17ed04e882934180e0a07070383a6c1b360e5b054d8241c150e08db05bd83334159a0f710478836f41a2a0ca1052e82be41cd20d40ba8ac3bc41d0a349124729399414120da523b29f85455de08e93db283a62fc2b080105f68a2dc13320e99047483da45b5e0cdd04549029411854a15877883e147ea2349127329af9414115c15844b91f94190a0f8506c283a14d0294415873a8ec7af02b088505d883502d02b0b1707cb8389c1a2e4fe4b00ac3dec11f60e9b06cd82d1ce8c94fe5866b82d5c11ae52d906cb51f961de23491273289182d7cb0801077882fb41f9a0eed07b683e2410924ce13db290d944f1e0999074c831c415a60cc10669834cc1f5621ceb0f2c2394118a235abf72d10c417695ee58bf68883c41022b59185f83d6c19b60adb1a2583a6c18b60e5b076385fec158e3cc105da82b8c17ba3704ba72c3b541ba20bb504a6831341a460d4d2ee05239613c66bc51e088266416a60d2904758fbbc1e8608c31b8082c0ca6c94765873a8ac7af6cb0f73067982d4c15a6605911f754d964b9e0b93134750d9611660cb3055983acc16a608d3056983b4c1b560973054583e2c15d6278f057985f941e860999174d8e23465014e6584d983ecc16a60dd304758386c1e8654590461529961de20df1044498b64190a0f8506c283a14151a4464ba32c3a1c138e208119df51196cb8a6bc53b128355ca0ca0bd726a2541961a2e7ba53bd299894147e093f23d28387aef4b098f06c78303c8f4b0ca335d25ee9615be662505875ae961f2e6625054782c9c181e0a0f2f9283f4410020c0104f88239412c645c9061682cd4994a0e9b05a38238c19c60e15058a83254798244891bcf8371c1e123b7b07cd835a417360a9906a0824a410420e1906c08203c4f220d52a652c200418020a9b39b8835041ad20821070c82a64101e09291970902961b0223b7047557c96180209f1047285fb41bc6096322e4830b4166a47c9074d83b6c1bf6090707638209ce6e20f091e60835a412ca0db1047182a641e8e0e2906cd835ec15f20aa50489833b414a6414123e282732ec4b0d2b39e283caacc4b09f1047285fb41bc60cd730128217415860ec306e18305c1d3a0b9d054f8357c829209d125fc83a6c1db60f7b0784825941e620b04b012d7714bf8a0ebf32c457f161c4e0d970bf699f14153a4ad8b3e2c258cabf147c587de836841c1a0d34b5e2c3dcc19e673c585a982b4c1b561feb05758d982bb8b6a85066b8328c525e091f234259716d5f2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77dd32ee8349aefbb0857048b9ebd2cfbb0b97048b8289c10ae4ddd2dba91dd4c21a0b530569831f411560bb3287a53776162e0ead3146557761d5a65dd9e5799e3411c979dd998f8db6c47ed69dd847283d1417fa0d5727ae82394eeba0895064a824541d720d2d2c6a9b2b4f6ba0cd5184882ed4180217ed1f3d828d41c6a241f052e83504168e0f470791821a41d360d9b042c824ec10760f87078c820f492220af5067a89ce29ebb0d2d22ce5dd761a5a5cacabaec349c111e0e0f3eae5ed761bc60b3b065d8f194f43a0e9b062d83e8c9bd97d5d8687837dc9f396d5d865c8325a9abb797534165d576725e63b4aaaedf174bcba0b0d262e8335cfcba2fcb05c38396c14b62c3d058b5f976985a0b16af2ec35fc1f6e565d048699972acbb0f491f4459976b69a0f0f3086831f476724b00a52ecdb6c59fe0ddb10608bf2a84bb78d528c65f176e8ba090d052b93176105a485cba2ed053419ae0b17052b921741b9a78d5388652176d05a2a3706d583eac16a60ad3045582ecce8594f9d859a824348f39579d86e689362cf3b59ad126c51e76d45a662d35b6839d4afda0dcd2c0e9567478766c6d26ce8ad641b1d4d9db086916d48b01559dbf8e9c2748b3b58d53656823942fda0de3072182bb4b15a3e7b27269a0d4192a091504dc82d1c1e8e08c7074d8366c1f360ec704a383f1c100e088d061a9c4c4929a0ad5076a8a27c14ba0c8333fa8310c12260d233a5a5c2761dee614d22da83bd4662d7f1d87818380c1a065c1d04728390c15da2bb5061e924741dee0def04dc91ab4f23a0b3b045d8c2d41d360f9b061a82a6c100e088d341a5e4764a96081f35ba8ac7a923b08e50bf696354d95a58ad04dc8a624186e6b751f3d89f0c14ba0c3513ca5e8762fda0b3b065d83a6c18b60a870663829741e4677c8ae0ed307415ae4414a60ec2394c21a0ef7061b96354137258acac0ec3ec412c20a8d077a985341e066fed13e18958c15556fed84729d1b46246584cabf6d77d4feda72ed28a68278c1bda08ab075582d4c1da61feb07758284ce75a45eca6f6c3b1c198e091306919df228bdb08e5377682584a31a746d108796134fb5a09b9040f92bb41bdd6eed84728363cc3022b592c5683ae41372080f0ffb92bb61f064034b976c37b411560b5304d9836ac3fd60f1b077882fb413c660ed050992ed48b6a0a093cd68327412ba395ab076c340c1dea53b4bfb6c20041de20c9105489b1b4f6da0ded281682aaaf6db0ad70656989b2d6db53ad063b9b1b4b8da0c01047285fb41dee0cd52c6a9fcb488627ee51848916344f3e3e7b075c838d4146a4e4d06a082974168e0f47043483c8c1d360d9b042c824ec1f0e0f19041e9244419ea74e4b136c3bdc59fe5bad0472571b6115a0ef6b636c3bdc1a5a6580ba36c300411ca17ed044a8db6c1db609db06ed93554e61a0e9b06cd83e6c16760d3b05cd8261c7af60c5906d083ef41e315badb06a8883c192a4a4cb9d6dc534a2a953adb4d6825848b5a710cbed6c3d6c19b60e9b062d82a6c150e0cbb1ebd516b61d5a7e54bcd6c319449bd59ad86968335ad35b51ad1e1d9635419ad51ad85169cab411d60b530ff582394162e0cd7294694ab4d25946ad85fd87fec1d360e5b054d9e032e55b772d066b54ab6192a0c15048a83ae4d2e95cadac6a962b2d95b0bfb0bfd83a6c18b60ec706638f304dc9958ad860085fb48b1a3e7b3f96831641daa6034bf96c30042fda458d1f3d978b2ee5b0c01047285fb4d25a0eb9072b83a5cb1aa0cd504218f9ecfdca0a35071a9393416860a5d06a083d1c18060f230434886e2d25b0c010bf68ad641cae458d1f3d83354bc5b0a59062c9fb94146a0da11734598b61e923a89058b88efce2196a2d863e82ff496aa5c2d06c783bdc1e92610cae16c3ec4bcaa794ca616c3cb47195742d8778837b41a920b4905138245c1411682dbae6827941bca402ca816c2b4c15660a70a016d773417da77cd04759cd3415d577cd85f683d0c879a09ed045582aac16a60ad306d58232c70be0c9ca1e6cf97c969a0becaee6df2246d020b973efa5d73612ae0b972ea682ce411720cb905f299b32939b0d1707138315c1aae0cd705ab8235c152e0f2d3bfa8b86cdfe966cd851391334c99a7d4d07cb8325c1a2e0e27062b8355c19ae089705ab8235c152e77f537fa59336b19a0b16a266c3e5cc19a0c96ac66c20041de2654d064882a44646d60cd868b8389c18ae0d57066b8225c16ae08d7048b975c4d69a5b4d87968b86ad69b654d058b52d361b562a80b9a6c2d4c15a60dab04659b532fa9b22ff047257536122e754cb6a6c327417aa0eb4baa6df7d4144e28aeb2a6ce4bcf5aa6db4bca6d2234548228c11b6d5253617fa0bb4b8a6ce57cfca9514d8681985361dea2c1aa0a6c2c3414ad7e4d87c28affabc9b0b0d31ea5b936d49a0ee2a726c23942fda0c95078a82b8c1dc60a6311bc5a9361a467b74a526c5fb41bc666f52f7283d6c15b6344b051a83a6c1cb60a5d076382b1c124632f8ac26d0354a11a210f071a828d41eb60cdb141d83a6c18b6093b065d83c6418b1678da1c682a546db60edb07ed83a6c1cb60b4705e391232871b17ed1f5f8378abb1b08e5059a82df4177e09af07a2986328b1b0e2d164d5e6361b9a082d068794634aa022c3ca8c6c2ab4e519618dbf46838b48de97e8da5468343c1e92082d07168ad6459363e7b1ebd85fbc10866db4a546c3cb4e51b2cff110f54a3645b63cb8b146c225c1c4e0d1706ab83e5c18ae0a5705ab8235cf119448dad848378af11b08e513f788abc19ad488d847282d14a611508db9868db6c441e210f07ad8236c19b60e9b06cd8316c15360e3b065d85fecd01a650cb986c3b6c1bb63cf9074d83e6c14760b3b05fd82e6c130e650d852c83164176a4e09056a83b5412d1710d866b8b3fc89e9610daffa83734105a600d044c9003411ae0b57044b8355c14ae0f97066b823941e8a0bfd062b924c41c4e2b59068b8b26c7cf63d7b074b8210c6fdd780d854382aecd01b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7f832821c2d5c166a69dd221e5fe0edaba414d052b96e0c1b9a62fcabc1c32e4144e0917346a8295ab7070f9705ab8335cd3ba414d052b9b00c16ae0d57212e5b60e1f625483044c832e41f0a0f9736018215cfc9a47752dba984341b9a0ad305a9831f417660f8b05558306c8b6a0897062b8235c1aae0a5707138345c11ca0b57307e83514148a0997207a8365aa9070b5734819fc0c132a0b6706db8273c19be08bf04df9680c135d7f0387cb9280c1b9a5d0307c7829bc134e08370437836bc175e5d7105ab9b574c21a4cfd063e916d2ba0708e507a28225c16ae5903062b9de4417fa0a56ac81c345c9205690387cb9b00a92070b57062b8295c11ae0e27044b9a772bc070b5704ca82d9c1b6e09cf066f822fc137e5a03a7be9c80ad4070b572bce5280e144e42fcb901c2d5c16ce0eb706db822fc137e73bcb601c2cd490054c0387a482f941a4e0b0f06fb8383c111e0bf722be5200ee3fa55fd33fe93ff4fdfa17f704d782e3c9ab94ffd85648333c139e485cb3fedaff4159209cf3f2682fdad7fb0b573afe8265412ce0b67075b836dc1ebe08bf04df984f2ebfb0f1725de557f6105a0d27056b8343c17ee7efd2f2685fdae3fb0bcf079f99804b9fa088ebf7ec2e5cf9fa0bed05ab98bf4132a089d04b382d9c1d6e0db7045f826fcfc7a7f7cb17ec3c5c90b942fd848b93ef2f9fb082d058b573f6105a682cb67ec2264bae14cfd859a9e3f411326e55287e960f2f1fb4f9d221e8b07c2fee610d287ec31f48b0160fda8c0910f281fb4f9d2aae5fdf69efa090d22be9cef29efb08e506e694df41a1e082d05df834fc1e8a2f1b1e1d9a772a6fb08e505a282efc9afa0d3f04b09a7729afb798d17e596d3494ba220ea2bec3d2410ae4e7d048b8ad8413660bb305a982b4c11d60fab18308f7ba9cfb091715b0826cc17660b530569823ac1f560f9706ab97ef4b0fa2fdf066b82394118a08d7068b8389c16ae7af534ee9bef2b0fb08e5059383b5c131e0a8f0bfb83c3c9ae2575cafdeca8dc7bdd6fbdaaae9ebd29f7b089707cb8315c1c4e0d1706ab82d5c11ae73bca5dec2df4d05973bdb69e8215c90ba6d5d047290cf4c37a49bd05d79f9341e1e08c53efa831f462be79dca4dec2394887a08c5361e586f6fa7a0baf3b5e98434b2ea61e50bfb5daf611ca0bed0bf68378c18fa733d36da82a0c147a2bb5072e97a041536099b05cd8296c1d360d9b07cd8396c168e0c2706e382e1c79820a5d2c6a83214102a0a450557828b414c60f6306918244c14a6096d04f69e0d4539d733d847285fdc46be341ea19ec39bcfa7b4e5518ac8c182da7b08993f1e8335c11ca0f45389e82ff4d3ba3c3b06968ad62e27b555d069f984f6eaba0c7d2ec65f8f611ca0b39045c8279419ae0f45291e9a77410ae0a573ae69e5d4939a0b16a91ec215cf87a69013ae65f0f614ae4b5533ce5b0f6162e0f572eb88215c121a7e4ca21ec255c192e583d865c83d5c121a0f1733ee83d24bfba55dd070757f76e75a) (ReplayFast.packedGroup 3 0xf97044b8389c18ae0f5732618243498060f1704ab82e5c144e0cd7058b8245cdb0564c3868b8335c11ca08c5046b9830c1e2e0d5720615830e12ae5342a061c215c12ae0b573ba192d0c82997743851382e5cf6866343064b5ed0e8afa578305ab92d0e1d5a61e5282154d0e17ca7d42b1a1c2d5c172e40fcbea1c2ce411720cb9044b8345c172e0f1724a18259c135e090d2f015250e1c4e0a2739219b57418ae08d7048b9190c829a0a572401975c49399464385ab82cd496aa6cfd35019710ae48708e5066b9f10c1e8a0c96be21c235cd8855c43848693ef2d8870c5705ab9c10c14ee086f2dc19a77414ae0dcd058693ef2e087)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| pos 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| pos 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| pos 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b4 : f 4 = false) (b8 : f 8 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 16, 65, 79, 86, 92, 97, 106, 113, 120, 128, 144, 213, 215] := by
    by_contra hno
    have : (pos 4 ||| pos 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 16 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h16, h65, h79, h86, h92, h97, h106, h113, h120, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
