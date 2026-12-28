import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(54,true,false),(41,false,true),(31,false,true),(7,false,true),(26,true,false),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(54,true,false),(41,false,true),(31,false,true),(7,false,true),(26,true,false),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 1275125763)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 78624276406403) (.fork (leaf 83022725570691) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059465) (.fork (leaf 114910844559503) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236565) (leaf 18143888236557)))) (.fork (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383))) (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 31338833174565) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64325255864341) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 103915996995733)))))) (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573461)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 135802505322675))) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348))) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901101244610))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 48933166964745)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135043605) (leaf 134705007206611)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 52232775720983) (.fork (leaf 48934106488855) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614))) (.fork (leaf 122609976631447) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)) (.fork (leaf 103972048137830297449857048) (.fork (leaf 136904298930391) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144474900589715786290544798)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127590573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385))) (.fork (leaf 70926084186217) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69826975162455) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4227345))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4325721) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4260199) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4440525))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4424169) (leaf 4456937))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 97) (.fork (leaf 738238467) (leaf 2348851203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 11545744547843)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108312969388163) (leaf 12645390409731))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 15944059559941)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 96217938911367)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 46730922074117) (leaf 84022336846697872777953286))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 13745439023113) (leaf 18143619751945)))))) (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 1946378251) (leaf 33537051025429)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 35736342700049) (leaf 54429248413699))) (.fork (leaf 55528894275589) (.fork (leaf 99517413499013) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 24741897609229)) (.fork (leaf 130303739076749) (.fork (leaf 34637770743823) (leaf 131404458745999)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 64325524299797) (leaf 131781917177864399489368212))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 66524816023605) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 55531042086981)) (.fork (leaf 55530505150469) (.fork (leaf 125907571875973) (leaf 125908377182341)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 40136939708425) (leaf 48933166948361))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 51132458688525) (leaf 59928820162629))))) (.fork (.fork (.fork (leaf 59929625501773) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 130305886822541) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 51133264076869) (.fork (leaf 102762089264516544363790356) (leaf 121510330671253))) (.fork (leaf 52232775721031) (.fork (leaf 65427317923927) (leaf 65426915254295)))))) (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 69825364418591) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 141302345490653) (leaf 141302345474257))) (.fork (leaf 141302345441489) (.fork (leaf 6778806339) (leaf 6778806307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 66528037642313))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147498100659037338227769512) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 69827109511255) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 66528440393817)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 17114816699) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727731888189) (leaf 141304358985975))) (.fork (leaf 141304358985951) (.fork (leaf 4276489) (leaf 4260121)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4227389) (leaf 4260161))) (.fork (leaf 4260167) (.fork (leaf 4227413) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4473223) (leaf 4424077)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4506027) (leaf 4489661))) (.fork (leaf 4456895) (.fork (leaf 4407783) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4522491)) (.fork (leaf 14362001419) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 136349643374616))) (.fork (leaf 14362001443) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 14698266670) (leaf 136351119769646)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 117659824472116) (leaf 136351522422836))) (.fork (leaf 117659958689846) (.fork (leaf 136351656640566) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 136352864600136) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1fb06fb417da03ec1ded837b017b433da09ec01edc3dd81dda06ed0d760576c05d839da0ced02760476f00760fb683db40ed836db05b601b6875b41ad80adb825b005b43cda0e6c066d869b029b404d838dbe0c6c046d0436801b07eb60fac07ad0dd682eb00eb70ed606d6816b41358035b0f56075681ab43558155bc0558395a0cad02560456c01583e5a0f2d03960d96e0b2c032d0e96834b014b6092c012d0f160716fc0c58345a0a2d01160e16c1858085a082d00160fe6e0fcc07cd0de682f300f361dcc0dcd02e6867302737807307b341d9a06cc1acd82b300b34399a0ccc04cdc1198019a1f4d07a603a6c3698169a034c1d4df06a602a68253402983c9b07260326869341498049b871303134089a084c004d87e303e340f1a1b8c0b8de038c1d8d06c6816302636018c1e8d074681a306a3705460146872341918091b0446004687c303c37f03860d8682c3406183a1b068602868243402183c1b838301834341a0a0c020d870303034081a080c000de1ff40ff503fa86fd02fd603f41df506fa817d067d704fa00fa87bd41de80deb0d7a057a80bd073d7c19e809ea08f5007a0fbac1ee80eea1b7505ba01bae1d740d7502ba825d005d61e740e75033a869d029d7809d071d418ea04740875801d07ed41f6a07b41bb5c1768076a1db506da02dac1368036a1eb40eb5f81ad06ad4156a02b41cb5832d012d4116a00b41f35c1e680e6a1b35059a019ac3a681a6a0535049a009af0f1a071a818d43468146b011a0e1a830d40868106b800d07f541faa07d41bd582f500f543ba81babe05d419d504ea807507b560ed406d50d6a82b500b570e6a066a8135411a801ab0faa07aa81d506d5782d500d543aaa0d5405558255005543caa0e540655c34a814aa02550e2a062ac08a810aa00541f95fe0f9407950dca82e500e561d940d9502ca8265006570f4a074a81a543528152b014a0e4a832540928112bc01283e2a0f15038a0d8ac1628062a1d15068a028ae091401150f0a8385018561a140a15010a0e0af830501054102a00141fe583f901f9437ca0be403e5c3bc81bca05e50cf204f2c03c83dca0ee503720d72f057201728739419c809cb0472007287d941ec80ecb86d902d9406ca1d640d6581590259402c83ccbf073203328699414c804cb0e3206328119410c800cb87e903e940f4a1ba40ba580e9076941b4a05a409a5e01a41ea5075281a906a960aa402a50e528329012970452005287c941e480e4b0d92059280c907497c1a480a4a092500920f12c1c480c4a1a2505120112e1c240c2502128209000961fc40fc503e286f102f1780f1077141b8a05c419c58271007143d8a0ec406c5c3588158a02c50e620662c0988118a00c41f45fc1e880e8a1b4505a201a2c3a881a8a054504a200a2e1e440e45032286910291602441c450622811102117801107e141f0a07841b8582e100e143b0a0d840585c1308030a1e8507420342c3508150a02841c85f064202428221401083e0b0782038286c141608060b8741034140a0a090401058781038140c0a1a040a05e02041c05060281010201600041ff907fc81fe06fe705fc01fc877e41bf00bf30cfc04fc807e07be7e0ef806f90d7c82be00be61cf80cf9027c823e003e70fbc07bc81de436f016f301bc0ebc835e40af012f3c02f03cf20e79033c0d3cc14f004f21c79063c023ce087800790fdc83ee01ee61bb80bb901dc0edcf836e016e4137201b81eb983ae01ae435720ab802b9c3970197204b9045c005cc3e701e7207381b39e0b3803390e9c834e014e6093801390f1c838e018e70d1c051c808e438701873021c041c800e07f67fc1fb00fb21bd905ec01ecc3bb01bb205d90cec04ece01d81ed9076c81b606b660ad802d90e6c8336013678236003643eb20f58075986d602d6406b21d580d59c0ab012b201590f2c072cc0cb034b20a580259f0e2c062c8116410b000b30fcc07cc81e643730173380e6076641b3205980999806607a641d3206981a99e0a9802990e4c832601266089800990f8c83c601c670d8c058c80c643a301a33028c048c804607867e0e1806190d0c8286008661c180c19020c8206000670ff407f481fa437d017d301f40ef4837a40bd033d3c13d003d21ee907740374c35d015d202e90e740674e04e808e9007487da03da607681b6905b401b4f875a035a40ad209680169879a039a40cd21a680a69c04d038d20c6902340434c00d03f520fa903d40dd4f05d401d4876a41b500b5304d400d487aa41d500d5386aa02aa405521ca80ca9812a022a401503e53f83ca01ca436520b280329874a034a40a5209280129c3c501c5206290d140514c045038520c2902140414f00140fe483f240f90379305e401e4877241b900b9386720272403921ec80ec981b206b2415900593e1cc80cc902648232003261f480f4903a486d202d2701a40ea4835240a90129300a40f24839240c903493c149004921c4906240224c109000921f8907c403c4e1b880b8901c48762036260588098900c40f44fc1d100d121a8905440144c39101912048904440044e1f080f09038486c202c2603081d0906848142024278042078241c1206081a0982820082438120c080409c101000121ff107f803f8c37e017e203f01df1f06f802f8867c413e003e30f78077881bc435e015e380bc073c419e204f008f1803c07dc41ee00ee3c36e016e203710eb806b8c0ae012e201710f380738e06701a710538809c071c60c70047104380038ff0fd807d881ec43760176301d80ed8836c40b601363806c07ac41d6206b01ab182ac00ac439620cb004b1e08b000b10f9883cc01cc61b300b310198874c034c702980498804c43c601c6303180d18828c008c7c38601862043104180018c3fa01fa207d10de805e8e03d01dd106e881740674609d001d10f6883b401b4786b402b4405a21cd00cd181340234401a21f500f51c0ea036a20b5101a80ea8c1aa00aa209500151f8794039440ca21a500a5180940714418a204500851c00a03f220f9103c80dc8c172007221d9106c802c8f04c800c887a441d200d230d48054880a443920192381240224401221f100f1181c406c4416200623e1d100d1102888244004461e100e11030886840284701080e08830440820102300080ff083f840fc037c3c17c007c21de106f002f0c33c013c201e10f700770e06e01ae1057080b8073860ce004e104700070fe1f600f6103b086d802d8603601d6106b081580258700b00f30839840cc034c3053001308718418c008c3c10c000c21fa107d003d0c3740174203a10ed006d0e05a009a100d087a803a8606a01aa105500150f872803284094208a000a187c803c840e421b200b21c06403a420d2102900490c02403c420e2103100d10f0510011087084184008430410001087f041f800f8386f002f0407821dc00dc181700670413800383f0f60076081b043580158301600e608330409801183803007d041e8207401b4182d000d043a820d400541e094001410f208390019061a400a41012087100310702200420801043f001f0303c00dc082e000e07c3b001b02058104c000c0c3d001d0206810d400540e02801c81064081200220600801f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb051385eb25693081d12244cd2610020d4905a68a644614234a106cd8fa441b923a9105858292c2ed60c4905fa87ec4649317b505404892613da3f889e24c2a8c1c092c49915887aea68930a510b98491266702080d05ed8231a60930c851d3882cc27f130b8704238311c2db61fdb061d859ec3d760aa71f404b62616920bc9056882cc43d7628e10fed8adc27d130cd30b3d835ec2db60c3b05c385c9c3fce09d504ee85d944913095d0f994e22649e216d5140482d24143a2e0919f88268c2f76087b063d829ec768216db05ed87f6c18760de718b08319c13ce38089704c268c2cf60d7b0b6d830ec2e4e17a7067387f9c13ba0ddd1c04c7d0c65e1280985a483074101a1747066385b6c3fb6167b063d8cfc612921e490bb8899c25be3092306314d7c612460d9b06314e7c65de209d51f9882b1410260d529778c334c2eca0d450f998264c1aa532f1866987d4c2ea609b31a78c2dcc3e6524f1857888dc271e309d5052285b1261e30cd3059887fa43d760b5d0fed87ccc56e308470bb28275246e30ded1eb8c25247fc233809ab8c300416920adb0b3d8c5c62e8217910b944f9c615b616db0b834d9c6173a1f329338c38242e513a7185a482b442fca172905b28275258e31fb504414d1c61a320c549238c5b441c61387186a48345412320a1906e44fec62f7616db06434dec676821e4893d8c96c410013bb1840082f7411a608ab068d87cf42d8625b196a887fe273630bdd04698330c174521b18be687cd27d6308d90f5c4bac616160c2a9b58c26742e5126b19df08318a75630c4b06244aac63dda0ab5040648ac63fb60ca69e58c7f9419121fe89a58c282c3f9616b89c58c377445421f329858c27741aba17289f98c2d2419a61fe5040a8ecc62e521f331998c35ec18761fe69e98c5b6c1bcd2d31840082f742f321f99064b8fa444d42094a9f18c388c10652e3185bc82e8c4c6338410f954e8c6144608329518c282c7aa132318b8387c1c2db609db0b3d8379c2f0e20c115284c0c610e61f329018c37243dca0c5497e8c21e43d7137d190c885d443ff13bd185858366c10c533d184008d28415013dd184318d104149935d18f42827124ba30adb06ed85b6c17b617270bf38d5025da3205104194db46161626d1861587ae275a31fff066b85b341bad22d18ba68208c59a317f51a68caf8418c524d1848582baa71a309f10b944a34611561ff89868c282c3d3520d186a48234c154a1ea505fc49d467d220c489da8c7b6c13b60dba99a8c376c2e81235185058312a7aa31fcb0f5c4b54611420bf89aa8c5ca413aa25610b3d4a5461a2a08d304e58256c10661665063287b6274a30bdb06ed4a946500209d49928c23ac11160e2b0f5c4b14614160c0a9a28cfa4410912451841985c4c12e52851854085fc41b91205185058796a7f230a810ff887ec41b91279184858256a77230c510b944ae4616160d9b14c848e461a2a09e505d187fe43d3639918505822aa53230b4d04314c6461b820a8090c8c31e413713e9186a4834541c320c1906e44ea4610021e610bb082a0245230b0b0b8d4f2461a920d1510e0837241c32084906258292c14160b0b0f2d8366c4c413b118bee8200c5a2133118b2585c2c3ed53d1193088366a5a230a0304394d44610020d0b06158a44650420a809888c34e4178921118f82834527c231f3d1708c282c1a35361185ca8218a4c230b0b05254e8462e4608729508c2c2c64230c2b0b5c48846194e0ddc9e08c2f6c12f617289a08c2d2417d20de90718879242d763fe185ed821ea5fc317dd05418320c19e53be185fa8af861b360b0b0bb548f8654821f3c9ef0c2a543d712de18f5c8318c18560b0b06cd4a7864082172898f0c2d2419a6097b0fc38229c2fce31610b94827742fd20b5d04ea87ecc3e6524e185ed87e1c13a928e185a48334c19761ebb0b6d87f6c2cf60de7065385ca43e660b5d04ee4b58617b616ba9ab0c23cc3e6525618b6d82e1a72c30bdb04534a58616ba1f3298b0c229c2fce280106ee4b9862fba09a70b73825f454c30d53054187d4a44c30c010bee837742e4e1f27045385b6c13b60bdb0b5385f1c2dce1f5306a982a0c12fa0835051a828b25b430d49068a831543ed20d8894d0c59942d6531a1869a8263243430d1504698990467820c629350c242c19560bf89550c31942f0932a186f185aca45430de71e50c5b6c2e4d2ca1870982eda69430bdd04698302c6e4223c09850c2f7411a61e4b10e08dc8614160cc31c404ec862fba09fd0ffe87d4a464309e505fc4f4861a2a264104318ff04192a095b05ad8242c2e160cab05958a1024c4326411fe04e88612122a21870a87fa2644317b50bd1837d4161a0a4c9a10c5e8c3ff2092304dc4a086107216b89810c276c3e4d202184ed87c1a7f830d1505ee8234c2f46086306618cf063de6083291e0c345411a60c0b06858282c16161e9b06ad88b0243830d1504698792c16960a0b044587a6c2eb622c19320820cc3de608629a60c352415be0dc89c60c35243ffe1f5f06e44830616921f19054c85ca26e830d491ca08234a768317bb043d85b6c17b60de704538d506500209dc92a0c304c12f939418be98372252830d49046987b2410653e41868a87bcc3f860c629320c34542de608629520c208c18c532418f248252416122c41867885d0268831e9b050585baa7083090b04cd4a10613720bf89820c2d44150120418b6d859ea7f031f3d05408226c11161f0a9dc0c21a41bb92b81841185e8a670317e714008a6027b030c0106ed821ec2e820d090f244a6062d76097b04538fa062e620b3105a4827741bba0be9053485ca2450316eb0505833aa590308511a40c7f942e5124818b6d82b6a71031e9b0bd14a20618020ddb043d8792412920d091380c23c42e813b01868a85c141bf13301868a8388c2cca0b789680c5ca411a217409280c34542e2a16850bc24c40616920cd304bd87dec3f0e17e7140082754182a0a150b9487ccc10a2177105ce879a250030cd305f987fcc3e65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x223585a185d0c12f92c358509825f2686b0a1d047882522706b0c010bee8334c10b20c590b2c85d143d8a081312bc4af5613da359499eac5b6c16f523d586058eec415012dd58f258352c14160b0b0fe58342c43ab16b91f6ac200417ba0c39141087cf47d620a80996ac2e4c12f922d585ee8310c44092cd586a48346c2e360a0b05858312c1a962f949faac200417ba166105b082a0467a21f0b06218390c11163555844d87cf24aab088b044d4e55615c20b3694aac234c1a36171b050582c2c3d360d5b13208f8c44341325586ac82a0244ab0bdd04698330c3f45345584ea82e1c108e16db0fed8d5c43d76173097cac37247d221ff104244ee56184a0d1495cac5df418c5339585ee8290c10861f3c96cac79441b913595948282534422217dd1912837543cfa175706bb8373c18be08bf0f5f85af4177a37a504c78d5943f5e21e504ea826747c2a1793051f83454184a16cd041f825b415c20d430642833bc5f32092306da8c1644d613e15910a85d4c15ce09db0bbd820c413e21e68910ac334c134616cd0fa185e9c10ce0c670b6d82f6c3fb60de7045387b9c2dba0d53040987ccc12ba09bb0f7d8321c2d120bc5064285ce243cb09a305c387e1c188e16db05ed830ec124e0de7043385b9c154e20e50b6e8f5945d8a17529072c334c173a1f3306398264c2ea60d530fc18238c5a493d6584c98b5962f261f5c9ab2c334c58ca09930bc982a1413aa0b87062385b6c1876092706f382a9c44cb1f3305ce8e11258cb24651a6285b9a48cb175304d182a1413aa1f8705ed8219c5d8937a58bb8825242f761fbb043d829ec2db609db05ed830ec1bce177b0b338305c3f0e09e704ea82a1419a609a30fd78829413261f33040982e7410e61e690bc68228a414b0cd306a985d4c11c608130fc187ccc18e62d250418879a25a4b0d15046985c74124617a30f4d8266c1416090b0f2d87d6c60b229a104194c896508a099d16124f0965fc217529612c30042fba0cd31b628216418b216590bde8ebe413123d0505ed85f9c560a16db0b8385e9c19ce1745040987ccc1326175304d18bb162d9a1f429b62c3004468a0ce7057385b6c13b60adb0bbd8f512698b0bdb0fc382a1413a928c58bee8268c1726294504be8204c2d4e1f5315a2c5b6c2f4e1f4291a2c384c54893d4592a285d025a8b20510fe54d51661a21e4a92a2c5bc4728b17910f344a5162fba0cd304c982e4c5c8b1f3304be85f9c17b609a69522cb9841aa60bdb04c985e4c164e08a71c22c7d742db928458bee822f43d7a0a1315c28354c13262c0518c24ae1618020ce7057385b6c13b60adb0f8385d042de23c0498c2c30042fba0cd30fa98ec842ffa30850ba085bc4118a1707044385b6c17b60de7050b8c0c2610b0cd3056d8376c2db60bdb040b85f9c60612b0586438fee4460b17930f624f416177616870b6287b142f2616889482c3004169217dd1f7c831642cb23db91d7c85cb4131224789102c390c3e793c0586ec82312580b17dd066982e743e660de70bf385b6c17b6170706738269c12fa0a131cbc4cfe617b617e691fcc334c62c20ddd05ed85c9c5cc216db04098379c3e653ef986008f2e4133a24f918b04ebe6161e177104a489ee479f320210fdd4b3e6143a081d06c7493e617b60ddb0ba085bc42f221e6905bd85dec2db609db0b9d859ec1576178707188c1242da1257984c987cca72f30c0105a485f7419a60b9d0434823141bb217fd0ba08254c1bb6099305ed85f9c3e6524799fdc85b6c2e0e17271dc089ee27f7309bb06438dee62d1216c493dcc30042fba08590b2c82d1247730bfd07104f6e618020b490bee8216418b21659041785e4c3d8a0c870b4385b6c17b6170718b0821a416893cb9860082d241a2a17dd0fff83754106a0c35051a879f42eae0d7706e78317c2cbe0b3f045f832fc3d7e09bf06c0821042d7a0bbd1c448263c10162d99058282a14190a1faf06778309445b2083f040e820342e8e1f47046385b6c13b60bdb0b9d859ec1bce0d3b0b5d8229c62c209dd10ec82f2414d2247090ecc2d2419a6172905f482d741c621f3306ce8294245b30b49057a82b841a862f99182c8a56414da096d1704828fc1c2622610bc9826741aa617290673832241aba16db0413831b252b3080105a48384c13da22611704826742e5209690ba68248c4d622cd11a508f2442d422859859a82a0260b30d15046985bcc67812f998f2d8356c14160b0b0fe58ce666a220d590f5c4f666141608da96cccad24107e2111118c834541a860c25174c4fa667a621f32974cc345411a621e90b7987bcc10aa08330f2d8256c1ab6175b05058242c1616088b0625835ac3d361eeb068582d2c75222118918cc29b412da3381051f82f6c1c2617930b738354a42330c490bd8827b467023f8905ed8221c2dce3819052a8384c1aa60cc50fa24e06610020d4904ea82d942eca28e105988594473d225e904b4837243f620b4d191082a024bd32e6905a44e7a615a232e918244c7a63fe20dc890f4cd0a45652165118b485f9465d222491d384cba619a609a30b3d879ec1af616db04ed830ec170e17a70673836ec150e1fe704ea85d943e66099314b485a24138a0e450fa18254a52d316ed1f444c5a616920cef16348b9a62e521e7b04ed87cec2da12a698fd885fd466220c489e34c5c2c2c952c6986a48345411a61f2905b28f2a42e6208510fd78248c2e9a0c6318508d2843d360d9b05cd8fa441b923a91050582c2c2e161ee50f2d830ac2cd60c550b32820cc5fa223909e54c334c19761ebb0b6d87f6c1bce0847065382754102a1f3305ce8eca613da0ddc9594c2d2419a60b31065d87aec2db61fdb0b3d8249c1bce0847065385ca416ca09d5040a87ccc173a0ddd0f6e85bb43eb9342985a48334c134609690ff28892413aa0d650bb28932416620cbb0b6d823ec1bf60c0704b38379c1c2e30f105dc87ccc1bd20993067985a8c169a0a05043187f641b360b0b05708c84249930b4905f487ba466920a6d04b68ce04147e) (ReplayFast.packedGroup 6 0x3fad04ea8d154108e0cd10fed8f27275070d6b1541cb144731932838b938920472b93c83860085f7467023f891f1e82f6c1bb6168705a38239c2dce3c031c3e830042fba0cd30f998285413aa1f65147082cc42e62386d066887de42ef20c590b2c87af42f7a39bd0fe74f00e16920cd31efe8b7f43e660a1504ea8b62416ca17290b3d85b6c2e4e09dd05b988ff61c260d529efeca3f45bfb3e7d1afec30042fba09a30f4e87f8c1bba1f2706538e57413b61fdb04c087af41a761667060b87aec1146285d1a244a3f616920cd30f998285413aa257d0f938329c13b61fdb04c387aec15ca0c690b98495f616920ddd04ee859a416ba2bbc9f3ec2d241b3a0ddd0b938329c2db61fdb0b3d87aec1662173105688ee4270fb33bd042c829646579207d84ed8316414b217bd05038359c78912bbd9c6e85ca2677b395d1c3683774197620411e2e496f6657a273c9cdec334c10163f891f1e8caf43e66273d050a8a0f43d8a223c995ec2d2411ca1e9d1fd6837742e4e1f270b6d8276c2cf61ffb0b948214411f1273d85a48334c3e660a1504ae8275413ba1f650b938a3842db60b310b3d898b27c7b0de70ff385b6c18760cbb0b93835ec7d01223d867a89124116a23dd06a98214c507b0cd3050a835cc16e60e0504ee89f7679420c069deec334c2fca0993167648f76169209a30ff1820b41bba17270f938329c2db609db0fed859ec3ff616670f5d87c8c16621731067c82b4418d217289c6ec59ec15ca16db0f43483763dda1fde9faecf074166d2f5d86f385f9c3fce16db05ed830ec19760ddb06bd8d0b26abb0b0b06a58fa4272bb1727065385b6c3fb6167b0f5d8d0b26cbb08b50b4e8213274bb0d49068a82c541bca219c9e2ec2d2419a60b9d0fd98feb42e51285d86728ebb260bb398d0fac87ae27f3b175905404be7614161e9b1ff649e763e3a16b29dcec345411a608ab0f2d820cc13ca1ff89acec35241a2a3e91062a87b94433b168506e4821c41089369d85858366c7fd93a9d84008352411620ab104224f2763d760b30964ec2d241bda3d7119c087dc417b6087b0f2483824463a172919988a002563b08691ae685cc2463b1f711f76897a41661351d8b5385b6c2f4d391d85ee8234c100a0cab048582c6c12b61f3d0f89820ca543b0d49046985a942d093c1d84008352411620cb10bc44e076741a0938940ec27741bba201d86ae8cdd27fdb0d4d04314bfb62e5209dd1e50859ea77db0d150f82832e267db0cd306f38385c77592ded9c3687aec7dda1fdb04ce8884263db378d06ae897427ddb1ebb147087f6c3d3a22109d76c2e7410e52aed85ed8d3b265db0cd30fc385f9c59db30ad04ea4d3b61a0e16870f4287b1251db1f33070a8275241db29e105c34fdb64cda1e4a97b6c7a6c10c5376d8482828141b060aa295b6c334c170e0c470b6d830ec1bce0aa70f9987a741bb9316d8469822ac3cb63dcc9736c248c54d9366d8f2d899b661a208629d36c8f343cb52a6d8631898c43cf1226d85058242c18d6086b1236c2f9418a9386d860082cc4649a0cd10ba04feb6182a0ad104ea8853416613bad867987cca575b0d1504698c63419721fcb04158282c121608ab0f2d87cac5b9a08330b328f8324d5b0cd30bdd821ec2db60bdb047d8379c3f0e1fe904ea82d74615b08e50f99482b62fce3f2d9b388c5825e5b0b49056d8376c2db60bdb05c38c5847a5b166904ea4b4b61972352d9de8830aa4a5b1f2b1c208318a525b0b490669859a419ca2e2d924485b726c5b2c4104a4498b615a217289d16c359413a92a2d8485836aa645b0c010bd0836841a092c2d85118318a685b0c0105a482cc42e620cd105688c5c27f9b1e4904a48df3618020b310b98836841042174091e6c282c13553dcd84198b73646420d149ae6c7aec45620ddc9ce6c30043c920949050489c027d9b17e905a48334c13d20e150f2485eec10f616db05ed8379c114e38cd8f9987a742db930cd845082742419b086f1fa6c3594143d2f4d8f4d8e6442ff1274d849085d02769b0b4918f082f6c10f61e4906f4827a413ba09d514a6c2a9c18760c4690a6c211c3fb61eba9726c37a413b9364d8bee820342d060e0c9526c300c3e45324d8fc885cc2449b09491ff08c582589b0b49056d8376c2db60bdb065d825ec2e6208510b944de3616920cd306ed8974417b6095d04bd85f9c62c236710b944e63610021f6110fa4c636150a1e4e90c6c2a14132d3e8d854285ada5d1b0a8506d74da3610020a6106b082a02551b2555116a4ca365c2222d49146c5eec10f60a7b0b6d82f6c187616a706f38229c13ce36349786cb6541501370d8b8e82e324e1b092306bc4ec3645aa08629586c5d1c118e0cc70b6d82f6c3fb616a706f38229c3dce36349086c350c1be93e0d8711879e25c1b34b106054d8361616260d86ad8c162741b0e0b048585f2a641b088519188384c2e892c0d8f9e823f418c5240d85c387e1c188e16db05ed830ec2d4e0de70b7382a9c6c692bf586b88362267eb17dd041d8dbd41876174305a18e7d61b4e097c94fac20cc1c460ba290fac258415013ef5843485ca25deb32f104ee4dbd615b60ddb12e885b6c17b60ce70bf38cbc462c134f5864282a143d5d38f5864287c3a51eb0801054089a841c153f7586058342c14160b0b06258352c68a133758b94825746ce13d75850587faa5aeb1f0b05404d5d6190a0dee92bac32143ddd39758642823ba52eb23d504004c5d673221fca90bac2a142e1d3e75860082d2457aa17290b3d879ec12f60d7b0b6d8276c17b60c3b0bdd85c1c170e172705d38339c1b7609fb05438349c1bb609a70ff382754706a17411a1a89ad4765131b59e3483122436b0d1b166a8282c18e23ab0935ac334c4a6a0c33040982ecc190a24b5171a82772496b17dd0b7685a246e6a095305e287a0c2e713735860085f741726165304be83764118a0a2104814d4d63d420a80929ac334c3e6609930709827b41aa53e3585c98c4425c6b2d6506a94d8d62fba081d06ee8277465e2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa715e14b86e55d631e1109182f6c10f62f2304a44886e18020b490bee8334c18b216590fc08f3ac14aa2aeb0b948c7844246167b06bd82f6c1aa616db061d82eec10f6168706d985c9c3fce1e490f6287ccc13ba095d0f444abae16921fa90b348893279d72b6b1675c2d242e5231e11091859ec17b60d530b6d821ec2e4e094906168377256d73d6b05ce8890c44993d6b92b582f6c133a263292b5c21ec72d71f7104a44a5ae16920cd30f74837a454d60db30fd988f8c1aa52a6b84d18eeac17b6087b0b73825241aa60c2d0b6e85c9c2db60c0704b38cfb4140a16a29dd5c334c13460e0705b385f9c1a2e0a050f998e6ae2d460cf294d5c30041bb6087b1b164faae16922cab05ed821ec3c9209e906f482754529a16dc9655c2d243f0e08a704ea85fa42db930ab9f9582f6c6c453f2b866987e1c2fce28ec9395c2d2454262ed305ed8252410d226329695c34541bca282a9295c379c5d960be69495c2d2419ce16e704f385b6c17b60c3b056d859ec124e08a7053d825243c9208691c15cfd4c7089282b8b2e825ca605716e313ce480ae10c609731ecc87a6a6f9717dd066987ffc16261f251b368822c3f7a0c7d059987f5c1c661eff1da582e7a7d9734350ba04bb2e2db609db0b938349c70892acb860082d24170e1f870b6d82f6c15b6167b043d8c32e12921e491fa5c33c42e820a0913a5c7dc42e513b4b85a482f74143a080b14f185c0c10c61e9b05058792c1156378b05ed825ec3f0e284b04ea85b943fca17e50b94827bc3e5208050ba88d30250970a5510c58d62c2e120e091dc54de2e10f635531ec04ee2e1692097b05938229c2e5216691c224d62e3c9217bb0b6d8241c190e35d090c5c2d2451020b6505ed825ec2e520e090f2485eec14f616db061d8321c13ce09c507228354a411739f304aa8d7cc7615370b84a48882c3c913b0b8fff88c2c1016177e9185c30042fba1fff1305831642cb2092f140082f9c13b60ccf054387b124c171fed04058f02a541739cd0bb885ca244172df305a44f02e16920cd30fff85fcc1be61f3306f385f9c3fce16db05ed830ec2f760d7b04a487924133e2df390698f6026be71fff0405837fa73e717dd066987ffc5ee6167d0499837fc143a2923060082d2419ce09e70b6d830ec15b6167b053d825243c9237330fcf4bdce3fda0b49066987ffc42e6091d068e828bc2efe16dd045382f6c53c60d031509485ce180217dd1019831642cb20a970667835241a2a0bdd04698fccc2e12082f14f185c0c3e260863041987a6c173608b3050585c2c3c9608ab0b358b2cc3d8a16e5052a85f947e623af905a787ca43e9e080506e4831941ad21fc5062a4b2ce190e16870b6d82f6c2f762b3304a4482ce16ca3af89f99c79247f620dc49b99c38241a1227529d99c59d415012b338669825ec3f0e17e7129987cca6a673ef50b6e494ce16920e09040a85ca43f5209d49f19c271413aa0a450f42498ce19a61f87045385f9c13aa35610b6e4b0ce10021f610bfa82f043d71283384a48fd4c3c91203394f18340c54260bdb0b5d825ec79a62ed311e9c25243c920c011b168300416920da1050485ca42f520a309769c5f742f760a7b0b6d830ec2d4e09e71e094f34e2fba0adb041d85b6c18760ce706d38f04a41a70e0910c94fd4e18020b4905848a64a4ea721930ba04ed4e11e61f5c95a9c29ec4aa60c3b05a18279c2ea535538678825224aa717dd0bdd829ec2db60c3b0b538279c12fa17430ba94e94e2fba0adb041d85b6c18760ce706d3888d42ea538538b668ce0250a716e7150982d0c2ea53f93860082d241bce17e70ff385b6c17b60c3b0bdd8376c1af609490f248a64e2e82090910c9c2dc42e513e939b4685ae25d270b49066985b347ae23e3d17d18890c3e66090904ae8bfb2492708630f4d8282c2dd60c4c9049c5ed417e93f1385a482b6c1bb616db05ed85eec12f6231384a4879243ee209090b944944e124a1fb69c89c844c19ed29138b6682f6c53012113853a85ab27c270b090ba04b84e195a085d15098e58413b92a138bee8269c2dce3c1384be85d4c1bfa0d529209c25f4702716db0b534a04e1a4a1fb69809c384c15e20d5304a48279c18760a7a9df1c7924104e33e38b6d85eea47c716e71ef1ce5842db92de3868a85c54112a3f5c9cf1c2244146129e39c3182f7263c7080105ee8d58c478208630bfa82fd43d3617b5050582a041a3617350f9e4938e2fea0bf50bda8a16261c70c0b06858fd8e14160b0b0f4d8983418c53b638472821ca56c7398d05fa4cd8e176a1f3c91b1c5cd464913d6386ad8f98a5ac70bb505fa4d58e1ad6176b1cb1c282c16161e5b06cd8f98e60b208629731c348415013663954187a6a4cc729811eb882f6c3ee20ddb043d8fbb44e85346386a4832a4172138638f9e8a18e4cda0d1a9831c35243ffe0da9054e4be8e53023fe10f2449e8e77a2176a9dd1c99b418152ba386a48234c149a1e4d0b868343414e608330b598378c170a0c9305d4829741b9126a385ee8796c1ab60a0b058587a6c2e3623e09a51c2d242fba09a305ae82fa465da0bb91bb64bc8e169236230b94859ec1af616db061d85c9c3fce0ddd04ee8830c19a529238bee8f08c19a5212385a48339c684629e09b11c30041bb6087b0f248252414122c409e11c2d8c2ec60d529a11c2d242dce09e705ed830ec114e0a7b04ee837a43c9127c39616820ca7787085306a94af0e7702094899e1c34943e4a0c8e9ee1c2f6c2dcd2dc385a485f7410fa0c7d06278202c143a298105ed8376c10f61e4904a48df3444860cbb0f5d85b6c3fb6167b06538b9342e5120c38f4e830b43e660b7306a949d0e6f9a1e489da1c2d242fba1ebd0bde82c3c10160ded19c08f5c417b61f71043d8fbb45c121e49059887ba42e512a438b7685e4c10d9224385a485ea456392c438b6d832ec6f99244385a48f5c43c921fa91be68334c3d7628e10fed87ecc44212b83856d859ec5a01238385ea85f5413e92d8384008352416f21e790708836e26307) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd0434837a42e513f7786a68a78a5eef0d15042a8addc60b13b7791a88796a56ef1e5b11a88fd7246ef0c0106f087f842e81357785ed895de134e16e7123b4a5de52c2172898bbc29d442263e7785898b84a5cef27b705064d9de1c460d78933bc300467ea2a7784f085f842e8122778bac87d6458ef0a811a3bc28e43e7924778bee89edc50a630778fa9828341c1a0b830501825f24f6f22350bee4eede1002166105b082a02476f0801044d886d41116166105b08b5d2536f17dd066982e4c13262eb784be85f8c3e6526b786a48797c3eee0cd706e448ade2d9a3f889e5bc350c2d3d2cb79ab182fd2696f0b49170d82754769a20ec985bc2d2413d23f378b948b10c2cf537379f6682d224e6f0bdd0bd18208c12461f3d061c8f4825a6f398d06fa4d4de17360862929bca8441b3539378bee87e4c19e6098306364f8de176a1e4c971bc59ec12f616db05ed85eec12920af106788f6042fdd3437992083002486f32d704ea4e0de2ef209d4941bc33041501303785a485b3470a63d7117d182f6c1bb6087b1be68910c19762dd79da68a7826baf1ec105404975e10c630d1186d4a75e16920e090bf28d5427daf1785176bca8b4105536d7854d8220a4daf0b4906f48f78c6c4532d79da98334a45af30ab0f4e8faaa59af0cd306d987ecc125938d78b4888f6a51af0b4905e48b65a41af0b490fd4859a418d2255693abc211413560dab05058242c18160d1b04158b15a4aaf09490fdd821ec13b60bdb0bbd8229c525a1e68932bc29741b6a0c4c952bc2fdc176e3a9d1d368a50258af080105ee8c174731a1f3d0b5c87ae414723f9c97cbc204c3e65379785ee8c31c7d26368d051c87ae43eb21f3c96cbc2d2419a63fa7052a87ea42cd20ce506348b96c129217bb0fdd821ec18f60a7b0b6d8276c17b61fdb061d82b6c2e760c070f638249c2d4e0de7070b828ec1c8e17c70b5d85b1c114e0cc704f387ccc7c2e3816908bcef4410353e17860085f7456a6169304be85d0c3ea60a03070183884181a26670ba04e05e5fce292d04d185cc4121a1ecc97f3c37344bce17dd0bae824b41826097d17f085a4c2ea535e785fe87d4a4bcf0cd3157585b7416e61f730bee838b4125a0a030ba98bb4c3d060e05060082b3414621eb50b4085b4251cf0d4919e8825441b913f6784698d9b410653767868a8318c3d36099b05058242c125628d10fad8a6841371396798ad8234a52cf0de71fc985b6c16122e678bdd879226ccf1f710f344999e17420a309d33cec4412260b2c9933c2ed418992267865a825f278cf0bdd04698598c3cc60a529c33c200417ba17d50fea831327f4f374716938c29c734d27a78b538269c1b4e16db05ed830ec2f76097b041d8a0ca734f0c010fff8e29c6e0e36a71a5d8a71a6d4f0c010bee87ffc694e3ca71d5d825f2794f17e3193d8354a694f2b3b17698e5aa714f2acb12ed82752614f0b490434825242f76087b0b6d82f6c1bce1f8704ea8976c484d2d2785b8825242f761fbb043d829ec2db609db05ed830ec2d4e0de7051d85dec182e1f8704f38a09c13a92427866985e743e65282785a485f7419a625db0f998b71c12fa17e3102387d4c14d217fd11dc4b71e19a62f0704d98e512738f24130bdd4a71e730e2f0698e3c35243c960beb06e4829743d5926c785c987eda758f0adb176587b6a658f080106318c38c1b36398d054082c2c1ab226d09863c20046d1a0a810bac87ae26e8f0c0119c385a0416e209490bdd87eec10f616db04ed82f6c2e760de70bbd85aec3f0e09d5122382d2419a60c33050a898cc14d216d105184911e19a61f3305ce8d5c43cd120478bf18ec8410e52f878bee82e4c2ea61e8306e24ae1e102608c499c3c334c62f6358706198f5aa6b0f24fb1e438b7ea730f1fe31b834a61e7d0e0b7f0b8485e7a7d0f0db50b5682fac2fd60a0b0485835ac1c162b629e43c334c460e3d810b8482f6c164e08a70bf3889927e0f0c5d10154bc1e54c217dc9b83c334c3e661f7106f38cf8c1291230786008941c16123f130ba04941e1802340706d082d24500e0949043485ea414620cbb0f5d85b6c3fb6092706538e112680f0c010ba08ed443d112807866985eec10f616db05ed8249c1bce08a711324afee10020bdd0fac85d647f012dfb8669879242f76087b053d85b6c17b60c3b04938379c114e09e70f9982e742dba1f5d06c98d3ee3fc60d52927dc5f7412fa2e3b0b5387a9c134e0da705ce85b6c13b60bdb061d85eec2e4e0d2704bd820ec1292382b0f244c5ee2fba08bd15dd8b8ec2fc60b9d193d8a4ac1aa5327b959d8ec8410e63085040b8305c142e16db04ed82f6c2cf617670fdd8dc2c4e76094895ddc2d2419a60c33139585dcc16e609d50fc38311c17b60c3b043d82a9c129208690b6e4eaee2d4e0da70b6d830ec2f76083b1f9d4d2ee19ce09e70b6d830ec15b60a7b1f9dc5d043c920d0904cf49cee3c923f5304294acee18020ce704f385b6c18760adb0bb3829ec2e821e4905848342410a52e3b86008334c3e660de705f385f9c2db609db05ed85eec3ece0ddb1ec08a84c3c923e1304294bf6e2fba2b53196a8ef6e2fc617430fa94cf6e6f963b5a91edc248c18c6263106bc4d76e65b60d8c92edc7ffc102a099e94edc2d242fba09a305ce829a445b62a4d047c4eb6e18c6098d196dc9344133522db85a48334c173a0a690f9982be4142a17b8986dc2f7411a60d1b0f2d8236c48a21f3c9dadc352411a608630f4d8282c3c961e5b046d837245a56083298adc218c40562ed10f4d4b96e16921fa90fb282524177217bb0b6d837ea78b70cd3045385f9c52c216dc9c2dc26cc1aa5285b8bdd85c9c19ce09490b6e830b41aa5279b8fa185d4a773709491e7c87d12673717dd06698c66c2cfa0a3314918848c6846292a98cdc3004169217dd1c4d82f2463c23b4d05ed829545c36087b062c85ef452d61e489c4dc334c44362e1b16758d46c13aa396b0bdd821ec768216db05ed823cc1bce3f2c9a8dc2d243f0e0c4705ed830ec10f6) (ReplayFast.packedGroup 6 0x512184008352417ba08d3066987c04110208b1065882ac42d6216c9045b835dc1c0209010fa483324d1820b130b39829cc10c625d70f4d8266c1b360a0b048582c2c3f6e29e30f45824ac2dd60dab042d830ac1a0617030f8982c0c5da62a13067b82f6c12f60afb04538799c2fce0a170f9996304437e45c1059b85c243c9145c185a48345413461e4d0b2882434f1820d5d0b948a4b4173a31610f6885b343ea21f7718b6835b4137209e30fdc87f8c1aa6087305738228c13b63b110be382cb413e20bb70fd282112f1833cb121005630618c216b8b460dbd0410c548c186698a59c7e2634370f99821ec3d3a3de2b7a0c2f743d36099b06cd8282c12160b0b0f4585bac17d60d1b054d8236c10b60a4b061585dac1036165b0f9e8340c3f6e6181059b94e04437e5b01066985cb498821793150982f6c114e17e70f99834543ffe0bcd0f4e87db42dba085d04b98225413ca3e3706c4823843ea14c4185b68294c2eda0be30fbb836142d9a17dd188782f6c1a0e168704638269c3d0a097d065a82034136a0883061c87f64136e17e51a76836b42d895381868a831841b1208951cb382174d6020cf70bc98a84c17b60afb21008bfdc3fca0c8905e887fa2c3031fb7398082edc85020c612d8085e4c54260bdb0f5c85ae41872095904db85adc2fca0885197650a062fba0cd32d8085c2452ce27a70f2487ccc12fa17bb0fdd821ec2db609db05ed859ec2f8e0c17045382d243d3a16dd06ae85ca43ee220d71d3356c0619ee6b01862e829d43d59730186699c4045102315f05ed825ec2fce0a17143f87ccc3c921765053d830ec13ce1e9d10235c40618c23bff067b940043eee1fb505788384c3d5a0df5042e838d4c802164907049080417b609c70fe39c00284030b490669825ec114e17e70b948d9c42db964018bdd87eec2db609db0f6385f1ce0030dcd06965400668be2377050985d0c15b61f5313ffc5b6c19cd3bff860082d242e12179317698f34c5426164905ed85dc411e2097b057d85ca42e821fe506ae826843fd132ff868a835f43e0a0c53193f8a57c176e1f5917f78282c3cb62e7f14a088dfc188a0dab04858f9fa46ff0bdd0fff85df43dc60c6306cd82c2c723e081b05764f9fe13362640973fc34547c820c6504cd8a8b4677d327f868a87a5460b21e5b0505826ac677e395e943fc2d241c120d090b948a35c16ca16551aca4eefe1a2a1fa519dfc2f74637e17849edfc345418460ad90fd28a9b2737f0d150f82886fa637f0afd0422486fe797e0b37040589afa6d7f3bdf068a49afe772a21cf0b6687ddc457f39551fef4f2fe767e313f1d2f87edc53c60d0317b68282c17d62f6f058985e4c72253b3f94008379c2fce1fe70b6d82f6c187617bb06bd8dc2c3f6d313f86be8b77a427f0b49066987ffc134616dd06ae825742e521f330672822cc3fc60a9d043982e3411461fb91a314ff7e1a2a0b3715ef8f77c77bf0b9517bb4af7e1a2a0b8906ca87e227bbf3bd105254b77e1a2a26df04a68873c184a0b370fdb82d343eee345f137b49b7e1a2a3a5f146f8873c184a1fc5059b82edc3f6e265f18af4a37e7abe3f5e986fc5b6c190e0bc49fafc3454166e0c2519af8e5542d9a1f7699afc7e247a222a409eafc34544cbe3f9f0fe28e57e176e295f8fdb8c57e2fba0af1180982524172639c6932fc318464bd3a5f868a82e5470dd325f8fdb8d17c3eee2c5f869a88b4268bf17dd11bb820ec74a60c3b05c98e7d27f3f38ef14f1835f4179a2a2f068a85f7411a6331f13518208c18c61e9b04cd8282c12160beb06d58bc7c162626c704be85a9c4f4e16db067b85eec155a0949062e82bc410662aa105db4bc7e18020b4915a98a14c74a6326e998fc7ddc67de2bef180982edc10c6391f868a82f7413360d9b048582c2c2d160dab05758286c18560c450bc287ae42efa0cfd057187e9460c60ce105c882e325fdf0bdd04d587a6c572a0c4495f7c2c4c47dd33ef933682faa47df25ef06c9833dc1b6a16ac92f7c5f741346097d0b5389e9c2db60cf70bdd85c9c2f4e0ce70556825243e86085d0fa9893be185a16dc9c77c340c5eda0a0b05f588abc5edf0b4915098f34c5da60bdb0f248252412f608a71fa9833dc14ea0cad0fdb821741c1235329737cf34c18020b4915098bb4c64df0bdb0f248252412f63f4a9a37c5ca4141217409c37c345417ba16f30f79827cc3d2a305917bb8796c12b60d5b05058242c16161fcb04d5835ac3f3617eb0b8d8ecbc3e7a2caf05e68278c54ae30131157c2c4c7dee39129657c2f7418c216b90f8185c0c17ea16ad0fbb833dc46ee3ef71d294ecbe1afa202f151785e14176e0af11809825242f760a7b0b6d830ec3f6e16a704f38a5145fb628c49517c79643eb20b5905db85adc15e20e1306b28252479f208c49017c2f7418c21eb90f2c85bf43eb20b590bfa82edc2d6e1f7705788384c1aca23771f3882312439f0bdd10c782664621e0bdb06ed821ec118e16e71ba78c1645eee0d5b0f9282c2c4e1e171b06308a93c3e79374f94098a53a4e9f17dd13db88d3c44ce0e0c91a7c30046c9a27b7055a828342eea174094a7c2f74509e3c0f0fbb89c3c18c20b4d1c318a93e1afa2e6104718384c176e1f5906228bb5c3d71284f85ee82cdc731e1f8906258592c1416170b068d828ac3e7a1eb906be87d6459422e609cc7c318472aa25770fbb4863e1a0609990bee8b03c621e0bdb06ed8269c2dce097d14098c23c561d248f9a9685ae43e062cb69847cf03c3eee27f71787c282c3d3629909387c25243ee22f229587c2cdc4a1e39550fc48312c141627f69287c7ddc1826290f93db87d4a621f0b490669825ec114e17e718b0827743d3a099d14bb4883e16ba17289e07c8ddc4ded2c0f982c8bddc12b61f25048585fac5fee3177067b4bfde16923df7066949fde16920cd305f58bbdc19ee3df79f7b8a84c17b6097b045385f9c62c2201d04ee4fbde2f261fb6977bc7ed47cee16ac937bc2d24451a2b0d12bb825243c920bdb04bd8229c62c2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9b050582c2c18160c2b0b5c87ae414723254a744c308c16b22de0ab44c20041a36089b05058222c3f960d6b0f8594a262d720bf516198d4d2f9130bdd0f9e9b22610c60c39129b5d2262ea65489ac4487d4ac91317532244d42243ea57889849185a32b11317dd066987a4c1b262eb6a844c5f7419a60c130ff197c2612fa16930f9953c262dba0d5d04ae85ca43e66292d0ff18e842d61317dd04d385b9c2ea61f5306c989502fa131e932e84c7f8c3e656d098f4d8366c14160b0b068d830ac58ad790986a4834541a36171b050582c2c18d60d4b1f48880c2bc130d15066993ec418664c710f2f87efc2f9e1f77066b87f7c18fe1f052d3882534159a40f1327888f04dbe209d505c387e1c2db60bdb06038321c776e266d04698346c3cb6083305118318c1b360b0b061585ae43fb23ed50b4f82bbc13262a1305e28d3b41946322d19125b7c610020d49068a82f742f4a1f6505b2821bc143e0923063187a6c13360b9b05058242c2e161e4b049585bac1a361f2b0b358fa441b920c550f7282ba419d20db916c18f6fc19b21f3d0540879d43c9964f18fc19a3c413aa1f652ab85a3c63f0e0bdb0b7385d4c1326169ea078c334c2dca0a55050a85dcc15de45710fc185d4c19ce0ae70b7385b6c13b60bdb06fd8379c3ff61667131985ee453b6557184378248ce8e1457186a4834547ece30a124708218c1b921e9b05cd85d441416170b0495822ac2cd61ff9062a8599413715a719fc4949c413aa08150b4f549c616921f6505b2831a44afa2c490b98531c62d9a7870ba38c8b54a8e30d1b050587a6c3f45787185a48ac344aee0bdb0fc382c9c114e316104ee859a412ba2436a7d8d4744129a3ad10b668797c3f7e17cf0fbb87f7c18fe59b1068a8234c3e0a22d5068d85c6c14160b0b0f4d8356cf3633a310fd1566c61a2a1f0511e08eedc10c608d3066987a6c1b360a0b05858346c3cb60c2b041985ae43d7208b30b4f8fb543e660aef06f385f942db60b8704ea87d9416ca086f04ac8287af16308d30f698274c1ba60c7305699ab44a3a2094d1d6893cc2de6316cd041f53cc610020d1505ee8234c2d9a17cf0fbb87f7ccfa27631247087c1410c623c11fb68ed6c3d360d9b1ddb89adc14e60a0b05858332c17960d1b061585ae47daa1703049c85fc4114216e8bb18c7e0c1a2a1f05116a8346c1636171b05058242c16160c6b0f4d8336c1a961fa3135b8fa442f860923169583154a7a2086f058985e9415de1753057385b9c13b60bdb0ffd85aece6c232ecb3e8c35241a2a0de52a288372497a30d4b114888b52a7a30d49068a8346c1636171b05058242c16160c6b0f4d832ac1a960d2b062a87e8c6fa20dc8a8e8d698417b60ddb068385a1c134e16e73a4895b46180217dd041a830d45692083eb568d61441baa175706bb8373c2e9a0d49068a95d84d6a2084319ca82c6c2e36090b05858296c19b60d4b06e4837942cba2d2b30708339c2dce16db05ed8249c84021f5d0b9682a4ad6a354511088835241a2a08d3043188f0476b63f6d0f4d82e6c75220b130539837241416170b066585bac18b608db0b35831542f4a525104ea929442ea242a10b7487934152608ad18f15294619de17e5054f5494619a60b870fc385b6c17b60de70b738d3ec3e655451868a8234c3e2a16731dad561461a2a08d320c885b943e2a089504f2879cc1bca519104a699e441a860862b3c8c20041a921e9b06cd8282c16161e8b0f2585bac1496599106e4822c41962090116f1836243ea21ef50f265664610020d49048882c442c995191a54891a4413a94191ae889698417b60ddb068385a1c134e16e73a4851a4616920cd30672859a471614a91866982e1c188e16db061d8379c154e1f3305ce83772e9230c010bee8334c44863e3d28b087ccc173a0ce506ee85c9c3e4e0ca70b6d8276c3fb6177b060b87aec3cd2204705988d5c447f2097d06d082ce43d0a0b9306e257446129a080106a49a844160217010708824441622611106a1834543e0a0862b088c2f743d36099b05058242c2dd60d1b057582934176a1f3d04118c682d4230d1531088350c3e0a73a0b108c350c10020d1505ee9d784b0220b990bcc87c1415c278119a9682ae2b02348e1068a82f743e0a0ae1043188f043d36099b06cd82e6c1416090b058585c2c1a3617ab0615859ac3d7216b9162b8315412ca0a7905ac8d1dc658d75e18400835241a2a1f010458832c4156216b107008e554737e1f050566835b412da51210431833dc1afa0d3504118a93c13360d9b04ce82f6c12160b0b04bd8229c3cce17e7050b85a2c15d60a1b0525884fc1b1168e1842882be291c30d150bca8fdb47d2160e18fc18ce542ea60b1b05898242c19b60972abb0c34542f2a3e9106a58fdb41616171b19ca5cd862d9a086f042893e8415f17d618669826741bba17270f9385b6c13b60de7060b87ccc19ca1fe310238b982a2c30cd31fc48f8f43e660b9d06728377413aa17271cae85b6c1b0e0914ad30c82b419a56a6191218f5c294c31f333930c7f8c3d3a0a2cb130c2d2412f60e070b948305415a20904ba30c339c13ce16db061d82b6c2cf60a7b14195218684020c151976541861a0e088704c285d12ff4317410bda87d0415014fa18602828c2ef430cfd05c655e8619a6097b06bd82f6c18762e610ff38be5ae743080106a482f742faa1fd504bb8218c3d360a0b0f2585bac1b92165d06265668612922a0b05a4526861692362313a5546861b16088b0bcd8218afd43264118688ee72dd4308011f498da34619a0938b350c5f9453ae09d50f248ff843f0d4aa1988782f6c10f616e7138750a8617ba165d141585d4416061e4cba50c2e642f320cb8b250c200417ba17d50fea830fc18ba2492b850c7ffc1bea0bf5049a823b2fe430c5d2f90c200414ea08830f2695c8611421f50b390c31743e26202abd90c334c2e1229671bd8879243e6617bb043d85b6c17b608fb0fc38229c840278c10b6e87f943f6617d104ea52486690209d4b890c5e4c5425) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ab90f98822c419620ab10b5887b242e2e08b7053b835dc2dee17f70507838043e9222bf04c487a648d720c61375c82bcc172a1f2523cc5bae658be356305fa95ae617ba0bb51c3151ae63e4a5558bd5cd70e418c23a833e5c8208c731a0c0b05058e202f9730d4905ee8234ca93208a5065282a942d4a1ea504ab859dc3d9e0c5f0baf82b7c1bbe08c90b698e63415c21f6106058382c3e160a8f05058242c1116099905c587a6c3f360cab044d87cf41a067939064285dbc18720bf8bc9cc345410c60af304f982e54143a1f2505da827d41c6a093504f1825c44eae26631737945643fde0af1070982524165a6401046e87a4c91815c39a6ac820041a2a0bdd0b7987bcc172a085529ac95764ad121f3d29ec835ac3ed608eb050585c2c11160c0b0b25838ac2d721eb9051c82a0413820c49376c54f6610020bdd0bfa82fd4166a0c750f818b834150155d9840082f7411a6083311e08796c1ab60a0b0585835ac2e3617f53bcc82fd2ddb30bdd04528255c2cee1ecf062f85d7c15be0ddf054795a2413320a1d0f9287cf4a9b22e8d0491966242f4554d996b1835ac2ed608eb050582c2c11160c0b06cd838ac58ae16b90ff78fb542ede17a30f8f8248c1b5e0d65188082f6c1bb67ec9144054d6610460d350bfa85dac16160d9b0bd1535664f467298baacc2c342f45555986f68e6facab3099d1f7651566197616bb0b6d82f6c2cf67159843d97da2a2b30bc70be385b6c13b60adb0b3d87eecc8b176598b6d82f6c3fb60adb043d87aec7f996a5985898354a94b30ded2fb45c966b8b21e6ea92cc2d2419a609a506d282752b8b30807313087d94d1c1745984249e1641891645986008c32c1691785984008352410e20a7114285c1663d3a1fe3059658166182a34a2a02cc7a4c12ba0bacafccc20041a9208091fc85de66166a1f3d063a82a028f33080106a4822c419620ab10b5887d2493320b36a1ccc234c19a617c30511820cc18e632ed243087ccc14aa08dd0ff1821ca93330a1d189f8e97cf452366d051198e22bd3327ff06435ba6616920cd30b4e93c22ad330a81049c82f0415717a99840085fd446c60bf4a54cd44a4d9317299840082f742fea0bf5069a82cd4c9316c9985ee918a4ad121f3caa4cc8f04731964998bda82ed47f0178999e2d85ca2b133080106a4834543ffe0b010b80828441c220911068882c4413920b17054b8795c2eae1ed706eb87f5c1c6e1f052a8c58c6670da0b3105688b132ba33095d050a87a4c19e575198f4e8ed8aaa33686906309fda413325769068a82f749fd20af3064a87a5460b21e5b04ad8356c1416090b058585cac19561eeb0b8d87cf4bfd24c1910c6832142cf20b97045c837e29833338105ed8376c10f650a905a49f2a419ae0ae12df487c5c19762443146b8b75abfd33ad105da829329fd373e90b6a8a004a7520bdd17ae9d7a2b7d30ae10f8b89d0c7ae173e9a9d492ba4dbd20ae10f8b9e7a44cc56de9866b9e7a4a3d175e985cb8e18c18722f4d04315e7a6190a218d05cb923a4fd423f66a8f4cce0417b609a70bee8218c53c61e9b06818282c12fa16eb065a82934136a2448a574c2f743eaa38630bee8340c81d21f1705708335c67020bdb04d3825f4196a244904da8f74291d30d150b328d9dc1c46252ca074c249418ad7f6986be93da2bed349a104a45bda63e4a26f6a7b4c2664b6d25769840e8287419ae0ae10f8b56da6104651693ab48318c1336090b0f95935a4431a080b3b34535a616b20978bab4c345415e61e95182c9d9a43cb6218d050585cac1af151699d688c6841a6a0ceb1d6d9b9a614161e5b182c5d9a62fba338105ed8231c134e097d36348c1643cb60a0b0675942a463427ca9066b5b1a618c6099b048582bac63420cd71b26838d413196869868a936a42f8a0b950b8a87f14184a1f970f8b8202c3d320a1d3dd459ea618460b5915365eea6a75243a9064282e5c4cda28d0a9d4ceb44c2220862a1d4cc43c49e25da985ed8376cfd914da985ee91aa460b21e5b04ad8356c1416090b058587f2c19d61eeb0b8d85ae43d7256a9281487cf2ed53081d3e5455aa617ba08fd369451aa6ea520cd704cc8eb44f65260a9265482074a1527ca9933b8ac346aee2980a654ca004de520b9736448a78a8953098b06c58282c11160d1b0bcd8ec32a1530d25062b582a6431a0c8505cb8a554f9116f29860085f9c5eba0bdb0bf08278466a17b2985ee934a418c6099b06cd8242c16160aeb061587ae4da5316fd04c6534a68a520bdcba94c2f74985259292294c23f46a5a1eb8ac94c318c1336090b05758c682a2530bdd27148318c59a20d9b0b7e8db429c530bdd0fbe823f464a217f4a314c923c17b97a2985ee8318c4d621e9b06cd8282c16160d1b061587cf43e0616b8a614c2f7453c608630f4d8366c14160b0b0b75830ac2d7250298f8182932c0534fc9043187a6c141616eb2cc853f263ffe63c935e49ef2413fe7dc8bde4df724126e5dc8b5e4c7ffc2e2e09f704cc9e522c7931f3107079f72686920862aee4c2f7411a609993ca498d242cc61e6304b18358c2fa65b4933a485ae43d720d5937645fb2618021ee13da45bb2610020d49068a8248c18c61e9b04cd8366c1416090b05858302c3c96092b05f585e2c3e560a4b0bb58206c2cb6351105408f19c1b720aa10f5087ab417ea70a11f48836241ada0d710b54829941af16749861582c2c6be17b4985f085d02b6930d1504ac87e943d722ed70fc258d265be2434985ee87a6cb3123e10b6a4c25b41abe71212aa4c2f6c621d6549869285c942fdd794986a487b24181e1f4906648a18c1a2a0bdd04699f2243e7a08630f4d8266c1b360b9b05058242c1616170b049587eac3cb61f2b042d87d6c1856176b0b65859ac1b7216b90f5c87c0c12b21fb705fa837d4176e0e2531c482b4c1c4616651b3b82f9418aa1fff1c6b824d4191a0d190b5985db41bc5638994a0831cca2417d898bee825b416fe7121358485e4ccb132f070f419e6261c2634ecacc4c20043d36) (ReplayFast.packedGroup 6 0xa80bbcac330c2f4557958f858aa34694147958bee8269c2dce285313db82e4c586a1f52b1cac262cdcd244a8becac27744fba0a04b6cac27e418a94d95868d85c6c11360a0b05858222c18960d4b0f859d162e32b17dd06698304c3fc62e44bf4ac231c4aed5e95866987d4c2ea61fe31a7855a5616920cd304ae835743e6617290ff18a172e52b0adb06ed820ec79a616db05ed830ec19ce17e706d395222c92b1f332c4a8ef6c12f95895866985fcc1be61f32b84ac2c94b341509585a4825ecf1314095849187e8afe2b0d49290a92854aa2a30590f2d8256c2eb60a0b04858222c19d61eeb05a582a1472ea17af04919e224131a09a9370a554561a920a851cba85ebc1246761506318eb6c3d360d9105058792c2dd66e1586e485d441499761586a187f7c2d9a7da505758242c13361fa2a50ac29b499ca20dca90ad9b94b82a1e8ea10ac5b34d4c23036ae0ac28748d0a1fdf06a193794dbca47a504699bf94efca4fe5067582bac1416090b0f2d8266c4f856fe5933685baa9fcb5be53bf2c31ccc9420c4d042e9ec84193d5be584698313410ba16dd0b8e85a341446083317878796adbcb0c6138725379660b21e5b04ad8282c12160d6b067587bac421a0c610626821748ab26ee50b8e99e92ddcb1e8d0448829342ca20a30b372dce143fbe6ce5182c8796c14164364b972c2d243ffe085d0f2e85b7412d236b0b672dd39499cb0d4330fc5d39614da096d061f94394144658e585708350c69a2210cb872c350c96c950e5846990d94141616eb0f2d8e19c1066085d06399cd9417b66b090fc182b8496cb356310865cd9619a608a70bf38e33286cb0d6b06a182b841be96d65953b830029acb0c9d0b595d59617b66b08aab2ce94c56a659a0a2b2c7d942e517965ad308c782b2cb0801068a82f7415e60c950f4a82e543f2a0855182c8796c12b60d5b05ad8282c12160b0b0b8582a2c18961fcb0b95826ac19d61e9b065585a6c1a1616ab0b8d82cacb90a7ea506ea82f543faa1f5705bb82f3c14be0e3f0f9f85afc103a53a4abd2ccfd4781d67a58b6e91e962e4e08a70b6d82f6c2cf673a5843d92962a74b09990b6696694fb4b2b0d3b54899dc150a25770bd782f6cf112171d18b0566961a4a0c9eb4d2c20041a9209d106e88324415222f0cbf52c2004e24a4425056a87d54854a58a5053b9f49477da16b9056083214150278a50fb750a96100217173e928efb42d720ac1064282a042f2e78a5869082012b14b080106a491c943e6208b1065882ac42d6208b706bb85fdc141e3f5d060e8e97a8e4b08013e928efb42d720ac1054083484100a77f91a7a5f496100259250f5c85c84150208c12aa2836e42cf234f4ac92c22e4eff23ed51a7a5c49616920cd3048e8347413ae16f70f7b828bc127e08ff057f9cf14103a178f0f4c87c942dba1727045385b6c17b60adb0b538231c2dce23770b66891da884b0c0105a490f1414820e410b8887c441a521717061b834dc103a63c539e28225c3d3216cd0408834c4561a2d6112bb5cf16776e71c50b5c58f161a4a0a56a1e2d6b1414ee1e7704e78597c3dbe17df040e85b34133249c534e2c3494113d49c5a8e294962e38b47050f5c54716170e1f870b6d82f6c15b608c712bb8318446ee16b90f5c91c142d1d5ac5840083524c48a0c612522943143e6208b1065882ac42d6208b706bb85fdc141e0e010fa48fd743d320c1d1cdf5431618020b491ddb959143d320c1d35a2825041a821eb104d88203c121e4f84b5a2d7914828a6e453ca254d1616920d7d041187bf4171a08e30b8e9f7e45cc1554585ee830e48a8b2b810f9e5e516180216cd27229f2a43df21f81164e8333a828b2923148985b9abc8b16cd16e15b916de6256d0a722c5b3479066684ab22c263c189e164f058785cdc13327384a522c7c946d7e3bb72a22589162d721eb904cc991143e4a36bf2382951161a4a0c8eb222c30041692578504a0835043e621eb104d88203c121e4705040e85cdc9f0b16490b6688a32af0b53851b5f91c14131e0c4f0b2782c3ce70b16cd3b5454e1613120c1d26c29e6142d9a081116e153616524616e705ed85b3410222980bcc2c20041a925e850458832c4156216b1045b835dc74bd5e859f6a95a14de6208112b6855a16f50a668585a791a162d9a7ca8bd42c5b3410223c82b542c200417ba0dd11bcb9ba843d821fdd0f6c57216177e087f0fbb87f7c11ee1fcf053f82b5c12be083f3b0285ae43d723ed5057783214eff2086f23828363c3d321f25398251c1610020849062482a8413820a80b982c200417ba0a1d34829541415020a390f9e87d64ca0955058bac99416143e0d653f648e94462016905840082f7451ae4e050f9e828e41502169f0bac947e29c0b1f592ffc5d81618c23bb71b468363c59f21e990f9294814150a63f8a902c200417ba28d72bfc822e415820a810f9083484eff209b904378ec0415de5ff90fac87cf41a064005844182c4c5cdd5ff9850f835949ff366a10b4f5dfe6124617a2abfcc200417ba0cb90b9085b8419822b810f9e9e7e4c7f317a30491821bafbf30bdb04bd82fec1c0e08a705b385ca4c0b216dcbcfcc30e4543a169f057785e14a3f33f4d3350587e610020d1505ee9b9e418c242f905ca87e5460b21e5b050587f2c1ad652f911c193ee2a5f308013a5082f7285f3080105a48345417ba557927dc83664173217990fcc85a5c196e16cf06e7830bc165e0caf0f8282b841a1e0999169685f14152a1fc517368233c2e9e1e4f18c68202c143a288106b28a35cdaf30bdb04bd87e1c9241557984008345417ba0bd50bea969e413e94979868a87ffc13ee0e2f069f8e6343e0a23c0b73cc20041a2a0bdd353c82f5410be17f52d3cc7c146ac56a79840082f74d0f20b990bcc82b3cb8f17c7986928233ab8f30d153c3c87e5460b21e5b050587f2c15717879868a87c14f02168798fff93ee413ee1f5f068a87c146ac67298afdcc5eec1af64a58a7dcc8444cf7177b98f8e8338c2d6567b98400835241a2a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d30be987afc18fe16cd36669d6b29b5b09250bcf5d6b61a2a1f053b5482a1412de57a505278309492ea092330d6c35342f4541ad85ee8234c3ffe58f505318598c3cc6096306b182f4c2fa60a37049b8303c1c1e0aaf05ef87afc19fe17ff071e827fc1332572d058282a1412de60ad05a68248ce5ea17a2b056ce63418160a0b0f4d82d34eff14f2d868a82e545321572d868a98cb4132a0b9539969acb6731a4b2d97878302ae65b0b4d397a8a642c65b2111040596c3413da5ccd366697f34149e7ec9056d87b6c1bb617db0b6d8276c17b61fdb0bdd82e1c19ce0cfb05438349c12f60b0705a69a8b417e22986b516c2d248e6a642d04ea87ea463c2172905e887fa416ba72f519769d932c85b179f05a487f94102a1729210087d742ee217930f428be1c79a55fcda4ba82d34c89a3e9126a682fc4f59a0b7f20e682f6c12f60afb0fc38229c2fce0a1726aa82f442f3e69cd0ff282054840256950be185e8ad39b0b4904ea8a4b42e520d5d0ff4507361a0e16870b7385e7c9d9b179338908354c5f0e0e130f425eb361b6a0bf506b587dac1416170b06058592cbf320c48ae66d3334d99b0d250bcf533369b1a0def0ba690d34149e28d724669a3362fca179ea466c2d24b69a0bdb04bd82bec17f60e0705b385ca415a234a30ff482fc41212408cada6c376c10f61e4905f88fa1c686e0b7ea1a6d25d4c89a3e9134a685e7a9a9b080104248fdd42c96170b051587dacc099694d8bf29513417b616bb04bd82bec3f0e17e704ea95934ec9b77f904b75593618020b4906698cbb477ba1f6523fa85ca43ee60ca305688f34c14621fe90fc89d1363e121740aa26c5b9cff19644d84008792c1a960a0b058587f2c1ad60d0b3026cb0cca6aa0a80bfc6d8e3414160c0b0f2582face71a0b7f06da82fd42d5a1f6b2fcc8c6d2e71b17932d9a9c482c71b1fcb06b5933d42d7253551c0e53636f91a0a4f24ba83454169a29910bd18325410aa092320fa8302c1c160d0b1fba8282c12160b0b0fe5835ac10960cab06958a08417ea09b906da87fe42ea20c08be46c287451ae68b504a69cbd42f46092304b785e7cfe1a0bdb043d8792417e217092046cfa1c16fd7f0d85a4825ec2e527b0d0ff28382465da09931ac55ec361aca22d6ad86c2d241a2a0c6105708e634149e0c0b07058342c3e4a0a1d146b8282c12160b0b345a85cac13561e9b06558352c1a56094d3e06837bc532217a3064a87a541246096f04dc82fe411721f850bcf82c7c1aca6d7914405f03616920cd30f7c836e4fbea096f200682f6c12f647f50b948305465da0ca306b98b9ba801b087b04a485ec42f3e2881335082c7c2f4a0844a3fac2d242d76097b0fc3989842e520ad1060a8e0dc14617df586a482d241a2a0923063187a543cf20d7904ac83644163e0dc90bcf825a478222880a0fac200499ea0a0b0f25824ac115609b913d887fe415021751059a8a9a46e8172f5840087a6c1b360a0b05858302c2ed624e2a67ac200418960d6b062485fd4a6aa3190ac7ac345417ba08d336da8330c2fae0bf7041e828f43e0a6a7535ba8e63418160a0b0f4d82d342f456b75868a9f9d4172a39b10f4d8366c14160b0b060582f2c1856176b05a68b344a6aa569904005a5d6124a0d9ea4bac7a6c1b360a0b05858302ce5a97e75840082d342f461e9b06cd8282c16160c0b061585daca5116a75868a911d4192a0b9505a685e8c3d360d9b050582c2c52ea0c2b0bb58b0ca88eb39b10f4d8366c14160b0b0605830ac2ed6398d068a82d342fea67b50b8a82cd452e967b596198d4428f6b0d150b8a82a54c6aa2974a5dac3454876a35110b8a8a5d2876b0d1506ac8f784c6a96db58fff9b0d41bae09f70faf88444c36979b585ee830e410721f3d241a8a8c41a3561b5868a9ecd4172a5eb585a6962d2dd6b09090ff453ad61bce1fe70b6d830ec170e0d7b2a5a82752d56b1e6919ea8379ae56b0cbb0f5d85b6c3fb60de704239b2d6b12a09d4a65ac7ffce96b0d2504cf552d616920c990b8c85ca2f16b08b30419562d66ac66734b45ac2d24143a28d717d18f5c4670234b705ed827a41bb63f36bb9ac2484150157358f898220ace6b54992eaa51cd63e4a1648bd9ad4cd49a695b3586a9834e4f3114b358b5c8c5d441a1533585a695262c66b7ec9141950cd62d721eb91410830e490694d3585ee930d460b21e5b06ad8282c16160d6b068585c6c169a0bf53d4c8cd8afc6b0df10b5a82cb2dc6b080106a4822c419620ab10b5885fdc141e21ceb51ad4964c46a0b8712409fb22c46b525905c387e1cecb20846b61ad2554cba94c3585a692a62e86b0801068d8226c1416088b0fe587c2c52214835840082f741ab20b591fc0500d6190a2bad06a757f564f223058b7eac2d3419ad4fd58bb28ae1aefab0c0105a48334c15b6167b047d8379cfbaa17410b9487ccc11122a20beeac300457060b48b6eac345410aa3e911aa28ffb2cbab174d27dc517562fca1ec4bcead9554180159d586a696594ada949d5a16a83452e3ab0d15216a95b52c3ab0cbb0b5d85b6c17b60adb0b538231c4e9d56d586a688f0410c61e9b06cd8282c161672d58f258292c18566154a16ac215460b21e5b06ad8282c16160c4b0fe58342ce78978d59941833441bba655905985c356103a2e76a86ad3d546cb960d5860085f7413460be7103e9bca29eab0ac7181083772aeab0d1b0b8d8282c16160c4b06a589d4296ab0e130fa25cd563e861e52a9aac2d34412563558400835e43d821e78aeaac2fd4176a31e2a6aac2d2419a616ed140e59556182217411240824eab2ab0ad122b25a556bf320848a4aac2d34b13171559c388da34d34961559f489cf1282ab0b490669825ec114e20c1048e8347419b9665585ee8302c3e160a0b044587f2c3d36089b160687ae284ab3f55282a5f156cf526c54ae2ac321479056c55ba2a85984fb91745585ee99ea4fb923bb705b087c2c51ea088b061c8d552a0ab2955302acbe6460b24e893e4457e5617421740b7cac7b041142) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdcaa21c200443aa436d3e76983b415016843868a825643f4a0cb936ca8a9b28087476d05d15fe0e19aa280106f385f9c3fce16db05ed830ecbf717b8386c48da7414956b8384059c80a970753032e415ce0e2f620844a9c1c20041a920d1505ee822542d2a5e83054082d44100a0e390f5087cf43c9a0b6906e482aa41b220b8d0b7e8b8c2bd07080106a482f743ffe0991171885b6417821f3d05c682aa41a320b6906b4879343e060804ae41c345447827083042a8c1643cb6175b05058222c13160b4b34d25c20ec6063f6d1c385820e169217bb0b6d859ecf61a1728a781c59ac2e163536ab81c38243fca16c4a381c2d944f717b03868a87b943ff16b03840083744df2a09d0a981c8f046d19630391e09340c1416098b1fb69a6929a071e4b2d015d40e134e16e714875940e17ba1703129b8218ab207476d2aa292cd292071f8704538c58413ba0b4906699e59463c208f31e965d80e1a9a23c0ab01c5f94178a09d512b08321ab40751a134d25a80e142608132f845c80e18020d150bee87b44835a757d05a0831642cb208b70f6785cbc155e1f810fe785b34fbfa17c53ffe83094161d7ffd868a8262410221fc5066787d3c4166212339fe859541aaa78fd2ebe5cff6456e3e3d1eb88e7c45f457dfd868a87c14e3aa0b0f040893bf4b3fa0b4f0f9297152b3fb1ef938fe82494199d71fd9eb88be8c448641fd85a488c747dda1ee9059853bf62caa0d550faa83214150a0b4f04a7963f47fda30590f2d8356c5f320a0b058587f2c13560d0b0b5595df2c9fb0d59173182012f1fb0e0936be563f63d36099b06cd8282c12160b0b060582aac1a360dab061588754aefb0801068a8333c543a6d7d0704975f412b21fa51df685e1410722836aebecf9d43e9d6d7d8f248fec42d89757d86a4939f43d920d7705fb8303c3eee16cd20be82cdc10226f68a0bec3454184a0d150f829b8d29cfb0c01068a85f74a75a53bd041a830d418be08bf06c09bcc4107e547d04c7830941a2a1f0538ea5d1f61a9a4254aa3ec2d241022080d122485d1c3e8e08c7066387d54150a16db04ed82f6c3fb6167b06f3834ec2d7608a718b0831ec13ba0949043488762a77b793d0be287d54967a16cd2f9e9e2f4d97a1f1f068a82494151e1f0533b68e14c7c7a0bdb06ed82d1c118e0d4d2b5e93af62ede76bda3b68218aad7b0c0106698ca0cf1aa0ddd04ee85d043d3a0ab5155887ccc6c9a095d067a5b2f6c97a33c2a65ec345414460c651815592f61a2a1f052b6a5e2f611a61fd3068a87c147362497534ba8213a817b09dd0f4e89222be7b0d1505ee8234c3f2a5b3d066187f4c3e4a45dcad9edf774d67b0d250f8f52cf61a2a1e5f0fdf9b4f43f2a1f2524ea8363ada7b0d150f82954f2ea7b0d250b4f554f6adaa0d8f049285a7af27b0d152cb687c14dfba0c612fee8797c3f7e543d057783214fbba59d506c79fb24beda094d1ff688f043d360d9b050582c2c1a360c2b0b5c87ae4b1da73050437550f6b07a0d4d221ecffb469424cdcac1ecc1643cb60d5b050582c2cc07b1fcb06859ff762e3621d4afeec5b344ced6fddacee90f7419be1e5f0b6691a14af4a0d4d06428ba34151e176f23b69dfe287bb5ddd3eeec3534b2c95ddd85ee8234c19861fbf0b6695e948bbb084f24ba986b2b3bb08d3292e85954190a0a85276e87f4c3f7e39b124ba9f9b29dbb0d4d06a48234cc5ba0ca5055287a943cbe176f06d79f154fcd962ddb86e96374f2da5cdd9a509b37610c64cdd8f4d8366c14160b0b068d830ac43a958dda46e96754fcd948dd9faa8363ae1bb09893f3682bbc10de30a114aa9815410c61e9b04cd8282c1216092b045582aac2dd60a9b0f2d836ac15d6169f150e90db49abb6a5d3b2e836faaabb080106008340c18720a751df68220c15820959058982a04143e2ed31e69824847d95765d85ee9ba743e7a0d03061c829d480096a5d8b8485e4c6026358aa92ec2d248d0a1e5f0fdf95b541b1e28d7345a8253447823fed37f287a6c13360d9b05058242c16161e8b0f25824ac11560aab04f582fac1a360a9b0f2d8236c13961f2b06d582bac19361f5b0615933b4de3a436d0b4f8a874bd3a0dbf0b8485e4c3c9217bb180985b6c6b16167b1b9b85ca2bd3b5c9d374ec35f410020d15324e8c57c4d6e0a1f052e87b942ea27ced0ffc8cf4413720cc11ddf5727617ba37cb0f9e830e414ea0882b24ec35241a2a0bdd06be8c57c143e08650fac8cefc3f0a1ea90b549de82de3b0aef06dc97fb4ba3a671d85a48fc4c686e17bb0b6d859ec11f61729060a82b441aba6eb4ae8ec200416920dbf36f682734bc3a26b704b4829742e527ced04bd82a0417b61f411ec085a7abc3b080106a48345417ba08d30ba49907418ba0833064e879942d6660ed054082c842e421f211df685ab415fa0b1310195907610020bdd3e7682a043ea20ac10b60823043c9a5345053a87cf2bfdb0bdd04698248c144608230437820cc6f961f3d06398b4acc7da7f2106df58fb619a629670f99823949ff16ded84008345411a60dbf3b7682274c1da0a810b908efb4f9da0c5d041987994605677b90f6c836446ced76ed840089adc14ba5aed3e7682a02b5db0801056085b04118260ed29a287c7467b57ced8400834843e421e4ca676c87543d7216b905779a41410de58eda74490d22d1db0b490b9487ca4f1625e08b076c20042d8208c105c657db61bb60bdb3cb28c784142a2f2cb3b6deeb4dac9476d8f4d8366cb6db0a0b05858302c1a360c2b31b6ceedc43a9436d85ee8234c12460a230411826e410661f3d061c8b732f2db56d50f87565b61a2a099505ca85c54a2db0d15061287f149cd97e6d8b6695e944cee6baca736ddeb4129a16cd06c78797c3f7e169f050f8ffb43d360a0b0f2d951b4fd92288105ed85f9ce0da3012aa36c2b6c1bb616db05ed8339c2fce23fd3836c234c19a60b130bc98264c1b7e1f331f839e2d2ef5b5bad133b8363cfd927badaaa48376ab75b4aa135d6c363c975b2b0d2aa4895daa75b) (ReplayFast.packedGroup 6 0x1f9eb379c202c95e546f3860083834141a0c212fca52bce1aa672f385a485b9c13ce212305ed830ec114e0a7b15e15d3ce18020b49056d859ec68dd78f384928267ab1e71fff064285bba91e70b4d0fbb5c3ce10020d493a99822c415621ec905fb8303c1c0209010fa4833243eee080b05a6909cc72aa0ae10f7a83384e766251305ee9b28c11a60cd306818218c3d360b9b050585c2c3f560a9b0f2d98e2415a608b3173782c4c11060c390fdb826dc17ca0993064285f94e0661f330bd293ad284e71ed1068a8234c3ffe53b3059b9cecc4a2608630f4d8266c1b360b9b05058242c1616170b0fd58346c3cb60c2b0b65859acf91263890f5c8346415a6295112365cece3e4a32fea9d9c34543ffe0d6d04b6833dc95664e891f4685adcf9863fed0411834d42d2a099b048585a2c1b560aeb050d82e44677e0b8d05db85c74153a172506b2822cc86862a4ea559ca04ce56708d32f998340c7dee2a13043182f6c3d36097b04538282cdfca1e8b070d8346c3cb67c8931c487d4415a672e51f1b57cce17ba08d30f9e93c8c1a36171b0f5c8282c16161ecb04d587a6c1ab60c6331c4832cc15660e232699cea743db1753386a48234ca7c67fd3065282a9411920ac90f2f87b44b065613386698b15c2d721eb910ea87fbc3e3e1fd90f2c85dbc2fca288105ed825ec2fce287f0f2485eec3f7616db04ed8321c3e0e0bc504c987ccc15e24fd4ac19dc0cc2e160b9b14c85c0ce1a2a1fff0b65859ac68e17fd385ee8234caaa616630f318258c1ac60bd3061e87b4c18fe0a4f3fc19acb4169a4dad3ee9c314cad8628d72596820041a920d152fa982dfccea60db5043187a6c13360d9b05cd8282c12160b0b0b85824ac3f5609cb0f95836ac1856176b0b3585ae43d720df5059a82c342e1a0a811a8882a841bde0db90bcf8c71ccd4217490bd282f941af20c550f6c822a410895f538b9687ffc179a08ed15c88206acea7080105bf836d410c61e9b06cd8282c161616eb061585dac149a16b906fa8228450b1555385ee8234cc3267793066182b0c107a0a3d1cd893c8c3d36099b06cd85e6c1416090b05858222c18161e8b0f2585bac15d6176b040d8362c731a16b90f5c82d34df2608010fff95a8c18a6605304769c284126a17b51aeb8eb6ac0a70801132b836d4ae420a4cb7c9ce1c4d6054f93a66e9a90aef270b4d2bc9cd58c4782398d3dc9d464cb7270bdd1ff687a6c1b360a0b058582f2c1a360c2b0b5c87ae4914609390f9e85ed41a6a0df4acc9c2bc41c26640104a45c64eb1da0862a8c9d3374532161938fdf8363cff060c530fff87c94e5260aef06429a2d4129a211705e682bb295270a5105185ca4e3df20bdd046987ffc3da24b1335899a2d4150a086f219a8be643f960c2b05158282c1616170b068d82a6c1b360c1b05d1833b410460e230f9e9e6d410660a752b9a5ac4e129a443ca589c20043ffe5be304a68d28461423fed37f28845c3d36099b06cd82e6c15da0ced05058242c1616170b0495822ac15560d1b054d8796c1b560aeb0fad830ac2d96166b21b685a7c543a47e3146b9204c10de09b93f8682f6c51023d81050f87d04997a0a810b908c5b290270b4905ee93574b686555d0ff282054d0861f3d0b948287c1afa57a0a3f1c5954150a70dcadf1da2d42caa0a8506a69c372a7c74b233af18eedc15c21fbf0f2f9d80a9bc70b4d25515d78e101664e3066f8797c12da0d5f3171825349d7a3ba306429d38c1b5e6b3d257182f6c3f0e0863368487fbc1aca09d50bf287c7a95c716e70f8f94b8e2fca738cb171cc7b42e9a74e306d78ba345bda4ebcba71c248cb1da0c62b271c3534fb461fbf31ca9058cccaa3f772744821bcbec67f639b4e830aabec7080105ee87ae42d723eb10f2c823f43eb2169f05408318cca920a1f041c82a843d360d9b06b282bbc14160b0b044285f943c960a4b19188fa441b1217b107098231282c7080106a482f743fba650304319238447821e9b04cd8366c8eda58ed05058242c16160aef043787a2c179616eb068d82a6c3cb609cb0525830ac110a1eb90b5c9aa143fb24c430b4f995243db20a1f0bf2827041aca0d89275a82fc4ac0617933836836fc3ed21f2d2f905f68e17ba08d325518330c1586083d051e8e6c49e461e9b04cd8366c3d7216b905058242c16160bcb0b7582bac8d4656a3a32182002cd471ec104c651a8e100209390f508228414994aa39a9687ae42d720bdd245199954e9466ca38f9e8be741a3574a3840082f7411fa16fd046c8d4d4b1c968a38b7e837d29147080105ee87c0c147223c11ab1837d417820a80a791c2f743f960c2b050582c2c1a360d9b1cd887cf296470bdd04698598c1ac60bd30be9830f41c7a1ed3063f835b415c2096d05bf8202c169a56c331e18bc3c10020d490fc58792c1796092b045587eac7d2209b936669108c1bde299106cd82c2c14960c2b1a8887ae4504209c106c4830242ed27b02a211c7be477a24022ac11c29c4188968238bee8384c1aca2e610bfe9418280470dcb061587ae42d721fd933e193c0cf78567c384008280412717bc38f6c836142f3e17e50bc98abb4f28563c386a487ffcc05209232da48318c3d36099b06cd8282c12160b0b0f258386c2f160a4b06158fa443cba1eb90ba4823a41ab22bf4ab61cd5d4150a299104b78366c16160c2b19cc5cb0e150a257525da859ba85870d2506cf5f30e10020d490458832c4f70574c3840585b34f18564c386b29130e49c24794bc61d2eb43eaa70c2b461ceedc9e866548b861ce14c17b60ddb04638269c4e9d5f439ddb85fbc9e871eb9262185ae2ae873fed3b5e963b469e97b4384e0886c2b6873e9129c15ad0e11a6083339728256c1216091aa1a1c2f6c4c657d4386a48345411a60b150f72827941b924d6504195e50e16920d1504bd87e1c114e17e704ea8a4b42f4a1729062a825a41aba0be506399cd928c8735110f6082f0413196a4386318990414463f66a921c2d243d3a0d130b6e823141aba38d0a621c200444ee))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x533b86f78d5d451ae671cbe9dc5d641ab20b1f04b782bc41c260d650462514ee1a920d15046987ffccbb60ca50b52831dc119216d3291d85cb411da1feb060d8845c1416170b05ca8302c1a360a2b3099548ee1a2a0d5f06da920ec3f8a1fef0f8f9d0ee15e2301304c98a2041292411b05ed9cd9290775bdb050582e2c13560d6b0fcd837d41c6a0b35069a825c413c608452cc987fbab7b7080105ee8302c1a360a9b3099838ac111608eb06fa82cd41a6a7b9b05405976e10020d152c6d9236c1c020cf706da8d58c1bea0e35069a9f36ce1e61ef30f4a8c1643cb60a0b0f6587f2c13561e9b0fcd87ae413c677f926995f36e1a2a1fc5171b82edc3f6e287f05788384cc8021e48ac6dc7ffc2e5a784aa46dc345417ba1fff222d82e5460b223c10f2d8256c1ab60a0b048582c2c3f960d6b0ff585f2c2e361eb90b5c8875411da48a3049c87cf410ea68a2aaadc2d242f761fbb043d829ec2db609db05ed830ec2cf61ec70b538379c1c2e0d3b04f385ca41b9a3737116b9896c19e274f33eea89ab49525625b8bee8334cedd62cd704be942543e661693046e8f09288b71fff108b88f046ac608ed06da837d410020bdd043182cd41a6a1e9b05408282c1a360a9b3dcdc7cf41a060a39200252e6e10020bdd046987ffc19860ac305fb85e8c3d36099b06cd8282c12160b0b060585bac15d6176b040d823b41b6a0c4d0526837d410ba1651059a85b741502171d05a8836344aea39e2b94dc200417ba0b990bcc82b3c1a5e08af264dc350c1572549b8fe58e58c1855449bac8d9bc6c90962800b44dc2f7411a61663284dc2f7411a60d63058f96d2412dd6f1ba18d8334cfd920adb06ed8c7b42db60bdb0fe882dec12f617e72ac587cca8637095d3f6487b6c1bb631ed04ed82f6c17a20cfb1d109c46ab2371f2504059246e121a621ab88dc2d2412f608a73ac55046e19a617bb0fdd821ec2db609db05ed87b1c1bce17c71887837343e6608dd0ff1824b2c4377ec905f087b8415b61edb06ed85f6c107616db04ed82f6c3fb60c3b0bdd8291c178e17270bd38339c19f609fb050382a1c1ace1f67048b825ec17f617e7188782c1c1b8e0da705e8830c41b9a0b490bee8334c8dd60a493b75825f43d6a2f0720359c1641c5a50891a0387ccc11ba175304f48bf82edd717dd06098d79c1a5946eb85a485f74134647350fb885ca4d1d616dd284a97a542fd234a305ae87f8c2f721ea31783828b417fa7a6ab475c7a7411ba3f2b052a87fa2c1d717dd06698230c13860bc30bfb82cbc15be17ff065e826f41c660c53040587c94e8960d7f048697eacfd920adb0f6d8376c2fb616db04ed82f6c3fb617bb052382f1c2e4e17a70673827ec140e0a870fb3825ec160e0dc706e69e9ae169209a305f087b843e861eb50ba987d4c10a60e130f42901ac8e6a1f71061685ca42dba0ddd0ff295c0c17d20c31048285ce280d70b4905249462abf57455923d28350c169209a311e0980ac2e3a099d3115904ac2db6167b0bb39ce942e520bdb26958792418f60a7b0fed830ec18ce09e72b55832143e8609ef1cc687d4c6142356306da837d4185a5caaab55c2004180262611ab1836d413de30a1169b82cd4b9560a81067889d32b9570801071a82cd4c8020a81047182d448e563fed37f287a6c13361e4d05268282c12160c5d05868796c3eb63f673ea18dd9a8e570d15064a8c1643cb6095b05ad8282c1216170b0f4d832ac16563420a695c268ce9e60e0906788214c12920c7b053d87f6c18760c6704f389e6a82570c0105a485eec19ce1e4904a4833c4185a174106a983424141208530b9492e2c3ecd622b85a482b6c3db60ddb0b6d8276c17b617bb067387d9c12f61e4904a485ca4185a0e091de1580ae2dba085d2be582b6c758e16db136b8b99aaf97356306da9b92ca2b2554b06fa9b72c2db617bb0f24991644dae704b0f3d5b72e10020d4905a4834541c76167b04a38249ce74a1f750fae82f6c12d20bc9136b8faac17d20b3b313085e94146209ef04488c2841b9248cb042a8c1643cb6095b05058242c2e961e9b0f7585e8c189a7ced0f8682a0419820ba8a465c200418023fed37f287a6c13367ced05058242c1502092b045582aac1b561f410560833042e820a51043087ee41aca1fd904dc8347c4a020bf8aaa5c200418020e35059a82a04124217410678825241c5a17bb06e685b6c3d8d6e4b84008345417ba0c850542827bc3cde398d14aa837d4c0aa0b35069a82e5415021f3d37f282d447c6d744b8b968350c3ffe4fb93c25c23b4b0971feb1cb18206a90975da90bf35c12e13b60d270fae5812e1a86083ea025c5f7419a61ec306e1821fc119a50d4abc5c3454fba609490f4a9ce0ab71717d7051b96262971709db0f3d5ce2e10020bdd05ea85f5410be173f387287f7a9b17231305a45d62e6d6216dcaac5c2d2419a60c330f4e9cd941aba172906728d99aa3170e091b58838b283170bcd04765fa2e1bb60bdb0ba688f04f9161e6f054297164a32609eead45cd58cf7256a8b9eb88be8c7c7a3f890fb8896f483f97c8b9dd19c82ab9170bb50bda920d467a2099117185922e3cb60d5b050582c2cc07a0b6ea445c25ec114e17e726aa5822e16920d53067385b9c2db60bdb0b3d8229c93e61728a385c34542fba0cd3053182d8c2ec60e370507832bc1bbe16bf05ff82af41b7a520b053f8202c92160b052f055a42e7e263436a485c268c1016298105ed8219c2dce7354af05c7d54190a0a8505f7835bc1a864a0b0b2783094169a4254a505dcbcc5245720b9cc69c64aa41776f32e058593a841716db0b93927cab8170b49068a9c7cc160a16d50faa83214150a0bef06b7830948be6747d0fc19fbcc19ce0ae70b7387b9c2db609db05ed87f6c2cf60947069d85aec114e0cc70b94827741bba0e0d05f4835741c625ef30fc6829428be729230b7382f6c114e49f384ce83772e3e7080b20f990512c3e70b750fae507ce1a4a1f9ebf79c7e0c3ca55ef3860085a0419ea2ab0bb79d9bcc124a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e96b8cbc334c2d3a1fe317165065e19a644970f99831cc9d2f095d0b6e82004a92e23c12a4d85ae43d7248a304ce9df543e820a811ab19bd1cfece0a0b0f4d8ff02a92f0d150fff9c25a892f0d15066987ffc18664097384bc2e54184a211720c55025e4782080105a482f74ba2e1729142e85f0ca93616b90f5c9228c862e1f3d1f5893d1c15014317868d8fd8c2e355d1786ae9cd92da2f0c0105a4834543d6209b10b3b82ddc3fee0e0f047b91cd42e6e0ae1208bc309447825e17aa4d8d58c954676178b5c87ae460b24617a4519fd9af42f0b49068a96f9cd7ce0e290b3b82ddc3fee0e0f047b87c141a8623c11cc69605c1aa61793043b5605e3fc60d15066987ccc18e61e9322738384c182617530bdb90d9c3f8a6d0929b39922c7f815be7a9438335ad7cf73e7045295b9ae7cf0d1526b395b9c14be16df05ef949643e0a0d432af3c3454150a0c8505d787dbc4782356304918a554731a605505ca82a54184a21172e459c282adcf17dd066998b9c3e6673650ff195a54bd2a09fd307358b9e2fba1e9304ae85d4c1aa6711b06fe838545fc24366a273c5f743d265d190ba98354c19060dfd21b35839e3ea62f0721b35fd9e3cb6095b06ad8282c12160b0b0fe585f2c2e361eb90b5c8fb54d70e0938a9b3c2574102a2fe0a1b3c5f741346097d1a8e87d0a9acf0d1504af87f7c18fe1fbf0f829d99c1b1e5e670fc185d4cf50e0d93394a9fb22bccf1fff35c19612c19d97667868a8334c3ffe0c25303387ccc3d26175306a987e0cd70623c11ddb9526c3d7216b905e68384c3eda0a1f0ff58b8449885686784378248c16b25067a1a485e8ac0cf5fa70fc19ee9c2ea55fa791e08eedca9361eb90f2c96e9c1aa67ba78bc985a7ab74f0b490669826cc3d660db3040985b74143e0d5d04ac85ca410de085121235969e11a616eb062d8796c11b63e370549820cc60b20972a0d3c30043d26095d05d687eb43f4208f4ab53c376c10f60d070b4387f1c144e09a70b7388444b94d62a785a485be4b2aa0a30ae53d929c3f0617530bc98f2daa94f0d43063f5929eb7165627063096c9c12be1fdf063f87efc3cbe08f735c187ffcb2da753311e08c164776e1e5b1eba833b2b64f080105ee9d49c17aa17d50fea82ddc10be0a5f3693c5cfc157e7f14ba93dd01cd24e0e0f05ef82b84f88e0a4eb493ce63415c25e2711e082294151e74470f8f5789e18020b490f58825242e6d5627860082d242fba7c270f58826c417627227b5849dbac12fa0d9323435f09ec48e6c26ae13c5b7cc28d6c2785a48345419a65fc7045283694174a16df05ef85a3c184a549b0b5c87f64460a089eafe3d851cef8e0abf39c55df1e10020c01068a9ae0cab8e0b9506128363c191e0a8f052788f049d9a0a891ab18845cff4270a0aae3d2b1c18fe0a4f3ce3c5e7c18020cd33ec485e4c9d9a0a89052a820541aa617410ff18384c7e621f33344d8267410a21ef1355a52b1e10020c013da393b34151217410fa09dd1c47820a812a4d87ae42d722821246394b8c15dd48c7b7a38282c1ad61e9b35c385c6c16163d62b7a3c346c9e8f356335c35dd1e151e52e333a3c5dbce86a5902bda3d151c2d3e1f1f064788f049546305935849a08c3cb60d5b050582c2c3f96171b2fa15151e3e3e09af38c98c1643cb60a0b0f4d9dfe2c28f0d1505ee824f4109e6a7b06128366c16160d9f060093b34151252e30ba087bbc3e823510b123dfb24686d4247854285be2f88f74470bcf5711e2fba0d930b4182eb2e88f170927665511e950e1fbeb223c2d241bce1fe70b6d830ec2e4e0d7b18585411e16b20d59163b5011efd2a0bdb20aa57e1e621e0bdb06ed8231c134e6d6513a751e1e1a2a0d1b113682c6ad70f080105ee87a8414720df50b7e87cf2fb0f43990fd15761e1692080b06a98339c13ce16db061d829ec3c9235533a7982f2452555187862e825cac30f0b49058c822642e515e8785a4838241a12172904bd82f6c535546878b41821b2f50f296713d39d184e9114a8785e698a1ca50f0d432dc558a1e16920cd32d0382294134a0da505d2829dc2d9e16df0f6f82f7c10161f252183831841a860d153f6482b6c2db6170705c382754190a0a850fb782ebc52aa60550fe28207c15e24b54a183c34541a866507040f87f144782398d3c835941e15e20e131dcd5e41e17ba5a8b182c8796c1ab60a0b05858227c3f96171b0f5c85ae458ae48a3040f87cf41afa315ead03d83ac89367f833b3d8350c17ba0c530f929501c1a7a0bf73a03cd98cd4f55407868a9ffec159e08af30fc9636c800e1fc50ba79d0ec119d4007aa4d94be2fff76b8332bd820041a920d15357d822c415621ec9070087d24b1b67efb197f9c3cc2de61ef30f4a8c1643cb60a0b0f4d87e6c13c62a57057885e8c129209230b5b8fa3451ae6082bf7dc34542fba1fc53e6d82edc3f6e0af118af8252417fa627ab57dc35241a2a17dd046987ffc1346398d0fb08302c1a160a0b058582e2c13561feb0f4d87e6c1ab608ed0b96955ece1e61ef30f4a8c1642d4a08c904b8935ec3fde0af118098384c12926401063d989ec17fa1fdb05418319c3e854d7b99df8278c4ead557b9b0883452caf70d1505ee8234c2cc60d630be98303c731a0c0b050587a6c9cf636112d86539ee150a764cbb3ddca6c18a61f252550915648f4a727ab53dc2f74ef2a08d2b93dc2b341a86547ab13dc5eec14f616db061d85a9c1bce09e73244551ee1a2a0bdd04699ae0c9736453b0b318798c12c60d630be98303c187a1ed3325d82dfc1b6a6bbb0fe282c7ce876179eb5ddc3454e1e61e95042a9daec3c92094905f885ec415e20b1f2bc5826ac1b560bab05058242c161631c705b58266c11960df50bd182234151a0ba8bb5dc5eec3f760a7b0b6d8276c18761ec70be38279c1b9a54bb05429426c15e230130bcf9dbac518954bb946b9556ac97708010fff85cb4d21608ed0fdd87fac10360c1b04ed8282c1616170b0f838302c1b360a2b299d93cb43d7228210f2c9f4ec1501) (ReplayFast.packedGroup 6 0x3f1335d787f3c1a86784b39015aebe2d9a2e9335458d7f2a75f090d1088986bc842a28d726d75b6bec4f60948a6d7c2f34b40e4559255094564ce3a555b0f2497a1c2d3d71af8ba082084146161af860085f74106a0c35051a835dc1b02572f2c97828fc1b6a080105ee8350c478235632fe78e6341bea0d35059a87cf415020a39345796e4c2d7258af96a28c162d15f0d1505ca87f147fda0c1f0f4d8c04c14160b131b6b53cbe2e123be32d9755cbe107e6f312a3e51cbe1a86166d390156cbe2e122a42b597c5f7419a60a7d0b3e82d8c2ec60a332ec3574be3e0a5c14b697c5d5c842a5be6ba97dc3cce405552f86a4832a415520b8cbc97c36444e19592f86699733c9c5e72610f9987a4c12ba4059041385b6c50b54e2f85e385f1c2db609db0b3d87eec9b155a2f86259b9a47bbd4a2f85e385f1c3f8e16db04ed82f6c1bce0ae72f4a9cd92e85f0cd304b6828fc80b2502f06ee828b42e4e1fe31f4c540be19a61e9d04ce9911c3e655fcf868d85c6c14160b0b0f4d8356c60b23fecbde7c796c1ab60a0b058587a6c2e363395043150f3e1a92711b04b482b441b921fe904389973e17e20d88a2e7c3454104a7458ace7c5cb4d3ed69cf840082f743ffe0d9905cc85e642d2e0cb706e7830bc1c5e0d2f0457832bcd59d7acf868a822545a616acf908882664169a42cf05709326a859f48cf06875f33e13326b82ae67c379c3fce16db061d85eecd19d64cf85a48334c3d3a099d1d985a33e1af64d8aa467c37b4950d70cf8bf28e8b4143d60cf94009212cff057f4fbb9a85b42be9f080106a487ffc2ce2087105389e1643eda0dc90540829741aa216e8a9a7c25ec3f0e17e730c39b2d2ba9f41ad05369be3a9a9f0de70bf387f9c2db60bdb061d85eec1bb60d7b2cc75c53e2f2617093d275853e2fba17930b849e93cfd921e493d4385eec5da61e83186f5e93e2fba0adb0f6d8f34c2db609db045e85eec19ce0a87307385924128a2f86aa27c345411a60c5504f28a7d2b09f0de70bf387f9c2db60bdb061d85eec1bb60d7b2ac75be3e2e9a356311e08845c996a518f0f6a962541bce17e70ff385b6c17b60c3b0bdd8376c1af6598f32c79563efd925f68b2c7c7ffc3f1e798f9d489ee4ab31f0d150fff9e83cfd925a0ea8c7c34543ffe688f3c87879fc12da1f8f3b8787f14133e091f070982bc4a91e7ec9056d85f6c2db61fdb05e38339c1b8e60e706e69dbaaa91f17dd04a48c57cc4f60bfd32005a23e2e5a3fed0f4d8266c1416090b062d8322c3eb6570f3b87d25e4f725570f868a82a54772a08010fff823b4126a4979385095ae4176a7d0f8bda8208cef720a9305408ed6c11b21e912ffb5e43e3ffe17bf0f3f85a64835a096d0fc75843e702627b6a087c7b54fd2a0bdb04bd952d29c1f1f4d25c15d83e2fba27b72c4a8c1dc74a57a0f861287e3ab41f0c0105a487ffcc30e1e492e0782522841f099305c99c652b81f373304cf5b03edfee0832a607c3004138a1ec50bd085ce2881f08d520235e03e18d65b6d05355a03e3cda23b6a407c5a748095700f856e87b5419b9600f850b9d464a1297ff786a69fc52bfef1e710be05bfde13ca5186a7fbc2d242fca09d5149685ca415a26bf6adfbc264415016bf786ae83224d1d616dca9fbc2ed464ce755906fa5f7de12d20d51388d821747c6d75f785ee87cf4ad72360d0b8d5e7dea93676173dc95a7de10020d49068a8314cb8ee08810f98822c419620ab10b6487b2414ee0bf706078380412021f49066487ddc3e0a0d4335c1963dc2e4e08a70b6d82f6c15b6167b043d9dddab1ef0d152dbb8379c2fce1fe70b6d82f6c187617bb06ed835eceeef1ed1319a82cdc72aa7b7786129f5dab6ef0d1526bb82f6c3da27c77061282b84faef2a4f293b82154e5654d77868a825ec3cce0a173e3b8309415c20d6d068a87b44159a5277042a8ffb4133672b30485835f49d120823069a85a2c15d60a1b1a318dc34427d527786c49f30cdcd20c4abe3bd2a1c166d5c77ab5382f6c12f61f7b057d82fec100e1f8704538799c2fce0a17068b9e85c19ce0ae704f385b6c13b60c3b056d8251c104e16a70b7d87c1c1c8e17c7053d95cdcbb6e0d43047b576de1a2a5be73b9b9529c9e6e0acd319a8350c3fbe1fbf06c788b543e0a0c25068d85c6c11360a0b05858222c18961feb0f4d8352c1ab61f0b1f488c164776e5cb705429f2de812a086eae5bc30043ffe0bcd0fb6821249b2a0bf1050f98cdc3d26095d0b6e9c46c18da0e15347582e84726e08f4a79bc350c3cbd773786a18257aae6f5b8b389b8229414be16df05ef8257ca4b20b052af358cde16920cd30f999cd943d3a176506ae85ca413e20c01382c879a474ce0c210f5a5c4de1a2a1fff0f829b45cf46e1fdf063f87efc3cbe6b8305e69612c3ed97a3786a48234ca5ae0ca50b528217c19be09df261b82b84c66a0a8ea61bc243416920d15066998cd4151e0c2522eb87ccce6ca1e9d06ae95a542e5217c30bd991f5c1afa0b232833836ba8faf0c010bee8268c12fa08a30681821443cd217b10f78827c42e821fef04908afec7dae1eb8a2ebc30042fba0cd3061987a4c12ba16dd388d826741c2a77d5067985a043e827ad704be8328cce8d7ad78bee822f411ea0c6d064487c7aa5af080105ee9335c17aa17d50fea9b49a99af0bdd04699ae0c9aae0cc305618274cd4f61e9b04cd8366c1416090b05858302c2dd60e1b0575830ac731a0801068a98cd4109e0c25397287ae42c9a0c4d065085bd4cd460a80a6abc34542fba0cd32acb98cd4149e0ae106129ee5c84ae0c330f49825742dba711b04ce83854b4ae097d06009df542d026a56ad2bd895c726d6a578bee822f411ea0c6d312bc32242f3d425785a485f7419a61f3339b287a741aba56950b9485ecca0ae0c0305919490cd135505784d18228c150a085104ea879a43de209f10bec823e4d19a17b8bdcbc334ce32e169d374c85b74d136095d2b4a9f8d43e6617b3069182f64a4855597aa4c8334c832e5d090669831cc1866))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd650bf28c8339d033bb70f858222c113622d53b0165a06161eea81040888adc7c7a1e4904a48890ce6de41fcf540c7f3c1a862e0905a6a4a0565039c811a508e63325030b49068a87f14199e1f4f2b8185ca42ee24702ce40c8f05d9034d5f2d456b206dc7e0d4d7280632061a920d1504698248c3f461e9b04cd82e6c1416090b0b858792c1996096b0b758796c11b61f4b0f95879ac15d61f5b0b35a5c04162a16650532820cc1b92165d215085d442dd21e4d0bf887fc412e997018400835241a2a0bdd0469831543dca09e53ea18372410660b7d06c88327466020ba93da182e33c6030d15042a85a541c325cdd3c8488b53ba031e5b06ad8282c16161e9b0b8d88b544e6db501a9f19ae0baa0317dd35018334bca031ed123428335c3eee1fbf4b0082624b09e1fff05e6b44043f066b832c2582bb3a203627b5b009673c159a621b23d28792412927cef06789d3cc2db60ce70fa997a5449ddb60193318dbd4fd919601868a8363c184a767f0630b70041bce16db0673b28043f0641bee500c8f048c7e0aef2a4d97f3c3d724f43343385a7c143e17e506b293ad3b803e0010577b300447824c9ee600c234c19a622d535ff8346c2e360bdb050582c2c17f60807248187a6c1ab617b90fe88c1643f4617c304918288c97de086ef000dcffc45aa0d1b0b8d8282c16161e9b06ad8c164d7fe0bdb050b9240cfb0e7cb6b5ffc269c2dce4e7eb9ffc8f04e1fe30593a71821bcf3fe0bdb0fc38285c92064399218b92bfaf3ff16e72d7f87f446a5a5fcf0f5c92bfc9e861e590bc38287c13b60d65070987fec2df23b21173056bfeb9fe5fcf257fc218c1b360b0b061593d0ce19e169eae7fc2d24170e0c4715b685b6c1876167b05538377413ba099d11075c3fe2fba0cd30f2d8356c14160b0b0b4f87f2c3d36171b0bf287ae42d7277f92621821bc143e0d6504ea82e1c2f0e1f87062385b6c13b60bdb061d859ec3d8e17c70b73932fc154e6e7f06e68384c5cc27e3f06a95b9feb39e4d54a73fc7e0cc911767faa5f87e0c45aa0d1b058d85c6c11360a0b048582c2c11160c4b0b9587a6c19b60d4b06958356c3e163e91182c8eedcd37e63bf068a8234c19a61fa30be18248c1446086f0419831cc13ca1f3329e887f8c3d3a1f290fa98f70cc01d63bf868a8234c1bce3e3d0b6d9673c19ce0dbf0ba987e8c16260a2336075a6fe15de0db93b5f82f6c2dce41bf8ba987d4c3fc60c1314a285a7aed7f0d4904bd82bec17f60e070fc382d9cd1da0969060a8d28c1b9243cf04ea90fbc41994cbf84d385b9cc91154bf8bee8334cd70623c129f18eedc60b24c9f0f2d8356c2d3e0aef050582c2c2fca1fcb0f4d85c6c3d7216b93bfc9310c10de0a1f06b28275463064eb505c385e1c3f0e59cf0b6d8276c17b61ec70be385b9c1c260dcd06a98b9843ea67e3f84c982ff494c16e3f857a82d34f47d763f844192bbcbfaa169aa31fdd27cd9b97a3f85e69efbcf4be483f0beb82fdc109e0d4335c1825b412fe0ae12ce78c7b492060bdb068385a1c2dce5c26a41fd6f9c91be0b373fef8350ca9317fdf86a19537c171e080106a48345417ba08d311e08d58c1b6a0df5236f82f6c43825fcf069a82cd43e7a0a81051c977bc172a1715054a87f14dfca7bcf043199c84fbee083304cd837241446090b064e8216c3eb632a0a36fc20041a2a0bdd2fe7834d4166a1f3d05408340c14722a132ef782c4c172a4aeeaa6fd673c92060bdb068385a1c2dce731ea46fc20041a920d15057098d7c11620cb105588380412021f4906648350c184a6b8321398215460b23b7706c458d7e1a860d1506129d4bc47824d5f982c8796c14161fcb06b59e57e2d7246170f5c5a57e1a2a0bdd0b7987bcc60b26b430f2d8256c1416090b0f4d87baca7ee4544a32fc2194a7a17a5f86309a97ab4bf69552baa5a97e3da25be7374f9317c109e0d4335c1825b4d3ee097ea62fc200418020d1505ee8350cd706619f059b88f04bf9e356328cf85cb41b6a0df5071a834d4166a1f3d05408340c12420a393cea87f049b3e5def05ca87f1495de088f058988ff29b3f17dd067382b9c2db609db0f6385a9c2f8e0dcd35f7825f2a33f69f705c75867e1a2a096d34fb833dc822d6e9fa48182f6c1bb60d070b438271c3f8e09a70b739287ccc3e631f059b8350ce63e0dcd344f82e3a993f4f933a4fcc1643cb60d5b050582c2c3f967fdcb44fcd58c47820db510868200418020bdd0bee97f3c1a6a0b350f9e82a041a06092104be85d043f8276eab98fdac24c23e0c8eb18fc25b41a860d1511e09d47c19ee561eba8fc20041a920d153b0f822c419620ab107008240419927b76b08fc5f742f267121276683224dfde608abb0fc3454ac3f0c252f0b5987e17ee084f04b68350cb84e097ea50fc350cd705721f8b2b87b3c18be46850f2f82d34f7de0a8f279b9ae0c12da0d5f2df79240c17b616e7358487c7c2fba6d490bc98bc1cdfdf1e830ff18384c69da3f31040a9f582f7df0989246756fbed3ee0d5eb5f7c304c1a594bef841982be418e630acb1f7c248ca8e143ef868a82994f25d5defaa4d85ae2dbdf0d4d2dc5537be131e0bdd3277824f42e5e08bf05ff83454842a1fbf05a687c14919d41ef8fa69383c45aa0d1b0b8d8226c14160b0b04458262c1a961f0b38aa52bbe11060863186882a6ac5df08010640943baf9df1f7136d7573be3fce5088b677c5eecc21e627aba77c9e9c4f6e7a86b277c2004c1de0c8106cc8373c195e42152877da73c2f9d60ef84008345417ba6b2f25b78375417aa17d50fea82f3c842a1fdf0ba6974ba96df0d4d2cb75cdbe180217dd3cb78216418b20a590b2c87e043d7a17bd1da18e6f47805796f985b8d2dab2df496f054b9b4ba92df0c010bee94ebc16820859062c82964116e1f810629834543e0a0cd305e6824349f5e082f3a3785b34beda3e3d19cd8a0f43e6632bd1afe5d1be3f9e0d4311e08e6346ac65fcf06da884341c6a406f2cc987d3a80df0d150fe28b15cb15e5b92a7d7c7ffc2e5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec114e08c2044112dec11868a8234c19a6e7e10fc189edc2d4e09a70b6d82f6c19761727067385f9c13320d310542827741bba0c8506cb821742f2e2f9946709e03c866a476d182c87f2c141608db2a2782c542cca08330639825cc3e660b131c2d79f87f7c26b0905ed8266593c1fbe18669b37842d4e1ea704d385b6c13b60bdb0ba385c9c19ce0d470bf385d4c3ea65e950ff1833743e66082d0b49833d43fe9cde184cc8ac352bc2750305edb27832bc317dd0609825f593c20bdb1429942242d260b831295820b43fe9c9e18b5d834c4150a0c8506a68365c2f2e42557180a07871902dd01182c6fb8619a61fff73708202c2fe60df3046f87ccc2fce0bdb06ed9b593cdc30b490669a938569c209894a7083694174a0c2936b28278413320adb0f6d8e94c2db609db05c3836ec13f60a87292c83214113e0b930bc985ce46f718ce1868a82155b701b4e1ca70820442d1d94e18b66826644ceda4e18fff8237df1c184e1c7d08267bf1c3e8e136b26e3861bb633f97ad066386134ecda0f470c7ffc1bb60bdb0bf39625561c3f5a104cf743861a9a3fed11e097f3c1b360b0b061595d0cd1861fff43b087b543caa0b552a5a93ad412f60bdb04d3a6e849e86091ec3b0c300416921fff04d1824341a9a3fed11e097f3cbbde549b366e9d38c13361fd90f5c93d0c2dde0a6f04858267c3cb2091f0bf28272c1aca72b52261962542fe60df306f382f9c2fce1fe70b6d8276c17b60c3b0bfd8299c140e0a8706b38376c1af68e610b9482144146262a7066887c8c2e820d7d0fa087b631cc30c0104d182b441a0a0a31055187e44e89a3e34c330c5eec10f616db05ed8379c3f0e6cb4d530c7ffdc8c2094d11e0820442d323fed2fe78366c16160c2b0f9293e4ce9c64f430b77963cc14de099f048f85f9451020d6553d07918760c21fff3c7987ffc10220d4d11e093e4ce9c645590b77963ccc6320a6ed830c2354c30e097b05ed8376c46ee410ec030d6254fd29ffa18fff85efc18a65d4ecfd0c5f742dce2a1332c485d4b1f43237774d08376c12aa17550b6aa9e8617b6534ee3d0c5f7419a616a706f399253b7434155188766e862e4a75036a808a14b974375032e778a14be7430bdd04698314d45420b3d0b9e8598c3cc6096306b182f4c146e0c0f071eb5a839b43750314db8a14beb4317dd066982b6c10763a530b6d830ec1726099306738369d0342097cf4d0c334c46ee345f056d8376c74a616db05ed8264c19ce17e740d0cef6c3e65fea1856d8376c10763a530b6d82f6c18760ce70bf38369c8911d6a1a342831fc2e9a0d432b96aea85f5437bef05276ea861a2a0c250570825b416fe59cf18f69240c17b60d070b4385b9cf38da2a1840082f75094298a106ea82f542faa1fd505ab825dc179e085f0b9f834543e0a46850fefb12862e9a7f14c250c3664159e0dcf234298bbb314321117450c30042fba721f4a60820d4186a0a350f3e85d5c1aee08bf06c0821042d7a0bbd06a6bb304d706982110e088f047d22d22104b68ea44147e35632d1797f3d94429d210677b9484153e0b4904d185e4d1c420bdb045d82d9c1a2e16d10b5187f9417d20cf339b267486153e1793471082f6c12f60afb0fc38229c2fce4ff6f290c352416920d15054f85e4d1c420bdb04bd82bec114e17e735fb85ca4d2be711b0f9482674525a2991042e837244c661e9b0f7285d4411660a0b32d3638861a2a1fc7051385b9c10da405906a982fc4191264cf0709838b4183e17b10412836239443490305ed87f1c144e742ee910c3454b45e5fcf379895b4492060c610612977bca9360bdb264f87f649e8616870fe3833bc153e0c1f0bf28384cb9fe0d2d0bd89973c71e1982184c795cbc15eac82184d1a57044782a7c1063087d0c2f4e1fa7063385b6c13b61fdb0b3d85f1c18f635633cfb834543f8a0c1f054f901ac15e24734d3e0c345413469cc106778e634993e1f430fe285e9c10ce0c67060f82a7c2db60bdb0fed8379c3f0e0c7b0f73825243c9217711cf87b70610020bdd069a82cd43e7a0a81071c9d8fb2b8323c11cc6a2b0419a6cec151a085d4c2db60ae70b738279c2cf6090706438379c13b60bdb061d85f1c3f0e0a7b393087ccc153e406b040a8f8cc8e69cec1854f8345419a6099325179c9843e660de70b6d8339c3ea60e13060f87f14993e35632fe7901bb15830d154e60833bc993e1fc5060f82a7c1c260af11809834b413264a2ece60c7be49bddecc18fc1b530492060bdb046387fd4c095d4c186a19bcc329830c010beeab20410b20c59052c85964152e08b70b97826043f021ebd0bdeb0904129afd410417b0d0410020bdd066985b343f9e5fcf11e0836d46ac6398d06fa834d4166a1f3d0540828e4ec7e0b130667a8d042db60c8706f387b15f70245d50b7287ccc169e08b305a88e473468309a364a070d061a8683418b6687f3bfa8316cd4f20825743d26f14106678268df7020815064382a1c2d0e16db04ed82f6c170e172705f382bec16ce0d1727fb8e6ab928317a7067389e6be283167b0f3d85b6c13b6172706738351c184e16dd06a987f34834d9e41866785e4c19a609a30566b19042ea60d530ff187ccc568a0de6e320c334c19ce0ae70b7385b6c13b60bdb06438379c1c8e17c739b2837143e661eb504d69c9838483490305ed8376c10f608870b4382d1c10ce08e70b73a5a041312f0410fe78334c13460d430fa19ae0c2ea61f5304b6820bcfa120de721059911be0830b49068a830954f0230590f2d8356c14160b0b0fe58342c2e3622d531b682d3c199e17e563c085b141bd21ee93eca69e079d028780e3c0c5f947a09878186a6bce03f7030993040a87b13b7030d150b4a8fa441c327909116a8b753e7030cd368c087e0c45aa17530fa98346c2e361f1b04718282c1616170b04d5831ac1a961eab1f48aa604169e283d2e848379cc1aa16db0bf285c9c10a6502f06ee6a6061a2a0e130fa78d674162a465ee8c0d737447820b4f2a4d9d38cbf9e4f4304a787d3c199e) (ReplayFast.packedGroup 6 0x95f06a6834543ffe96710579827cc192a1e9505ca8215460b21e5b04ad8356c16b60a0b048582c2c2e160c4b0fe585cac3fd61e9b06558342c2e360b2b116a826642d9a69c54d089fa5417b67ea50fc382754150a0c8505d787dbc179a42550576645c617b608a704ee8377410ba171d2a216f9c610020d49068a823041b220a8106e48a39c2e421ee50402659c61a2a080b513883094133216cd2bca8eedcd38a9a113f4a82f6c3f0e09d5054282ebc124674713a71689c62d1e1e990f92834542d9a0811351a9fa54150a0c8505ed95e54175e1f6f04538248c13ba085d32838207c3f8a1fa504ac82004e8e24c9f37f28b8c4f9da5bf6e838fa2c58762094d0b66bbec380e370954038d5595ff6317bb053d8264c1726fa10f7d8c26650f6222d571d88202c1a3617c579d08282c150a1e9b3e5b61ec61a2aebb10be285c541016516cf5d8fcec41b1e0c533067a2f43e76309992bca8eedd9b62e3b184a18202d17a1c3b1868ab86c523620c2504cca16c418c2f9b166d8f56c418a6080b3a9ea6283ab630a850642821bc15de8ce16668616c76a02f9b184a188b5410160d1b050587a6cea7ae8a10542821bc1246d8b0c8d8c2665c161e1b184cca42c41b1e0c53040587c9531420a85043792a8418c27ec91b7a87e0c1a9a596d2c769a90b4d630c010bee87ffc106a0c350b2f824fc167e0d81041fba2c50562098f0f4c9bcc4ae5e08110b6a8912305630d1506128266418a6080b7a58833bc190a8cb1cc58ba283e96398b14c5082a143f5ee4b184919010c45aa0d1b050587a6db1630d4d0fd1662c61a4a0a9ef458c345413e6df30e458c2d2419a6091d068e9c03ba163355d0b8d642c62d9ae0b1ba619b5941bb60bdb0bf38a005b741df31868a82bcc192a1e9505ca8c1643cb6095b06ad82d6c1416090b058585c2c15161fcb04d5835ac3d360cab0b4d8342c2d56171b0595a4cc62fba0cd34718821f43d8609c305e188b541a9a8ed1043f826642d9a993106309b59443aa1eb90b5c8376c13dea83105ed83214e4b19931ef188eedcc6da4f430f5c85ae413de0b9f068f9952550620c850bf2879bc456e3a2cef18c313c3e4a2dc305429dfe43cdd8e318bee8334d28620a7d0bb187d8c133292310b2788b54776e636d27a185ae417de1f9f32a487f648baa5e991491648c63e4a292306738279c2db60c3b056d859ec14f67ec923859c2542d9a171f053f88b5458ad9431916aa20c4776e636d27a187ae42d7265495418ba0c669eac6d0d418c2004a08e0bdcc418c200417ba9fd104cc8e63458ae1eb90b5c88754ca92a2a128238d3d33fa3099919e1a8a84190ad7d17de88253567a1d7d1860085f74106a0c3506c095cbc131dfbd186a6aaf4534226f696e808e3d357a30aef3b028875317a3094d3798acf462d9ac310e9e8c30042fba1fff05a08216418b20a590b2c87a5c156e09cf0517824bc3e5e16af0fc087af42f7a99d10536ae744103a6c350fe76e7461a86081d0fe76674753a2c3417b686a7461a2af6d104a6a0d0418a6080b04cc88f04731aec810be2830943f8aa2a1058787d3c1aaa0c31328363b46731a795efb68f5b441a4a0cceeb68c202c18a686d10582b1b461332a2a0c368c345559a21fcf06a1a4b44184a0b0f0f4c8b8258ea208870b43a4a0325a30999612082a14190a094f05a782d35b9a334a114aa8e634c0a9acd1857aba34399a3433517cc9e03c8eda1fcb182c8282c1746092b06118388ca89e79b510c88c5b3d1a309996120859541aaa0a8506428253c169e092343a8a3d44161e7ffd06a6b740460b21fa30f4d8ca34b1f98f51868a830941a9a3f554670a2d442dcec75185edb6e830ea30d15063082044161e0c2546708353503c24254c5a8d09543f0622d50fa98346c2e361f1b04718282c1616170b04d5831ac1a960d5b0f558c1655301f551977a8c5836aa30d25043b755461802373305a47954618020b490f58826c48e6a1736dca8f054412ae167705678217c3cbe0999359eac546b7de4f3720d6825b4f7de0a8ee0a8d8bbcb7ce0801068a82f75452217c506ca82e54152ada5105ea85f543faa1f5704bb82ddc2e7e0abf04cc9fc53b4a30d154548b49443e6217170fbb82664184a7c76e928c30052f220c41041b82b5d04a30801068a87ffc184a1fc506a197ad4112e08572fe78845c478235631ff68e6343d36099b05058242c18b60c8b0fadb81442e5a70a1047682ed4ebee16f53e877814610020bdd0b6b836d4421a0e35069a82cd415e21f3d05408340c14724d9f352c9d8fb2f230bdd0469b0e44198616c30ffb820f4147a225504cc87a6c1336f3a105058242c150a25750f9591ed42cddc391868a830941332bd91ace7a364411eee5012cb682a14aae18d9186a18300416923ba31ab188704731a91910f58826c417621737057b91cd41b6a1fbb10868276c1c6a17c7069664647e7420c852fe79ef3c7fda6fe50f4d8266c1416090b0495822ac18b61f4b042d87d6cf7de1f0f28cf90db41b6a472f1086834d4166aedc119e882d4457458a91868a824dc1c1e0c7f04cc83095f541a29185eeb5244167a09370707831fc13326ccd2ce782dfca94e41ad04b6bea83a923080105eeb424417aa17d50fea87d5c12ee0b770b9f87f7c13327f150f9287a3c15c270e4e848c2f7411a6eb11066182b0c106e0bf70ffb87efc13320d43353d87a6c13360d9b05058242c16160c0b0575830ac731a1eb92161a8a84ad462574f588f0c441a86b2810f9885c5c835a09993e3b82b845026619ee188c23dc15ae1f7704cca14443e4aa2a10b2a830c4150a0c85043782bbc1246dd01182c9d1c4e1b9851186c7a3845222223c12fe78eedca936463f27a182bbcca920c8551506444645aa171b05858356c60b2169f0692a8a84150a0c850437a320415dd8e119f4892f44dba9b61193ff82b6bac23b8e105c98264ce12a17bb053dbe8462db60c3b04f3b1e8334230c617508c300416921fff5f7085c443e220d290b4b87d5c17ae0b8104148202c2d9a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99954d488b54dbde85a90b8ba98a30b530c0105a4a38c42e2263c5697885cc35353080105ee82f543faa1f5706a694e9323531f31058b832dc16ee0999116ab3aa41a4a17250f9297d0c2e6dcea9cae489034c6da3bb706db87ae42d724f43043baa0c42f6e17e51d1687adb35530ad50faaa72a585521f31058b82ddd2b9222d531b6832141b6dc2a9860082d24bf0e17110f88a0f233953080105ee82e643f3252f906d1879e46319d4a98fff8375c17ae09f706fb838bde791f8a9f914884459151d8a986698229c2fce40bd18b0722a618020b49605485c443e220d2931e2b4bc41261c0a98fffae8a5de5209f706fb838bd1791ef29860082d2582521f310714832dc16ee1e810bc085f243f92090d04cc834541016cb290be2830952b91cb29daa89fa552b922b0d1206b4bc417b60b3b045d8381c114e17e718b0827742fba0cd30b9882cc414a216d106a695e54776e1e9d0f998285412ba1f7304ea85de41c0a1fd92ef787e0c65e20a0d067385e0c2db60947067a704a61a2ac62904ccbd8a59c52094305129fd8ca5f1ce2984059f1e54541f629cb148202cb34af3a0cb14f0ec41016a6299409bce838c530a770b678297d49e1ba298fff82c5c3cae0dd704cc8202ca152f3a0f914c20041a921fff058282b542daa1f5572148384416221e5706eb88634fd2a0bdb18b08248c1a9a171d1aed87e8bc8530c0105a4b00a414520e290f4085e042f921fc93f4ab4bc417b60b3b045d83214150a090d0528891c380530801068a82f743ffe8dc975e483204173217990fcc85a5c2d9e0e2f137b8343c184a0d4d18c6900d4190a0d4f3d67a3203d7931fff59e482f5d179308df79e4c34fd7811b3c9860082d25fb9217110f88834a50793d2f107187f72610020bdd527882f542faa1fd5052f9ffdb1b931fff0b8b829dc975a09f6cae4c2d243ffe0e2906fb88a34bc4df9c98fff82535d39216cd06fb7a7263ffe0c5378e485b3417adf1c98fffa47242d9a08dec8e4c5b343ffe16ff04ff8375c13ee0e2f0faf834fc996a1fff0f68833344222e7890fc785a65499216d5054283215d2920a6f0b7795e541246dd01182c87e8c3d36099b06cd82e6c1416090b058585c2c3c9608ab0b758346c15d60c2b0b65859ac45aa53837da4a53261a2a1fc534216932616921fff60249d3bc3cfee94938ac82f6c2d7617e763a48c1643cb60b5b0bad8282c2e16088b0b9582cac169628d70b94825a47182dd01066987ffc2dde0db9060a90fbdfa920a6ee3a4c7ffd3692fb49848f95595ac22099ecda4c2d241a2a1fff06c287f153a9216e5146b85ca4133e0e091ac5bfec43c91fd49997691fd41ae62f1ecea4c7ffd1a9222d55870a11231a930b49068a887047fda28d705cd85ca42e1609690b358e30410cab149062a7a52612f60d7b05ed830ec134ecba0d8a4c30041692715905ed85aedcc9227b7146b85a9c1b4e17290b6d830ec2f76083b04a48792414121ee938d779927fd420d4905a482f7411a61fff422488b547fdaaa61146b87a6c13360b9b0b948282c1216170b04b48796c11b61e6b057587d6c2d960d19682482aa410660a23265e954bcc1da16b3067e87cd3089308d3068d82c6c2e360a0b048582c2c3d360cdb06ad9e6c5a0930c5d04b982c4c56a623d2e024c7ffc12aa17552c4aa1984a69e1fe704a48792417b60c3b06ed835edaaa2099ef3c4c3454af2a0c251ddba4e243ffe1ed50f2a82d5415aa54b5275a825ec17b698e104cf64e263ffed609687087e0c45aa0e4306218346c1636171b0f8d8282c12160b0b0b858312c2e5609ab063587fac3d361f9b056585fac14b60d4b06958356c3d560deb1f48a8624150a40950537686263ffeb70904aa85d542fe6589506f382f9c2fce16db04ed82f6c2e0e0bc707138339c150e0d0704e3af224133e1fff554498fbc14ddaa89c144837341c260b5314a282764196a08c50516827c43f3982898bc98384c16a5bc898fff8247c3d0a45cf04cfa3c2549121e7f0fb685e4c2ce265cf04e26922610020d49068a8234cd01e09cd5f8482c5581120ad3044991e1c3ed22da1052e87ab414e23b32e044c234c106609e31d2e6fc261a920d15062a97d3c10ca31e906c463c261a2add0904696dc27b6120cbb0b5d85b6c17b616a706f38a14ca1127502ed84c345411a61fff4a848247c812a099f0537ad42417b6097b057d87e1c2fce8d090b77b74263f460a230419827948cbe0c54c684c5f94ac9a09d4da84ca14c841e7502ca84c7ffc133e0b490fff91e5417b6097b05fd8201c3f0e81090f7c85ee519021fa3053785f0c1aca0af916409130b02131fff06dc85bbc2fca3a712261828c42f4a0d65044889c3414ddd6098fff82bcc60b21e5b06ad8282c16161fcb0f4d85c6c45aa636d2ef793d0c3d7216ef2c928267c123e77f90bf29130c1aca0a6ede04c7ffddfe2ebf105798c1643cb60d5b050582c2c3f960d0b0b8d88b5530121f25069285c94be861f8ecc04c7ffcfd2a9cf1697882f6c12f654b5400487e3cc6da16ef06428d0b300131fff4178832141a9add010b777bfc61a2a1fff0be2830943f8a1f8f04cf8247d39e2169926a78a204b12a0bdb04bda01c4b41debf18fff907bd33e21f8f0fff9d2d539e2d2f162f89043c2e620b3106a695e54776e87610fc191bcc2e8e0cc70b6d87f6c2d4e0de70f7396254c911c5f18fff82a14190a0a6f725885bbb33e31fff04c485a643e4a9cf1417885b54150a0c853f4a829bc2dde0bdb0491825ec1a9a57950fd187a6c13360d9b05cd8282c12160b0b0b858792c115616eb068d82bac185616cb0b3588b54a706099f3421b01c4123dd2f1865d85aec2db60bdb06f3a018305e361d52c2796254d9de3fccce78c2b6c1bb6083b0b6d82f6c18761747067385f9c1b4e760ed278fddc4177e9f710b66b22c42e4e08a7065385b6c17b61fdb056d85a9c118e1ebb04cca83c610167e9513db87d542e6246f3059867dc62d9ac8b10b9385b6c15b66d64fbb8c2d2419a6d07104d283694174a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f98f81ceff652072579377d8640e62c9e3fed2fe788f041b362eb149186ff673fb2efd9053f67f67df62efd98570a72035fb3080106a483454110208b10658835dc141e1f7776ac8202c7fda5a2f05369f1dc13360ae106c48242cc33e169506d5ae5442e4a08e31d4e82edb07b30a5f5d8c7f76615ea081d4df477766179ed3d0ceecc8f052831edd98fff837dc11be1f8f0f928387509c1d5d9868a83094996a9be8d2ecc29b537d1c5d9857a9a73b0bb317dd04058207563b20a7d14918593d3cd20ce7124088ddb63b3d1995d8c747663ffea6d9057aa5b65fdb26c3506fb7fb663ffe9ed9361a827db3db31fff69e89b0d43dfe0dff046f82cfc2efeffa0cb6cc7ffcd86a0dd6d36cc7ffdc5b20b17054b8795c2eae1ed706eb87f5c1c6e0cd72dc58202c103a094d674c78b6618020b490fffa5d65a7a293594a6c8350412520df70407820753cd256d5040885cdb29b31fff7c6c82cfc197e09bf68cc7e36619a61fff786c82ccc3dfe081d2b6a83535c631f0d9866987ffd5eb2093306ff8202c103a9e6938ea8593c3e4a23775b088a48b5eb3eb595d8c9c755eeb31fff65ac87c943f1d97598fff87cc414ee16f704fb85fdc141e1f77040e9f33bd6b31fff5d8c85dfb96b31fff4df4aefa4103a1f8ee9ace9ac549e193598fff85efc107e087f05df823dc14fe9d58eeacc30dd5ab19d5984f6bddc3dab341ad0fbb6b56618021fff0520839041422171704ab82f5c106e0937069bba56414da6c350f7682b5bd2b30d150f82b0564129a0b4d056ba49a5e8320d150612a704382b30d1511e0ada6418a6080b572c8ea44ac3dae59844b87c941a2a398d7d2c82e5460b21e5b050587f2c1ad68ed0fd2cfb2041a2a0a950fe28215c1c268250e52ce49641332398d3b0f92a1c2d1d9259868ab7cc410163563108ba716475220c253dc96716613327bef2a228345417ba1fff7450bbe642caa21751c7a83654152a1fc514aa9a90c191e088f0f4d8282c15360bcd0709823b57b22310f05eda7e845cc20b1306be87cf418722c70f7ccce634993e74e3741863e6618020d150bee820d4186a0a35046b85ddc2cbe093f04df85af4177ae8b10405826646ac6398d69748263c3e4ac8210542832143f5e0cef6e688a5543f8a0a9f060fb166418624f2f051f836d4421a30130589bb7038b33310f070982bc417b61fc7069666667233208d706bb85ddc197e09bf58ccc20fda3331eed5358646676d321f310b8b829dc2dee17f7050787ddc3dda080b0b66b3a6613325f86c74cc7c95d3421fb6db4cc2d25923294990714824a4101e090f047baaa642e6e9a99860e820453cd1aa9984cc85b34103a0d154f3483184184a4c9f3a71836dc69ea1eb70405ad544481a08770bf2827541aca17b71a9697f3c9e859499868a85f7419a6080b6f8c87b0c13860bc3059985ccc186e087f040eb8c64133216cd7f8cbb7a4190a09ef0612a9463fe330d150612b1463be330b49068ab1c6416520d37056bb3464103a9e69063083094c78aea10e38cf6c6415fefb1985dfaec66103aa4f0ed8cc27b581d2d0715474829fd16336d65056d85b6c19ce41f3149178c6781d29d19062787a64102216cd6f34b7da33a33d0714f34820442c9dcd1985a482ca4186e0d37044b830741022e668d28cceedc993dc51986309b5941bb60bdb264f9d38c13de34f5392c724661a2a0af30f4a82e5460b21e5b06ad82d6c14160b0b0b8587f2c2e561e9b0b8d82cac1692e21904948203c121e08f7040ea79a418c209995aa89327c3d7216b927a1836dc10eea8313e9285edda43317e5326187adbc433bc19056bad06414da49d5167c6f0661692081d5a0c82ca4186e0d374f34bd066c78a9a10da0cf03a5c1d2e8b0ca0cc34543ffe1eff06ff82f5c13ee0df704978237c167e177f75f482e5460b21e5b06ad8282c16161fcb06b585c6dcfd297e9057aadfa418c249d527a1829b4ca92a4e0dbf4e23a414da49d4cbf4c7ffdf7d1e7e98fff87e3c3e4abbe97df4e3b442f7dbbe9857a8387537d39a114f347afa63ffeffa1057aaf7a41a2afde9063083094996aea110536925d410c5fde985f6b93a37bd31f8f0bf682045c9d1ede9868a8202c53020bdb06128eedc1bb64f933a71827bc3cde386d065d85b6c180e0b9f0bf2838143fb25deec4f4c2d2419a6d6e9048e8347415fea4f1040585b74114e0bdb1cc69ee4dddd30d15061287f142f1e0e1f144087a7badd317dd0669aa3a415ea0c5327dcab3a525d2080b4a6082d8c2ec60a332ec38593c7522d2e99dca92a8b25d30b49066982694174a17df04059673c16be096d218385a3b59d30d154c748202cd46a398d0b47830949545e4e98fff87bfc1bfe08df0bbfbfe8415ea88e8cc74d1c2c1016f3a0d474e93c53cd20a7ec474c7ffc3dfe0dff0bbfb99a42f7de0e9847f82bfd49e1c0e98fff8237c3dbe17df631477da6189e9f69abca979142daa0c850542827bc3cde09233a38834547eda6a4314aa93c0c3d36099b06cd8282c12160b0b0495822ac2dd61e5b0f9582bac1856a9690b8a82a543f8a0d1f05cf8a20417b608bb0b5d8229c13ba08017cb482de43e720d59182082013f2d308010448826441c6234113fa76a5a6993ebe7170b4a53241a3e0b9f48b88a203c2d30801068a822542d2a0b79045c993f3bcd30d2505cf679a619a61fff7334834cc1a6e090f06ff85b341332470af334c7ffdf392aa6904528255c2cee1f5f04059acf568d1aa698fffa49a4126e0e0f05efa46c413fd926985ee8234c3ffe8069066182b0c106e1ff70b6f85bfc1016440f06a6b51a568d3c7513f4a751a63eaa338105ed8376c118e09a750789c3544f6e1ebb04da838343fb60e3506538377413ba171d042e85a3445020c4cc034c34543ffef8a90579827cc192a1e9505ca87e5460b21e5b04ad8356c16b60a0b048582c2c2e160a8b0fe585cac13560ceb0f4d832ac2d360d0b0b5585c6c1656dda90f2b8355c3ceec629046f776a7a9529aa948d4ad6a42d2e09993e3c9f2a36b53) (ReplayFast.packedGroup 6 0x5446e322e6a643f7d8645e52287efc1016081d4f348266485865fdce522c314c1016099905a68350c15c217a320d687a6c13360d9b05368282c12160b0b0f95830ac858672c374506d117f08a0a77052f8597d330a0d4341ec8257bf08bc045057aa4115408a080105ee8375417aa17d50fea8350dbb099045840082205408b0d434cc27011610020d4979c28220411620cb106bb87ddd330ae785059b830753cd2080b474c79e161a2a0c25116a8346c1016081d0505a79a418960c6106c4820651c09f385e9c2837556331d385f1c287f7d3ab1e385e1c2aec63470bd0b1116a70e161016081d4f349669529c1dd858fef8314c10160d150f6882665b30a1e8f061282b857d7230590f2d8282c1ad60b4d06fa766163e4ac4a0ccc2e26159309e9858f92ba684119dc9858f68b8613130b0c0105a483104165216976eac7861618020b49068a87ffdec0a0af304f9832543d2a0b95042a8c1643cb6095b06ad82d6c1416090b058585c2c15160c4b0fe5826ac1ad61e9b065585a6c1a1616ab0b8d82cade10a0d410f98824a4162e0cb706fb8203c121e09996a42829b4103a41ad49ac75217460a08f77334831849e8621d50b5c87ae42f6e6549043b836dd50620c85690c7c217860a0af534e7906b414dad30504ccbbc13010b0cd3059985ccc3fae17f76f987bc179e0a6fd52dc573c1619a6e7054382824cc1a660a0f6f9879c161aee165f049fa4cc30e0b080106a4a8c1411620cb10b7bbcc1413120b4d3e3b7cc16166e395506c474c163ffe0dd704fba8c16169a8ed0e182c7ffdca0a1eff06ff8375c13ee0e2f059f85dfc2f7ef7594a82829b55eb19505b461a6fa3ca0b0999297ca24143cae17570f6b87f5c1c6e3ad1066b820759d3189058beeb841410fa17f75e0c821fbc20bbe05408287bb526b18105da0c826fda6b1be05853b835dc2dee0a0f0fbb820751c0b16cd2fc37d81610020d150fffb90143e021f31053b835dc2dee09f70bfb8283c133292050fbb85b353532cbb9061282cdb240b0d15057a8314c835abeb905368202c2f8a94c10b2a830943f8a0b370fdb82edcc29e491b3f7d7901618020b490fffa77e41a821eb104d8836c417620e29049482c5c196e0df704078243c133281b9361a829b410169bf90b9bb95443e4a17bb0fdd829ec2db609db061d8321c2d4e17c704f3821dc2fba2f873b75825f337f30d1504b682bdc184a93f904a688f046ac6798ec9fcc5f75b1520bdb0fe38289c134e16e75aa89c89b3bf317dd066987ffdc5f21fbd043e82ccc2e661fd70597832f4137a1eff04ccb47e410fe16cd65dc85f14103a0d150612a86e4189dd1f9857a9b0d414da080b6f34834555df20c250570b2ee4129a4aa2d77cc313d25f2cbb9068a8268c3f8a0d1f657c85b6c15b6167b3f649c254e5e60c7b0fed8319d65f1caf984d185e9c19ceb2f98fa18384c3ea592f984a69efbbc5f30b49066987ffd16f2091d068e82c743dae0c2f049f85dfc15fe099965bc9b0d414da080b0b6e85c9c3e4e08a7065385b6c13b60bdb0fed82b6c104e16a70be3821ec3d769f7963bcbbde42f1e094d3f64bbba4af259f79869287a7bdef3c7790bc782d34fd921e4904a4bbba46f9a7c8b0542831bb8ef317dd04b6859fcd6125c4704be8304c17fa0a2ce5bcfad64177d8b79868a87ffd44f2cbb90be2a75e41b9e0e2f62ec85f3d35320c250687675e61a2afa7904ccb95e42eae4955066ba6a64184a1f16f2bce99e526b20c534f6c829b532f20b4d441c665e616920d150669b39e4134a0ba50bef8202c184a1fc50b478227c103ede793f649941bbcf3714f05af859b42e9a6286e73cc34541016e67923858a48d10f20ce6f33cc3535d471a679857a83454184a85d8fd3cc7ffc1bfe0dd7046f82cfdff420af5068a87ffd24f20e1d3d07649e711d2d5d976ec689e6129a5b8b75dc85f1577729dd904cc85b35f7720c534f6c829b51072e4790befba8e3c8f3080b068a85f7419a690790618a8a842ec60abd06dea8d0510f316db061282b6cfd92164ec83cc345500f20c250b27ba8e300f317dd06698d58c478289e93df785954190a17630fb182af41b7aa3410b6d87e7c3df60c8726077eee647829998dddcc7ffc1c5ec5d955dc7aee618a6beb8d5dcc5b342f9dcbb9c9dca0ee43e6e16cf0597a76e32773080106808795c3fae9db8c1dcfb6e41aee165f065fa76e618a692b8f6dcf36e42feefd38e6dcc5f7419a61fff0629afae43d8609c305e185ccc3dfe099940dca26e418c24de306279fa2cfd9189b9e95c8313c3e4a2dc30542bcae43cdda1b98408b06e61a9a9f68c0dcc35344782b698df5cf84e5fa72ceb906cc82a5dbbb1ceb98fffa4ae43cae16cf052f8597c11be17df68ec826658672080b0536acae43e4a6a35054282ebde5730b4d3e456cae62d1ed2b985709378b25731fff415c837fc1baeb238c15cc266549720dd50bab8373c137ed1d9619c8202c14da0b4d3e4587ebc150a8cb0d25cc5f7419a6df390bb1838dc195e16bf055e836f5a3b2080b053691c2c18c28b19053fafce43e4a7ec91240a8d037e734de30b2777ce610029739058085c04b716d1d90405829b4bf0e6fd4cb9cc200417baf33905ea85f543faa080b04f6b2ce43fbe59a54df472ce615ea0b4d7c1c7cce7267262ef3bc9b0ce326730af5619ca8ce6f8f2fdd8e19cf4d6414dad1d8fe9cc20041a921fff0f80822042d9208b7053b835dc13ee0a0f68ec8266410160a6d5c9c97e1c91e5b93991e0a666415ea752f06309f1dc12da0cf7244582f6c5026751ef09cc20043ffe094d2dc5a38e43e0208b7053b827dc133216cd57ec638e76c720d996eec6d8e63ffeaa390b678297c2cbe08df0befb47642d9a0a6d04afba8e64782ca58d51ce28e41332fc38c51cc7ffc1bfeb2398717834fc167effa168ec82bd4996aa5d8fe1cc5b34c5deac3968ec933943fbdac39840082f7414dae83906ea82f542faa1fd50b5f87f7c1016f839bf8a87c943d1e0ae139c57a0e61016f039041fa20e64782))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1fff70d287d5c16ee0bcf071f834fc3e7e16bf0f82b8513c34be4a5066ab52956aa263c54652932d5bcd20d155b52bda94137ed2a4fb52e5a952549b6a5868a85f7da54996a5868a85f7419a60af54f349b59415b616db0673b329416c6176305ff9fbcc3e0a9984e952c7c15618992a5868abf2943f7e0a7f0f82bce13f94b0d15765282ffc3e0abcc4f652c34543e0aa044e652c844561898ca5868a823fc3e0ae2c4ea52c3455294b1f0557927929642220bdd046987ffd5e4ab0a578528230c198616c3041b87fdd1e49f0a5e852a6613614b08ff7162742963ffea0a57f92837db414b1fff5f9287bfdfe4b080b77926fc963ffeef250405a9c93de4b0c5367926bc962e5ed3d0e792c35350e498f258b6f822fc17fe083d051ea19142dfda72586ff82cfd758987258bee8334c3ffee7c5043e8230c16661733061b8203c137a0e330f7fa0215330a1f8351c2b74941a86087eee92c345415ea0c2505a48390c188622d5068d82c6c2e361f1b044d8282c12160b0b0b858222c133216cd0625826ac18d61feb0f4d87e6c159617eb052d8352c1ab61eab06f587c2c776ea82506bf9697c901eec2505ed82cec2d76097b04538377413ba099d0b9482fa5384a0d1f070987d4c19ce1ee70b6d87f6c15b6094706639b594bde62981071882a1414a19c25c784a9223d84b080106008376c118e16e736b287d4c1c1a08e3070982ad41a3e1741150e8248415022bfb2c116a097e04a17530bc982e7be04b0ce70b7387b9c2db60bdb0fed82b6c2e7609270b5d8229c198e6d6504ee8283453020d5d30f9832146ae22470f3e2c5f75c58ae3c5053e834dc121e0bff1491a661419ce16db056da4f1415ea6d654f3464f161a860a7ef1e2c300416921fff73628350413620db105d8838a41bee1ff70bc087f25330a1f8306a1823dc2d9a0999043bbc71417b616870b739d40c50a62f8704c99c653e38b0b27045385f9c13baf551067385b6c3df60c870413adb142f262a4306e2827141aea17e50b9c6db163eba32d704c982713cd8b1fff656285bfc167e99855d62c350c1a2a1fff0bdf8309537d1cac58600a13141c82ad5906a18ee55c989e2c58fff8275c3dee177f057fa1313798b0bdd046987ffc198616c3041b87fdc2dbe083d051eb29142dfde4c5841ba6fa415adc4c5bab2b62a3098bb0c50f6b85bdc185e0e3f049f87dfc19fe998506a1bec63618b08014ba283204192e1f370b678373c1a5e08af62ec85f3dee8a0d0f068a830954671f745860ea79a41016e984cba2c2f758a8a0b3d051b82f7c3d7ef545063f8202de68a0a4f0f4ca2d16169a7beef9a2d529cd99a174d46a2829b412da0b7f04cc9a7dde742dba10b2a82f6c2dce7d890bcf6351613da7ccefaa2c2bd41016081d4f3482664d99a5fdce2a2c2005c28a17010f2b85d5c2fae998506a18335c1016081d4f3482664a1525fdcf0a2c2f7411a6b445049e8330c2d860bf70b6f822fc107a0a3d43228213c3d32c645057a82874169a) (ReplayFast.packedGroup 4 0x9df06efa5d943cbe080b0f8293cdc13328f650faa9b0d414dacf6557b2825b41abedba1626282f6c1a0e16870b739847c3e3daf65c5a282a3b9ecb094d58a863d976eca09ed35c16dd9614da6b3d390f65d9615ea081d0405a79a4d67a94e0fdb2c345594ca0a6d55b282a5dd0c9ab658fffa8d943eae0bd7041b824dc103aeca5056b68d963ffecd6505bb837dc3fee0e0f040e823dc1a866c34e6b2e32941a2a1fff52b282cfc197e09bf7cd2695961a2a1fff4332a659414c6f9a504ff665963ffeb1650b7f834fdd94a0bed0bdf6c5961a2ad3a5068aa16956d4a0a1d7332b7994109eeca4ef32fb2941a2a0bdd04698330c2d860bff041e828f43e0a8644f332c8445098a081d053f619963ffe08c30f9f85ffc3dfeeca5040e821fb94cb17dd066987ffdeb4af865043e831f411860b330b99830dc101e1f3f0bff87bfdc34a0c4f0f4c83455d94a087f0b66820443e0ae8b10f92b06e3f0cbd8650517a3293b0cb0d156432ba196179e0aaf4a527219618021fff6fd28350416ee0df70ffb8383dc34a17377652a6a6411eddfa58fffb1e942dfe09ff069f82cfdc34a1f8f765287ffd11d208110bdf71e961802f3a5072087d5c126ead5945d28350d35320ad6c5d2ee694112df3a5868aa4e95a74b16bf7cd264e961a2a17dd66d2829f414c60bff0f82a66141a860a7f4d4ca36939b4b2111426263697734a164efad2c34543ffe0a11058b82a5c1bae1fd742d2c38ddf34b1f0542626e6961a2a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe2f0597832bdf349aae586a4834543ffefce50f9887b242e2e08b704fb85fdc141ef9a4fe72c34543ffefb6504528595c12ae16770f678217c18be175f0faf8337c15be) (ReplayFast.packedGroup 0 0x68a87ffd55ca0d990b4b832dc159e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 77, 79, 90, 110, 113, 145, 168, 193, 206, 213, 249] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h77, h79, h90, h110, h113, h145, h168, h193, h206, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b55 b56 b72 b84 b96 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1fb07ff41ffa07fc1bfd86fb02fb417fa03ec1dedc1bd80bda03fd0cf604f6c03d83dda0eec1dfde0dfc06ed0d7682bb00bb61cec05fd0676813b023b700760fb683db40ed833fb04fe0db682db00db7c3ad81ada056d04b600b6c3cd81cda066d0d360536e026c1c6d0636807f07bf6046c086d003607d6f03d60dd682eb407583b5b06d602d6826b403583d5b83ab01ab4355a0aac0efd80ab072b41958095bf0456005681bf43e580e5b0d96059686bf406583a5b834b014b4125a0afc012d80bf038b40c58345bc39f8145a022d0e160616c085819fa082d0fe607e6e07cc1bcd027e823f02f3603cc1dcd06e602e6f8673003f4139a1ecc0ecd81b302b343efa0f7c02cdc3998199a04cd04660066c3e981e9a074c1b4de0b4c034d0ea681df03536054c094d00a60f26e0e4c064d0d268293009361c4c0c4d02260426fe004c1f8d0dbe83e301e361b8c0b8d01c687630363702c604c6806343d181d1b03460d4682a307237832302df406fa048c088d802307c341e1a070c1b0dc1618061a1d0d06860286c1218021a1e0c0e0df03060d06828340418381b06060206800343fe80feb86fd02fd407ea1df40df5817d067d413e803ebc3de83afa0d7d077a037ac35e815ea02f50e7a067ae04f408f5007a87dd03dd60774057d0dba05bafc06e83aea0d7502ba04bac02e83cea0e75033a0d3ae0a7402750e3a831d011d6087400750fda07daf03da0dda82ed407683b6b06da04da806d43d680d6b825f06ad4156a02b40735805f079f43668166be03341d35029a824d004d60e340e7d0d1a828d070d7061a021a820d400683fab07ea03ea86f500f578775037540baa19d409d5807507b541da80dab82b500b5439aa0cd404d58235003543ea80eabfc36a816aa1d55033e06aac34f80aaa095500aa0f2ae0e5406550d2a871503156045408550fca07caf03ca053e86e54172804fb0eca02ca8265403283d2b83a501a54352a0a9402958725012541128012be1f1407150d8a82c500c561d140d15028a8245004570f0a070a871f418f8342b050a010a870503057810502054002a1fe40fe581f906f9417ca03e41de5c1bc80bca19e504f200f2c08f810fa1ee4007df87ef03b940dca1ae40ae580b90739419ca04e408e5c3ec81eca07650db205b2c06c83aca05640965e1e641a6507de8099071960c6404650432801907e9707d20dd281ef41748074b0ed206d286ef01697c03483d4a0bbd03520d52c1548054a1ca506520252e08a400a50f9281c906c960b2403250e920692f02920492878940c48144b0e12061281090209700120fe280ef41f880f8b0ede0de280f107717f06e202e2867141388038b06de036286b141588058b873103314118a00c40f4586d100d143a881a8bc0a88128a014507220d22c0b78337a0a4501220e22e0c4404450422801101e16038409bd0ec200def87af036140b0a0984018587a103a140d0a0ebc0a85c0508390a0c8502420442c3e08360a0b040305e06bc1abd055e818100af61cbc0cbd025e822f00817005e03fc82fe43e781e7b01fc0efc81cf06cf7e0df805f90d7c82be033e604f80b3d019e874f034f7029e049e803e43ef0027b07bc03bc80de075e7835e015e412f201781e79839e078f434f202781c79c08f010f207b90ddc05dcc07703b720db805b9f04dc0f5c83ae40d703573055c015c838f40c781173802e068f43e720a3c0739808f02ce43878187bc1a700a720939009c0f1cc0c7034720a380239c387010721fd903ec0decc17b03bb20dd805d9ff0cec04ec807643db00db30d6c016c8736419b009b38236003643eb20f58075986d602d6406b03ab3c0ab012b201590f2c072cc0878107a003d0d2c0feee0fdc0a59012c87160316604580859002c07ccf81e606e640fba1bdc0bdd82e600e6407ba1ddc0d99c0b30133201990f4c06eec1d300d321a980299e1c980c99024c8226002661f180f190d8c82c600c670e8c068c804640c3014330e0c02ee867702777e01dc1edd076e800601b760fe807e90d6e82b700b770e6e0ef4837a40bd033d304f400f483ba0337781370237401ba1ae80ae987d703d740eba08e800e9c3ed01ed207690db40daec16b81ad2035c0569f04b400b4879a41cd00cd301340e34831a408d010d38757001a43f520fa807a9835702ea40ab812bbc3b501b5205a904d400d4c02b83cba0e5c0aa9c055039520ca902540454c3e501e5207281b29fc0cb8165203290d2e0e94c14b80a5209290094012ee0e2806290d14828a030a6042800290fe407e4f03e40de482f2438b818bb0ee406e48672408b810bb8272007243d920ec806c986b202b2405903993e0cc804c90464803207d260f4807490da482d200d270ea402a4825243c9000bb07240324869202927809207124189204480849801207e241f1207881b89c171007121d8906c402c4c131003121e880e89f81a206a24151202881c89832201224111200881f09c1e100e121b0905840184c3a101a1205080909e01081e0907048182068260a0802090e048302010270ff803f886fc43f3817e301f807ce837c017c7c0f3833e209f100f80f78c1de015e21b9d0e780678e0f7007710db882dc02e7603701d7106b802b8f04b800b8879c41ce00ce301ce0d38829c009c70e380638811c43b3800e30fd807d881ec06ec7f836702ec407621db00db1816c026c40b3a1eb00eb1c0d6035620ab101580658c1338096208b000b1e1f300f31039886cc02cc603301d310698814c024c7009800ce878c41c600c630d180518808c070c7c10603d3a0031074e0fe8c0d381fa207d105e801e8e1dd00dd102e886740274601d01ed107680368f0d4e0d6882b4405a039a3066802688234401a00ea380d402a743aa20d5005518254005443ca01ca3f03280d288294404a038a306280428801443f201f2381e400a7437220b9003918764036440b201323c03203d220e9103480d48c39380522049104480048e1f100f11038886c402c461d100d1102880488f8044078441c2206101a1182840327404220c100411c10200022049d0ff0044ec1fc00fc21be00be1e03e01de106f0802707c760f1c05e104f0038ee01e006e10d7082b800b861ce00ce102700d8efe00e01f6107b081d806d860d60056104b08058079870730033086984163818c302300430801807e8781e806e84174203a01da1836801684134201a01ea1c1d400d421aa105500e50c0940063a08a000a1f0f900790874740e40364305900190874841a400a438248034740a3a01201e2183880188434401443c044038420c2102100fe0c1f80123a07c10de005e0e03c01dc106e081700670601c01ec107600360fc3580158202c10e600660c01803e820f4103a00da0e0b4003410ea0835001506011c09410f200f0ef0720070e818743480148301200620868740880108387e003e040f020a1c1b8182e00087407000b03e01801e810e0e83a001a060a8002810e4083200120700400f8086c04160006030e8006808140024078040078041c0206001a018280008041838083b870002074003a1fec0c0183fb0100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf30485838ac14921ea9052a490a6141609eb0524825c41ce20be29fe4c214c3fa617d30bd1833ac2ee616ab04c648f26100220a10fc04b7261746244106a6497261c7a0d3d059e85cf43e7a08bd140489e4479220c4905248c524100208c90b8087fc447121ea91ea487e4c3fd6081b060d82dcc2ee608f3048d8226c145639909ea4c38f42ec60dfd1c448d3c45512179298a4c200411921f81058885c442d9220311c2482b8c19c621d10bb88246c16e61ff29c24c214c3f261feb060d82dcc11e6091b057585d4c18461ea299c4c21141b892389840085c0417e22d089ac4c5a6c17361e9b0bcd8251c2e4e29409f44cc4c42ea52e898f5182bac4d1308f30525836e2551308530ba987c4c1a3617730bf54d22619e60e4b06dc4e226183608f305758bf4241131f9305018206c2ee6176a9384c7ffc102e0dcd058b4cc261c7a0dfd07118adc25a1308c91868820a24a1316cd05118a426181a310999b085e8a421317730b554f8263fe61feb1be887e4a4c1333b11de84e826454217529504c232c1c09320985b9823aa44131feb070d82dcc2de6170b058588fc2501308010464836043d6209b10be487cdc2d6e273095f8cc9447aa223f19b28829227be30e3d0ffe82ff44be31f931cf8cfb842f4529f18bc983a0c3fd60b730fb54bbc61b3617da9b78c2e6c158126f18f8985e4a75e31ff10f894abc63f26080306dc48bc616e60a0a9e78c212c1b712cf18b508301269e30b1506f287a8c11d616eb05b9833cc2e160e2b1b288295276e3283106a54adc63f260bb90ff582dcc1a952d71847185d4a6ae30e0b0bf58206c3f1217930bf887c4a7ce30b15042982e2c1a36175307328319413b122718bcd82e6a78e30cab0b798252c1b712471846482c5413ca17150414826a41c652fb199d887fac16e608cb051c8281267630e3d042985e4c3f260c8307098281411960ccb05b985dcc60620d1b1bc849ac610a60d730fb982dcc11e61feb181882c6c40a124b1871e8214c10c616b70fc98aa443fd6373185b9835ca4e63235104244ecc664a23d511b288312246631753070982aca5a630ae9052a4d4c642621ea29298c5e4c2ea61feb1898c2dcc123521318429823ac15d60b7304798246c18361753070985e4a78630ce907024b0c63f0217f10538820a270630d731418c2dcc606308eb0f51480c6162a0de51de84bf466e220e3c9be8c338c15c617709de8c38f41c0a08cb066582dcc2ee608eb0ff5839ac7e2129d18fc9837f43f7921d1871e8214c1bfa1763116885d4a75a30c1b047982bac51a122d1858a837943d460e0504758e34616e608ca9468c2b34174530d1871e85c2c11160b730479823ac3fd6096b1f884cd4612f20bb891a8c9e447aa3085305058242c16160b73047985bcc12360aeb070d8c1426ca308c9058a834641c3208289928c214c2e160c8b05b985bcc11d61feb0f8d8c1463d4620518bc987e4c1c2637918be985d4a4f230e3d05058a7841c7a0b0b138885bcc1bfa0e1b0fc94e64611920b15042987aa413520a5506f285d4c2ec628609548c20043ec216e10fc04f2461c7a0d73057982dcc2de608eb0ff582dac7e231f930fde8dc461bfa1ea29388c242c762308f3057587a8a662317630ba948c4611920b15071e8282c3fd60c490fc98346419c608290fde8222c11e6096a9d08c2dcc11e6091b0575890827823093d05818a042682308c30fa185afa702326e105754a0462e060b329808c7d8c1c6520118fec85f642dc92fe1840087dcc149620210fc04af86130a0b1499f0c29ac3f7923e185f985fcc16e616f3048d87bac484129e18fde82dcc14d521e18f518fb8652c20c1a9770c344c3f7936e18fb187e4a4dc308f304854eb8616e61fea9570c23cc149609b89170c376c60c2085b0bce893862e8e0a3c9c70c37a42e6128e1866487fa42fd217310ba48276c4ec3179b061d4ed8617420cb095b0c203466c30aeb047987caa7ac332410fde4b5862d2a0db89ab0c36e42f460a4b14b0c23cc15d5316184a38858677020ca89f30c332418a60d3b0bfd82d1c2e4e29a10654830f4103208dd06ea834cc1ba528618611838ca60c30cc9062985b6c1bb61e9b042d838ec1a4e174706548374c11ba0c3c9ad0c2ecc1ba525a18bcd82d1a734308dd06e94a686168e17271400828f27d430b3505c64ba86162a08531d2088f042f452aa18bb98332c180922a184b5823cc16352ca184ea8a0043fba0d271450c7a6c128d30a186f282aca41430e3d0429835cc46423dc09390c38f410a6170b1f6088c8616e61ec319804b4861bca0c049a90c2c5474820ba317e082a541a36171b0bb9833cc19960b4b10204a8861a560b2b05b985dcc11d60d1b1210ce9045f8138218704824541831302186cd821ea40430c3904dc4ff061b360b7a97e0c2c541c7a085304d182e8c3d8623c1863985d4a7b830b150429835cc3ee60b730479823ac16363cc09f60c2c5410a6170b064582dcc2de608eb0f8d8f30674821753063982e8a498308c90fff8267c105130c186648226419320ca897a0c2c541232175104184ed06162a0b190b48830c246831fdb061d87a6c2f360d2705a38a50650020c3c98a0c232410a617c90ba94b906162a0c73061185e8a74830b15043982e8a64830a230bd1489062e921f4906848d1062de20ac09220c23ac16e61eaa9420c2dcc2f5530418bb9833aa40830bb906024fe0619a21f8097c0c2ac4195216db1dc0c7a6c1c752b818fde87e0416d616f305794b60618d20a3c9ac0c288c134525818f4d85e6c2d360c3b0560834242e912e818b938a00479012681860082e6c18760ac1048485d22790309db069d82d1c49030ab1065883324187a0a3d0ff4839a4195137018fa482b043fb62b018f4d85a6a660308eb04d148c06162a09250fa1836e26a030c0105cd830ec2e921f4904848f80615e20ac09700c2c54150a08049300c2c541bca09049500c2c541a460e65047c4f00619521ed105604d006162a1f150fc28351250030c530739825cc1ba5) (ReplayFast.packedGroup 6 0x23d5040049f5615060d389deac36843f012bd585248fc541c9523d586b9889943f012dd58b858222c16e608f3042587dcc43ab09b91f6ac20041c7a0a39101087ef46f4a1f80996ac38f412863c549e6ac20041c7a1761057087e0447920af304a182d0c5eab16f305b587ef24eab16f305b54ed5613c21f9695aac214c14d6096b05b9823cc11d60b1b1d208ea145d41315585ac87e0242ab0e25058a4f9561c963f1506244d9561bfa17a2932ac354410513a5585b985c2a54ab32090b854c9563f220d68912ac5b7410793c5585a187ef258ab0ac10fec85b1248ab179b0b934e15610ee08f10fa489e547f82083a97cac7dcc3f0137959472835a24f2b0c01049e821641cb208c491cac332418a60ca90ff4823742e620dd30bce83942432b17350fc04fa56162a0853043988f024d2b091b058d82dcc11e6084b1e4acbf8416b20db89a4ac2dcc193524958664832a412760d9b066d85f427e2b0cf306854bc5618ea1f809b8ac228c2e09271586548374419612b1597528376a662b2e81070685e6c2e0d2d15857085d8461d226b10fc04a45617f61ffb040387a6c10b60a5b071d8376c3e8e2480990ac332418520dd106588376c60c2085b12f24a05618a60e3b059d87a6c14b60bfb04a38229c1baa0c3d0fb28f7962eba0dd296f2c5ea4105135e58f788a7924bcb1ffb0fb28375253cb091d18f2c7d244ec22e809f72c30041992169b071d8eb9615821f9106544cb961802099b05bd82b0414420c2104624e39642121f8c9472c7e741ba530e58664837443fca0ca90bb2837524ecb2905071e4ed963e320a5495b2c332418a6171d0f8e82b7c2fde0b6f0fee85c944b42350090b2c5f442e613e65846482c541632091904144e9963fb61e9b0fbd4c99660ca08009132c20041c7a08530465829ac3f7a0dc31832cb3c41c092065871e8214c3d861ea29bd2c33641b7127a58fff833343d460ceb0bb985aac10d61e9d0fc649696173a0ca89cd2cad842f4529a5870e87ad41c1921a5942087faa7d4b0a9106184ba9610b617469b52c200411920b1517e283254684a3f2504c082c442e221f17150482dcc3fd626089f92cd9442e160c8b05b985bcc11d61feb0f8d87e4c1c7a08530f5187b0c2fa6175306668e9027c4b1f5d06544b89619920c53040a8305419520dd3059d8296c114d2c258f4d8349a684b0801071e82e642f321fa71b288aa843e152fc58400838f47b8a0d010440822f42d7a2b389ee2c38f410a62e4515a289314788a0dc3059e832f43d463179047582bac16e608f304858312414920a71173c49316100208c9058885c443e2e0e010b8089724567221e119d84ad16100208c9071e8214c3d863c45058885c441c02170112e48bec456712e458400838f42faa0b01064087cf4157a3be89e22c200446a20c4905248f21414e225c918bc89ac43f021ea104d082a8453e20e1315428e61416e608cb1f4282812730b08530ff587e4c2fa624289f42c214c1a96091b05dc8ea161a4617529542c7a8c15d608f317f04f216100208531b7c8f8146a0a22191a7885d4c44f2201905e087f0450620d4b05dc88c1611f21ea31682cc1043e9535059db882ee414f22e889482c7ef43d46320905354f81610a633091c02830cc12f2335106a582dcc17961feb06b2825143f253805846482c541c7a0853110c8cbe416e6170b06a58232c14d60c9b041482ee43f7a09e5067485ba41a4609050ba98320c156536f99f3c8a3e444322179197cc2c5410a6082b0ff5829543f260de51bc84a3e610020e3d0429830cc5cf20b7304f587fac3f26094506fe82f8c1ae2317913588cec415421f8098bcc9ee461d1217985b98b9e27cf32831173cc2324162a170b0465820a413ca3c30913cc2c543f261feb040d8306c16e61773047985c2c11360a2b1238829524f730801071e8214c11020c81155c87b0c1ca61ea3047582bac16e608f305f58242c18360c491d7885e4a55730801071e87ef446a20a6b07358312416e617730f5087fc415421feb066585fac4c0226f0959cc20041c7a23590bea8f8e461d20b990bcc8293c6b323b9911ec4f8e6100208c9071e8214c1d020b110b8887c5c2d921fbd11a8880c414d6096b052482dcc11e61ff30ff582c6c3f26175305168e3a247b30801058a838f410a630e906cc82e642f320a4f1acc89e641bca2e89166c87e4c2fa617531898890a259b308530ff582dcc123609230ba94c36610a61f930ff58206c16e61773048d8226c1c66175291acc2004162a0e3d1df483664173217990fd38293c6b323b9913cc8379464b22a5985b98f3c264b308c904298246c2ea62f990fc98206c4412177304d48226c64d12f99842985f4c5d1127999d0c82c52773308c9058a85c543d520a49168c8282a6b3308c9058a8b2643f261feb070d82dcc2de6170b046582c2c10520c4904f2833a410092c99846482c544e320a49050582dcc2e1608cb04148279418092719858a880644232171504a2894645a330b730465830124a330bcb04758359416461ea2908cc2c5410a622190ba98379474330a5506028e34410552219846482c5412361f1b05b985bcc10560c8b13344806610a61f6304198238c4ad217709df4c200411920e3d04298a3a413020b110b8887c5c2d921fbd11a8880c414d6096b052482dcc11e61ff30ff582c6c3f2617530fb18e3a611c617709474ccda461d30801071e8214c3f020d731e4882dcc3d86303099b4c20041c7a083504ef8333444d12569846482c543fe6080b05b985dcc2e160c2b1334c20a413ca0a549534c2b441c0932698491838ca44d338691e34c7e4c58d30c1b1a34c23cc15d60ba29c34c232410a63fc91a948c6a416e60a0b047587fac18923a410bc985d4c3e3616f30645820a42fe22a8898d4c2324162a08530b858232c123608290ba98279474820ceb057585bac2ee608f3067985f2c12160a4b07158312414920a550674825141c0a0db9053c835926a5308c9058a8214c48520b73048d85d4c1bca3a41057585bac11e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b10fc44860e162a1e951d418c8f47e05268385928235a75071f851b2882d1459f9228384008232457c23e030f58826c41b621f371b818fc0e11ae0b25066b4dc0e162a08530471890f41a8a1e950fc48282c16160b730b79829ac12360e1b1e6e4f80e100232031032894f415d608a113444c80e100224fd167e8fbf45ffa365104458dcd411e608a105708be525ffb080119fe822843d423e5506dc4cff66bfa0b730425886d4460135fd8400835cc2f161f81069c82b847b893efd8400838f4190626b1071c85e4c3f020a1b05708d22259fb08e7059285d9a49fb08010464838f410a608e3057189f74487a230106b08228415c209e1199e87e144e7a31bd0641884c4150626b1051c82e8c2f261f8106b3823343fd60c1b058887c4410ce0be7040b82dcc11e60e1d0f558246c19360a2b0ba988ef419661f4c91dec2c5414aa0ab30fd2831741cce39dd061e4c6f6100208c9058a838f410a61fbd0735825ac16d61773047985bcc3f160b1b0579834e42ea61f8106f282c442e223bd0939ec2c543d2a098906a24ccf643ba0852919ec38f410a60a6b048d8c9724a7b08010f8b8819411d60aeb05b9823cc1ae60a4b0fc082b844601323d84008b0f411913c3d866682e8a587b1eb106d883512487b085304e58372c16e6177305358246c10363cdc93eec214c10960e4b05b9833cc14d6091b050d8f3724bbb0ae312164e776562a3d5c94eec7a74156a0d8c90eec2b2c2d961ecb05b9823cc19e61feb058d835ac79bb3f9d0ba94b376162a09850b5c4937610a617d30f514a37613de0b2507374837618a60d270b538bfb26ebb0ddb1aae8216c173a24e099aecaed43eba35889eaecf20444e22c1c9aaec376c60c2085b06ce8938262bb0e3d04298222c191608f30b79825ac3e36325d998887ef244bb0e3d0ff58206c16e6177305358372c3f7a0ae305a24fe761c7a1f930bc982b8c1c261fbc95cec20041c7a239d85cc89bb27b3b0c530bfd85c9c7dda0dd49ccec35ec19f6084504e24867611e63c1c9f4ec374c122a0dd49b4ec858417f5269d9d0e85c2a753b08eb05d14aa7675da0852994ec214c1866083312f84b27610a608b3124ecb1a42f25389d8f8282c143f0608a2904ec5d4c1a361f1b0bb985bcc6ae20c8b04144cc7618a60bfb040387a6c14b60d270fa38374c623b0d9d051e4847610a608cb048d8de326c3b0b23150e4987612363a1d990482e8a543b17a3168282de2443b17e5052a4f076149616b8960ec300419622c7504e882b02503b0a1506e8837544eea0cb097f6c5ecc1ba537ed858a8214c6d6a16b904258312c16e6177304658246c3e963f0d0ba9839945a693eed86728374a5ddb2bcd048e8a5b24ddb2be11e764ebb611d61feb0bd185f4c3f253ced866689db259db17271a76ca394534124ed866485a6c17361e9b0bcd82fec5342376d84b4837524edb16b91db6cd1a414952b6d842585ae266db1f4b182085e8a7adb0cc90629825a415ca3de5041e4a5b61992280d1d568283c785a3dad0ba487f6c3d360e3b065d825ec3ef60927065482114142a2fad06c787d746c592fad8429832b4121e0dc512fa8284c2e6625309ed6c30041992222d1086832a41c760d3b0f4d85e6c3fb60b9b1a2087d22755b0c0106648bcb4445a210d0654838ec1a761e9b0bcd87f6c17363e010fa44bcb619920c530ba487f6c18761e9b0bcd838ec19760d270bfd832a4142a0dd50fb28374c11ba362d86e8830624c5b0cc904ed834ec4e29322d85b283752445b090904874f0b611c638cd141687e4a485b1f930fa28a0b61036302d8bb98372a405b0c010664832c4156209d106e88eb92579b080f1c4682334599a2801069385c9c3d36179b0b6d87f6c1736274d1b66c5d243e923acd8600832c415621fa1061082b02599b0b151ba6827947e9938cd858a8289411c60c6505a24fd36761a0b731e864dd36569a274d858e82b341d1d2b4d846482c5410a6278d1226820a415523e610bcd830ec3e920c71152685d4c7e1a224d04654a936162a091b1126c2dcc1396090f1a808bc32489b08530f858322c2ee616f3066587c6c6f1b3f0d0ba949e364b1a0a0f11c6823c463c9238d9f3085e6c6a02090e9ac6c32741c65258d846482c54144a08e3063282d1413960b730b85820a415523e610bcd830ec3e92090f1246c5bc44d01388d85d182bac11e60a4b11864fc365a420b149786c283c144a086506a24ec361096230c9586c376c5d4a0a3c9186ca0342d713d0d846582b445c01350d860085d243e920c091f004c43610323e0c9086c2824121d3e0d86648314c17d209150ba487f6c18761e9b0bcd8349c168e240d86e98e0361b3a083c9406c24941629300d8429823ac15d60b7304798246c183636e10ba94cfd67cca083091fac23ac71a20a0496fac302417a20c1892fac24f414120dc50f628210c2d253ef58ff58e844183536f5963a821443db6302104fc4cbd61c1a22f59aba82bd279eb0cc91f3085e6c187617490bf482fa4187a0dd517bac7d1c14b6080693bac7fec10b60dda95bac5c94123d3375849282c54184a0aee96bac5fa418793575849e838341b060d0c94bac30e4147230e890bac33242d360b9b0f4d85e6c3fb60947069d87d24706a0a3c963ac2144156134758fa489d8453413875866485a6c17361e9b0bcd85b6c1a760ab10628832a2576b0cc9062982e6c6b12179b0bae834ec2e4e29a11472832a2436b2d1504004fad610021ee11a1a4dad62f0a17f6935ac5e141ccd3ab58bc28355a556b08c9058a8214c194a095f053982952496b080105b0833843f0130b593aa8cb52416b26550fc04fcd616461f78979ac230c2fe937358b858222c16e608f30425825ac65aa0db8969ac348c16f135358fde85ff42f45393586b987dcc15e60b73047985bcc11d60b1b05b58fa547ac132358ba98348c3d453c3585918b0d6199a17a29a1ac23843f012435873282952706b0c6906544a0d6170a17850b67480d6170a0bae9feac2e14135d2fd585c2832ba6fab) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc1140d4816e3e421f809fcdc3284171a1ec10fc049e6e1c7a0a231d4d4ae6e174627cb047548e6e790231e50bcd833c417360c3b1aae8fcaa63370b1505398da6c4d623eb49b4dc38f465363a9b8fde8e87414d5329b871e8926c1bfa1f9313e587faa493738311f5a4e26e11921fff05d487a7241370e3d042985d4c553a0b73053588cf43f7a1f931f708b9025a370e3d048d82c6c16e608f3047587fac12d629d10bd14d86e790227610ba44e86e2fa60be2950dcd1a43e55321b9d0e835ca4437080105d1823ac16e60d730f558a06e3f021f2106a64806e1d0608c90429835342e9a088d0b8687ccc2ea60e3306f1839142e2617a9072e820a263d70c01049e87d243fb6083b061d87a6c1b36179b0b4d8231c1cb616fb0bfd82b043dfa0dd5100882c827ed70b15071282c54124a0bf69db5c84c417452b6b871e8246c16360b730479823ac12d63d609cb5c3324127a0aa3046e87fa47b3a1fb91c4e499ae127a0c5305318258c2e59226b8600824f415460ac10f7e8211415862fab068a87ce417892fab8b9c825841a0a0c429dd5c3004127a172d059685c0c53560d69071083134176929ab8629824cc2eca0c129f55ca6841b3a0dd29b55c300417360c3b0ba487d24181234409e55cb6043e912cab866487ea41cd21f49051e89684187520ab95ba82fda7e573acd0ba44bcae1bd20ca89b95c33243f5228529d95c7a6c2db63acc9995c332463ca174904348eb3418a60ddb18308216c1a6624e09f15c5a6c1c763c009b15c5f543faa0bf49d15c38f416462a1d0bd18200c53c208ea9a15c2c541c7a085304318318c17fe0b9305398e7c26f973375058a49f2e6e623eb49de5c251c560238d299e5cba04522a3e730bcd82e6c2ef609070b8382a1c170e0cc706648314c5816388b06e985ccc1c2a0dd50bd28e62c6a962b4b06a385d1c1b36085b0b7d8376c2dca0a6905584ad2e19920a3d061e825a411ba2af29aa5c3324642a176506548c1841c762815055887a6c3f9a0b5b04a3828f4193a0c01058a824f4133a0e510520830841c421f2d05b18204c3dfa35750b5f832fc113e1f3f1a08829cc164630d89cc5c300419921ff705e78e34c147a0c3d04b485d7460c20cb105588274415820e21117a8cc5271170bd31f85880ca61170a4306868d0427e170c01058a824f410b20e590f8782a3c129e1f4f0ffb82b3c1d0a0a730fa18333416462c690bd187e4c11d60b6305b98d14c1c1e1f6506624b02e1802093d10058cbcc10b20a5913b94802e18a60dd3070a8375416ca22b30f87893cc1c1d23f38600824f415460b5507398a004164e39d310f9c366c18b20a590bbe829ec104e37149579cb4cc195132f39c698b074147a16db1dc089d4a49e70b15113982a3c129e1f4f04c282b3c14e63fd293b9c332419ca0d9d140e828f4128e0d470f4d8366c1c76087b0654831442df13e7386938229c3d360a5b0b6d8251c167624809139ce74c500222b305f6898cc4866393313d98becc1c3a16be97d9c2c5414e63bb293d9c3874197d3bb3858a8e6cc3fd60b7305358d8cc130a2ad292d9c38743eed39b384298a4cc12d608f3058d8aacc2ea60a5d04898e8ca556708e30fa187e4a45670cc906298ba04522a38330bcd8374c17360e151c6983754147a0c3d04b48237460c20ca9160e8b4ce1c7616e50f4d82bea72670e1d05af4a4ce1c7a36330fc985e4c15c62ee09b19c9f4c1c792633870e87cfa74670b1517e9839ac2ee60a9b0559822547fa52433870e834fa70672e810bcd82e6c406738d3188e4ff4e3e862ad297e9c38f47f3a27d386a18390c3f792bd384338205c1cce39d3070e8a0045a4525d392c187e5a73a70d270b938229c3d36179b052d85b6c17360b3b10164ab4e4aa608e30fc98306c11e60aeb04918b0d271a709470ba387a6c10b60e3b06ed880b26ea70947051e49d4e19920c530fce834cc503a0ca89ea9cfad411b20db89aa9c7d643f01255391298d14c52a70b7304758f0f242a721b51b524f94e153a0e329729c2c5410a608cb048d85d4c1bca0e049129c306c78a708f305758f0f268a7085305358246c79b9285386348ac341561205386788d574492a0cb09bc9c384c2ea5279384648214c3ffe0aa50f64837243e322ab49ac9c232410a616a50fc24a64e101208c9058a85da45a612e93871e8214c12261f33051b8c04c1072271305b982eac11d609eb05d187a8c1bfa0be3074682a341c5927138600838f4127a0d2b0f55829ac3f7a09e104fe835d4106e0bed06e68ba0466ba179b06ad85c1c198e1efd05ba8a69415821f0904b082544199a174c9809c38f456da0b73053587ef41bfa1ea310ce82baa67c70801058a838f412aa26ed041c8db0c17aa0de706eb82a3c13be0c81055e8cb8c3f2a3f249971c2c5410a609ef146e82c94130a282304718da8c54c631630ba98246c1a360b1b05b985dcc11e609cb0fc585b2c1a72340107388886262c70b1504298379411660d390bc98eb842f152a63846482c5410a60a550415830ac14560b730bb9823cc2e16098b0bc582b2c12360dcb05258306c1a721f850ba983514460217930744839c43e6608290568827a26d4708c9058a8214c2e2a08650fd2825141b9e38a314518827271472bd506dc4a28e1ac209e105af838741b9a2e810bcd835ec19f608451a91832bc5a47375d1eae4d48e119222230fc4837c43f8a0a130bc987fac16e6170b064d820a42dd20ab29111c232414160b730b858352c11963ec29411c2324162a1f930ff58206c16e617730b8585e2c1a9608cb05658372c1a721f8505a285c5410ca1fa51f61c20a417722a689b61c2c5445061f930ff58206c18360a1b070d82dcc2ee608f3067985bcc2e16178b046582b2c12360c9b06e5828ac15d60e4b05858e50c130a20649ca1c200411920b1504298860c4b061f8515f08d60c16221711043382f9c2e022cfd05a28e3342e2a17531180827841ac2081706e6838741c0a0e3d06b3834e4190623bc9ac1cfbf45ff925838400823243d62) (ReplayFast.packedGroup 6 0x178704638349c16f60dc50be287bf41ba608450f59835b41cc208130f788b1524d9f3e5713404eb3e3ffe22cf048e82bfa459f0e3d1add8220c1a26375b17a782c74183a0d3f050b888ea5e9f1fff13874dd3e162a093d062987ffc1ac60cff0bff8387c529e0c1d153b87efa529f35bb068987efc161217491d32837124c9f0e3d049e8314c3ffe388f06b182b4c3d2e0cff1a478ea6c11920cc9071e8320c174608eb05b985c2c119617ff06898387c3f7e0b090ba487f6c3d360e3b0fbd837143dca08150ff2832a42f5e0aa9048282b441051348f858e8fdec157d388f9f0787ffc761e0aff0fff8d6ec1a26270f8ff6826fa761f0b15058e83074766e3f7b153b834fa6a1f0b150fff831fc183a1ebf153b82dfa7c1f0cc9062987ffc57ee171d0f8e87e3c18fe083d05a385e6c187617490bf782c246a021ebf05b782dfc162a0a2519334afde1802093d1e3b831641cb20867068782324162a0e3d04298c9dc16120b8f1add8320c16260ba30ba9823ac2dd60bd305b9833cc2e1608cb0715885dc138a1ee5072a87f945c4a3855060782aa41c1e09050414831943ed20c25052a485de3ef60cfb0f4d85e6c3fb632370fa44a9de124a3266993bc5d2474ca0bc49e3bc332410a60c530fff82a8c4e6e0aff0ff7882dc2e921fdb061d87a6c2f360e3b065d825ec3ef61fc7069385fec6b761f0306898384c137e175305e98374c182a0dc506ea821142eca0ca9066e8e08461ca0ca3106e482de3ffe0b0904df8344c6b752737959b8d6ea766f3f7b0b5f4acde3e0608531fbd890dc2d7e091f1ceb87d242e920b09043f82c4c2ea60bd3191b85e6c49192a37863285d12646f0c53069d85fec2e4e37d706e9490de10a60d13070985d4c17a631d711eb8975a6faf0cc90504830541952086906ea48f5e6bae325706e68fd5a6baf39d70ba44975e3e9239d7861d85e6c64ad31d786008314c1bde0d3f058485d243fb61e9b0fbd8281c2f0e0d2706e985d74182a28d786b685f141cc20cf49fabcdcac60c237578bcd82e6c75993b57862985fec168e172706ea8d68410793557840087b84181a29578410836e262af1f49172b85d227caf0a0919cb4b95e18020cc906848ee5a74af0bb30b6e4a95e2de21f48992bc37345d0122578600833241a4e1727045387a6c2f360a5b0fed82e6c16761f490ba48ee5e15820e0919cbc7dc419512397863a820327b2f0cc90b4d82e6c3d36179b0fed834ec432f1f490ba4833c41c120ca8934bc38f4104a17250f928ea6c174608eb057582dcc11e6091b060d8247c10a60e130fc98b5c410dd3b178400823243ffe0bc9052b824dc166e08b70f5b824043e020ac904e48d31c106e0e1d1bf382094442d32178b928335a442f35bb05d182bac11e60c1b066b82c94176e08d71db58238c3f2537e79e338a004176e0d270b9387a6c2f361fdb197385d2443ce35bb13738927243cf0b1505128335c6a0208d69373c344c19ae0b09051b4cb9e162a0e3d042987e5c1a4a2c690fc985e4c64ce35bb1ea88edac11060c8307098c31c553a17d305d182dcc19d60aeb06f98232c3d560c6b05f585dcc11e609f3049585aac684d326786898244c4b753c67871e82e8c11d60ceb057582dcc2ee608f306f98352c11961eab0635829ac17d6091b04f9824ac2d56090b060d87ef4754e2ea690d3c37342f363c809753c2edc162a09250bc94ea9e1c7a08530fff8220c1906362706e68e71c584e175305ae82f4c2e9a095106588c7946e5630609593c332418a60d3b0b5d85fec168e172706e9838542eba382106ea8f5b4195136278fcb8c31c10a629c71ce385d4c684e2c27868982eda684f0b15042987ffc16ba17130ba683494601a1f9312e982ad43fa617190fc685e442da23c1d073c83012738f0e1305db4a71e162a0853049185d4c3e66174d059182ee4180a16d10b8c885544ba52cc7853082b02698f2f4705db4931e2f0e38c78f4d87f6a518f25a1041e4c31e162a1f15064a8974a5e8f2b471add8a03412463b6a95a3c38f42f4608eb057582dcc11e60a6b052587ef4162a092519834f91e1c7a08531db68cc1c4b76173305298b2746b7609fd1ef88b1a42f261f93048982d8c1bfa0ae3040182e8c146e0cd714848235c19d616eb05f685dcc19e617cb06c5838ac3fa22e93058a8314c3ffe0aa30fcb87c646a0235e5052a85e6c139a17a506b285f1c2e4e0aa7063c8374c3e460d9d05994cc1e1c7a0853069e8edac14a62a9d194e82dcc1be61eab06358248c1c7a1fff0bd1833ac15d616eb0bb9823cc19e60b8b0fa587cac18360d8b071585e4c3f26088306898320c11c60bf51cd282d743fa20b150fff85d34129a16d10446827842d721f1904ec829543ff21f78917dc37f478d13cfb871e85e8c15d608f3060d85e4c1106319b1cd24fdee100208c9058a8b2ec1a220b110f8887c5c172e0a731c3d8f1ec2f460ceb057585dcc11e616ab060d8249410a63b6b0fc987f4c2f193c7b84298a03476d617d31e344e1ee162a279b0bd1823ac15d60b73047987aac18362bbb84928214c4b7617930f9982d326b773a9b071e496ee5a36209a9cddc20041c7a375b1ee082e8c181a080d0475831d416e61f81053587cd43f792cbb840082c541c7a08531e1d87b0c138609ff04d1829cc11d60ceb057582dcc2ee608f306b985aac3e563e3b149dc3034101a0c7510ca4f8ee1002263b0f7a8fe6a4c77080105fa837044435323b86718280a44773eb504064f0ee1c7a2d5b136d8976c6fb63e950bd18e69411d6087514f04df6e1c7a091b058d82dcc11e6172b04b5820346bb708750fde4976e5db63e95048d82dcc2e560b3506064bb6e166a29089b6dc7cd45e2926db9fad88b6a75b70e3d05fe8dd6c181922db871e8288c3f7a0a6b04b582dcc11e608eb058d8f56a7eb7375b043a820326eb7172b0f958ed6e16e608f3048d82bac7ab73e9505d14b56e10020e3d15cd8fa5412360d1b058d82dcc2ee608f30b95823ac13561f7304b58d6043f7a087504d182fd43e1a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb150fff87f34e742177f047f82c5c166e084f04cf85b7c137e082f0bb785cfc1d0a16cd0fff93e8411da0afea7d0c7ffc15fe0b15071e828944b760d3d1e7d8348c773d73a1af208aa7aa7431f3705db8200411920b150f5882ec43e0209c9041b8235c144a3e46acd0c363c1a7e0a9f0bdf828dc7ef561a199ff9ef04c1427ca1067882e743e9234753350c7f6c10761e9b06cd8321c3e760c0706c38389c3f9a3baabe50c3734633e0dd53f408b27ae9430801045a8288cb00217a30fc0833ac3db217730bb58c8eac1430c01062987ffc2efe08ff058b82cdc109e099f0b6f82bfc137e08ed0b9f833c43e921fdb041d830ec3d360d9b0bcd85a6c12f60c8704638349c1b0e0ca704ed85fec3f9a0dd50f72833348c420ac10f5a82cb410ba2bfeb310ceb841b254621858a87ffcf8420a85074287abc105e09d1062882cc2f84308c9049e8214c18a63bff060a824241ba60bd3042e9a2044e42172d0f7e820a43fc61f030f9c8211456d632770ba98284c12ba7e40bde0c7ffc195a42012220943041a120b092f60837543fde71c10fb887d2410760d9b0f9d8314c9582780106d98374ae3830c533e809be041ba61f9d282057b062ff66d010bcd87dc418761f48b360c232447921f51041456b0610a6261d0ba952b0689820e153e8087dc43e921fdb061d87a6c2f3608db04ed9b102c98308e3071951306df021f710fa4820ec1b361f3b26205430618a617490fed820ec18761e9b06cd85e6c11b61f3b06038361c1c4e0ca704ed85fec168e0dd537208ce7cf282654106e99be043f3a6140b2a0c314c3ea63c9ebca0c314c1b660dd30fce820f42f5a4140b0a0c7dc464a94141b82097902fc83285f04295790619e23baab720c24f418a61fff0678949041b660dd3042e9a2043dfa0a930ff75490618024c41070a9f40410826c418fc89a00298830c5306e99be0410ba3254a220c349c44ae1e9b068487f6c2e9170418fce9fe02a0830c010684821b4e0017f8186788373468e96f8186008314cc40217490fed820ec18760a3b0f4d8366c2f36085b0b4d8256c12f61f7b04fd85e1c188e16c7069387cec180e0d8707138329c168e0dc7056097a041ba57e8186e68ce7abd03093d384092a0419e2085d344087bf411ea0add06b65aa063fca0c44a540c7e74673e083d3e4090a0619e20d68be40c33243f523bab05d69a20444d61fe3045682ccc1c9a0bb4b440cf0442fc608acb840c7ffc2dea177506b6820b419e2085d04f6835a43f5608f305758af8415ba2cab046682e8ae6030e3d04298218c18c60d92be80c314c1b665500b680c300417f625810bfd5540618020c53310085d243fb60c3b0f4d85e6c2d36178704ed85fec110e0b4705608375417660d6d063085dd4573e0aa30598832c414a20bccb100d00041801420184638331c158e1e9b0bcd8296c3fb60d3b062d8c55af0031f9d192a56006726a0e3cb400c5f4416614801852e8d87ae0030ac1041e8a2842d35400186848f65c15812fff98cf83754673e2c9e9dffc7ffc3fdd2bff9b3f8374a67ff0cf10fa487f6c10760c3b0f4d8366c2f360dbb04638349c3e76087b05bd8361c194e17fb06ea893fc501a0ccf151f493fe10020e3d107f83664473920ff8fff8a8fc4cfe177f047f8267c2dbe2be106668314c5cfe0dd305e98ee7c7be2085d06b482a446a7d2e7f8fff8d9fe182a1fee933fc2c54673e08cd04c2820041c7a387f0bea820d477bd387f97df8d0ac10460b2314ef838ba5f7f3cbf04648214c194a1ea505cf8eafc1ad23b57163487e4c16c632df0599831bc2d8a0959057c8d8743d9d3abf862987e741ba60c150b774f2fe717e1f371fbd8c95c3e7d38bf871e8314c767e1f9d06e985ccc4b760d3d1f2f4ecfe1ad23b57054882f4c773e3df11a9fc7ffc144617a3067585dcc58d216ab043587e4c3f1a0ce30f4e4a8fe3ffe0bb704af82ffc15fe0e3f19cf823347a3e0b15062982a141d0a1faf13af834ba77bf0b9d06b482a446bbe0b2306288373a6bbf17a305c68842419d529df90ef831441ad121df86648314c3f3a0e6906e9827e41c2a0878996fc38f4127a0b63057182ccc104608ad0bd18f04411d61efd05b987c0c67c1275f870a831446f292b5f871e8214c14d6091b064d88cc43f79255f847182b8c773d295f8fc985e4c15c62a1e9f2fcec5c543e249c9b2fc5dcc1135265f84648214c174608eb05b985c2c12360c9b04148c47c2ea5285f85d18d87c7d1208ea9fcfc314c168e17271cd0820f2773f3b6b1add4ae7e173a083c99cfc314c3fb60c3b11a087a6c2f360bb306938d3b2633f0cc90bfd8201c2f360a5b061d87d1c79552a9f8664821a412d234749e4fc2e7476ad2c9f867887d22693f0cc9138f85e6c1876174905f485fa41baa2f75041e49c7e199217fb05a3837541032083c9e8fc3734766d2d1f928f85e6c6d55251f862985fec2e4e3e9c988fc2c5417ca0d5d05594b87e13c63e529b0fc2e8c1566349504754a87e127a0c530fff8284c4d2e261d193787df419fa1ed30fbf8efbc183d2fef8560830244fdf0cf106544efbe6cde35ee95f7c5d243fb61e9b04bd87dec671135ef86ff8ebbc7ef608bf1add8344c177e0b090ba48869c18753aef858a838f416aa1f551add8320c1a260ba305df82bac161208f30ba48292c18361fdb041d87a6c1b36097b0fbd82dec1b8a0845049287e4c16c61ef10b62825642d71366f858a83074177e2a7706ff4c9be4c9e0b550faa8dd3c70dd346f8fa48e4bc2e91386f86648314c7b8225af0f8e822746a1e0b7f0bf78d6ec1a261ebf05848b6be2e9224c70736496be1802093d0fff88abc18b20e5906278a004164e0d9b0687823ec138922af9d678a4bc50020d270b938229c3d36179b052d87f6c17360b3b0fa485d245cae392f1a978247a7a5f350d0478832a26a5f35bb068982fba725f26cf06644a4be3ffe0aff0ff78d6ec5c5f0c01049e8214c18a61fff0f818344c1c2609bf0ba982c2417a617490fed820ec3d360d9b0b4d825ec3ef6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23c90b9a87ed46eb63eb50bfa52b26180208c9058a8214c16d236ab0bcd8276c2d760bbb073d87bec2ff60b47061387a9c7cc20dd50bd290524150a0e850fca87ebc1a5e396b06e88b7d47b3a083d059885ccc193a0a91042882b042d361e9b0fed87d2418e279490b518248cd7e21752bca4c232411d60ceb05b985dcc2e160e8b16f25052611921fb5234487ebc4e4228d10414823ac19d60b730bb9829ac3ed61f4b0b558226c9b120d2f059182e4411f20959048f8314c141217490fed820ec3d360d9b0b4d825ec3ef60927072d91e2481a23f9f042287d4c4be947898600832741b3a1edd0fc685b94183209350f7887b4414620b210560536261c7a0aa31ece8339416ca1733046e8fe7c15de5ac1064e8248c1c661ee30fde87c0c194617b3050999a2614720e82a344ce5ac1ba20c1905048247a95130c01049e87ee48b220e510b7282c143e0a1f49051087e0c3fb6083b0f4d8366c12f608c705bd831143dfa081305625fc261992310d06008332419520e3b049d834ec16761e9b06cd85e6c14b616db0fed8251c1bf60a4705cd8229c3e9217490b7889a04158217210fd09a824166275913e4882a441a2a083d0b9988f2451a20c9d2d6085cd419d609231c725a826162a0a853ac887ebaa4130b150539820b49be2540905878227cdbe20a9eaa04c2004162a0e3d33f883664173217990fcc87e9c18ae0a4f05a783a3c1b1e08ed1376836545dd967f1858a944c4fbe2098539785afc612361f1b05b985bcc15160c8b16f25f7c616be08ed0faf5b7c611da5130a6f8c300419920c532100911047b2e71310fed830ec3d36179b071d832ec2f0e16a705a38f98419520e090fae8f834107a0c1906ce965c41ba572f186648a034c1e20ca9071d834ec3d36179b0fed82e6c3e9271310b7889a04e1e20deea478c5bac174570f1847682fbaa1e32ae10575583c618020c5305b48daac2f3616bb0f7d82d1c2e4e1ea71f309b2442f4a0e553338908047b2e0e090fae9c4c41832083d0fed836743d360dd30bc3965c6c2e21ed1051882b042de26e70b0b8c24f4112617b30bc1835b2dce3093d0f7e836d463d55671843a85d32cce35d312198941c47b3a0b65067285ccc7f3e0c9d2e38931c412dd5c718476835bc98e30ba33a38c214c11d60ceb05b985dcc1236089b0ba98248cc9815071846482c5410a646b1047685f3c142e0a37059185e8c11d60ceb057582dcc2ee608f30b858352c12361f4b0b55820a417221f79047c85ee4bd6216e506b782f4c1b3a0ad90ba9820f41bca0c5d15af57ac6100240d1064e87e3410420df517f051ac6100208c9071e820dc102e0bcf069f82c8c2f4608eb067582dcc2ee6170b06a58246c3e96092b0b55820a417221f79047c85ee4ae6240d1064e87e3410420c03055a55cc6162a08530b7282f4c1b3a1753041e8379412260c5d1b0f50cc6197e08ed0bdf574c63e7e08ed06df534c61c760d3b0f4d85e6c3fb61f490f7885bc44d02086eb898c890418015131846482c5410a64b51140682614ffa27a31065287a94173e7bd0bd18d28c43e6e3f7b0f9f528c619920c53281887bc43e921fdb061d87a6c2f360e3b0693832a481a20d9d06e985ccc8da208373668540c695a208372db0825baffa30801071e85f543faa0d1f04ef82d7c6eb60bf4bde8d0744199275d10654838ec1a761e9b0bcd87f6c3e9216f1134085bbaeba336ab364885e6c1caa0b651ece8b1a4912259a10704972442ddd41d18f6787f44164617a30b75833ccada30d8b071589e4a8da30e3d1fbd896ec1a7a3b16a568c200411923f7b05e482404159253a0ae68c33e41ba96cd1866482c543de21f490fed87a6c1c760d2706549b24416ca0bcf074297d4281a33f9f0fb28d27abea30e3d06299b2443eca2c6906e985e4c2e662a1f069e896ea96a30b15071e8214c177a0863063185a5c2d6e0cbf04c987fac14360b730679835cc1c9608ab049282004162a09851aab8fad413721f8106d082032aca308530fc985e4c526608e304898e82294a33267124e5c946139a3e611b0d8c79445c23756ae28c248c773d6c5184fe87bf298a30cc906e68c95c63ca361b0bcd82e6c18763acd199585b6c79ea2160a028c37347cc2179b05cd830ec2e0e1f492dc885d228f230ba319048ad7ab7230c01066485bc46d560ac10654829841c760e0d0f4d824b46ea57591862983854f922240ca2c8c314c3de241911b559ea442f360d330f7d85b9283230cc90654838ec12761e9b06cd82bec128e0a4725485ea46199217e914638daaa95230c530f7885b943ea60d9d112a5f24674ae0c52ae48c324c57dd6c91968f83674693d7491849e87c0c1a261efd06c985ad416c61f2ca448c5e4c3f260a13068985bbc74560a090f6782d9457dd7711866482c5410a60c2905549278410e60c73053985e5410aa6de105db8257c17fe09ff066782e5c1c7e1753048d82c6c16e608f3042587dcc12d66a110b5f9e8441876179b0bfd83734553e339f06ea5e8463e920dcd1b955a8462dea5de133f091104bd826fe106ea9378415de08f10fa487f6c10761e9b06cd825ec16f63eb506dc826e412b23ed504629aa043f5d6fe18664821a412d20a692df059f8619e20b9d335087d22b7c31f49041d830ec1b36179b0f9d82d1c7ada0d68aef0caa7c5ffd6de18fff82bfa9bc30801071e8f54c7d6a1fbd04dc836e41c723552a4f0c3324162a0c530fff986842f4a086904b485d9411ca0ae5053487d243fb6083b061d87a6c1b36179b06438349c3e760c0706c38389c13b6088705a38374c2e666a610b7a983841d0a7b61041758386fec208cd05585fd86eec247610fff99d84133d77618fff823fccec33d6d333051d86d6c27b6186e68aa7ab6c32c6914af5ad863ffe177f059b8213c2dbe082f0bb782c543ffe2c69057f8289452be666106569598413da0853059185e8c11d60ceb05b985dcc1236089b170f85d4aacc334690fd5599863f9a0b2d0b9685ad418256a61a1308f5b415460ab1058682f3284c3) (ReplayFast.packedGroup 6 0xa5b0fed82e6c16767005b00287d22a00b0b850597580167a5e0cc8a002c33246d5627eeaffcc5fcc2de61eeb05d15dfe674823209172959fe61b320b990b5c5efe63ffe17f50406834d41bd973f984008232410a60d8105c087ac413620db105d882f2414ae0bd7048087c04159209c93f7c822cc3e66479105db5fbe617460e3d0475833ac15d61eeb05b985dcc11e616f306f987aac2f560a6b0fb58326c1bd6090b052587eac183617f30fde87c0c19ae56790fcb965e4d9b262b905db85bb41b261eed05f1820dc148a0dcd049e9c1a42f360d7b067d85c1c198e08450f7e85ad41c1a17b50741828e4107217570ff28e67418da1ec4acbcc30041ac208492e5c828dc176e1eed041b837342fc20c1119ae82b02acf30a893d3c8edac176d7a79866b932e411ae4db906b098ae43ffe0cad058482edccd7209ed303c85e6c1af60cfb0422826e4147208390bab87f943d896079866482c5418a60d3b045d82d1c2e4e0dd306ce820f418ba1f5d0559832a4192a0de52b38833c47ada0d691f5285b429b73093d062998ae416124441210085d241ba61efd0fed820ec18761e9b06cd85e6c1c760d87065382d1c8d7166b98b718364a8d730cc906ce820f43eba0ca906789bf84d10162b9ae5c828da85730c3b0b8396da2b9730a5d04ba836b299730a45385c82edaa9731fdb041d87a6c1b360c8706c387f343e5970b986c9820b417c560b9858a838f410a60c53069e827f4130a0bb705399d76411ae0cd71a8085e6c2ff60b470b9382a9ca072173305298374c3eca6e3905d182c5411d60aeb05b9823cc2f160a4b336c83794fc820c5d1c065b8e612260ba3051b82bac161208f30ba487eac10760d9b05bd8301c1b0e0c010fff820b43de2706906ce87f8c13da08ad059985b142dea0d21042682ed2a07367d91920823ac16e60beb0f89823b4106e0dcd383459f661c7a085331ec8b9042f46175306fe99884123563d9847582bac16e608f3119e8306c1b2575d9846c9076415c67f190fa282dcc1b96091b0bb98c50419d63a40a0ecc2c545c820c6506758c0b4a5b176d986758d97c1c6566d98bab834e43fca16b90bac8355c1b0a322ca96cc38f4b9b20d44a16cc2c54130a6cd8ae6cc200c2e896cd9860082c54127a7e590fcb9656492b20b550f6a8a004762e0bb7069382c9c2e4e09fd069287a6c1b36179b0683823ec17360cc70f7e9126482b2083716348d5d42f261eb505098c99c15820a37066b87c243e7217c4acacdf6641629695995aa8ead292b32155338c83734106e41599daa9ce62fcb30b1537cc95664af523b1706aa9c664ce3235bb0f818ea7416e617ab05db8300418a63b6b05e98335ce13216f52dd4828dc88820b0906e985d242eba0c930fed87a6c3ef60a070bc38a35adf332801069385c9c114e1e9b0bcd8296c3fb60b3b1a378335ae7330b150fcb97664eb327d998bca9b6a2bb330b150bc482e54109175999a348242aab330b153ccc8233493317999858a95ea4a3324999b38c9c666124a0bb6a8ccc2c541c7a449905db8249476da7099163485e4c3f260a1319338200c146e0cd706dc8b37416120d61041c85d247c8e1fdb06aa87a6c3ef617c4a24cc2c543f2e0e25284c8ed54e1330dcd041b5426610923811192050266166a2508bf8cc38f4139608eb1b2a87d12ee330ca9060482b02ce330b152a7487a64e0d2179b05cd830ec19f61707066399ea4a23208d529d499464176d55198fba82b02ca3369190f928235cb23308d912ee5a4663f2e33e3046c8fc0aa2330e3d05db9bba43f2e521904248282c1a160b0b05b9833cc2de60a6b07258386c55e21fbca90cc358476aa083725d483004127a09fd0f7e8d5d4126a1eb5056087dd41446090d04c182e0c60620b7306a58232cafd25be91d888292aafd30ab922f48822471121792adf4cb37411b21759046b8355c17723ab505b294aa41baa1ee506028335c3fca1756a2f4c214c15722089119e8244c3e660a37066b89c4c3e120d550be25bba6162a5b69041b973a41ac21f49389887bc4146e239b046b8ead4aca20d590fd288972b9d30acd1add8f7c475b62908aa74c38f43e060d3d0f4c824f4af5270690bcd82e6c187609bb0bbd85c1c198e1efd29d4965a4176e5369041b96da68b521f490ba4833c4b7215369871e995a4146e713106b082b349ad33b6d04dc82a0cf9516569853a9a1a28ad30b7304758a342b2d31f9738b48ed54fcd17169841b85ad4dcd20d613f34c21247aa20bb6b734c3004127a0e0d068682edc2f6a0d0307019a1a4146e73a90bba835542eaa0b85056085d5c11720a3914f88284c19ae399d04f885b12d0d347a906899eea2e0d30cc90629834ec168e172714d0830f41b3a0b9d34d455ea6162a67a9853982eda8f532c2704d65eea6434a1792add4c344c14ea09aca5d4c33346b7573a986668df9aa7530ccd110b58ea616ea17750f7e826d415816da9858a831547d2a091b11788974a8b530c010ff082844158169a99cd0832a29353175907118280aa3530d230fbc586a610a60b530f8b87cdc40ca2a551b285daa62fc20c11056059aa63eb208d90fc0838e43f796aa9840085d8415c21f80a954c3734522962a98fa182ffa85531f43071f5f2a66eb6080cae54d01449e5208cd1f3085e6c17360c3b0fa485d2481520cc919958375479ea369ca054c332417d20ca91d95838ea9e53520905db8257c17fe09ff066782e5c1c7e16bf26f8821fc19920b152ae4826542f2a0855062a8fa5412360b1b0f8d82dcc11e616f305458212c11d61f7304b58322cac5263c9188683322ac530c01046494f2416d236ab041485e6c3eb609db0b5d82eec1cf61efb0bfd82d1c184e0dd5392891f243f5e0dd11cb5830641662083d16fa8282415220c9d06ce85ea495120c7104288dc028f930e3d04d18288c16461fbd051c8d482a7930cc931e4c32a41c761e9b0fed87d243de24de105775572618020cc93f8492b2419520e3b069d87a6c2f361fdb05cd87d242de20ac10b908af844142))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2834b1eac2ae49aaa3ed5141a577562f2e75d4b6eadaaa4abaa09b8baeac357ccba955d5b1aa836e2cbab08010464923541ac278d5396a85ac43d6209b106d882ec414ae0bd7045b87adc12021f010564827244ba61699058e90b62e5ab6aa905fb85a64163a17b706ff85ffcc9a94cd5871e828e46b021fbcb26ac24fc159e71a4bc6acadd4b2b26aa905fb5235613720db90f4c9fd5456ea6f54bfaac5edceeaa6f55acac98d5417ed7755858e85ffc1bfe57a91f6a824fc3f5e0dcd07088cf2aa6ab0e1138d258d5610020c49052487a843f821f80a6aac2c8c13457555840082c541c7a4e550bca821547d2a091b05b98212c2e565e551b1599652bcab080133fc838f29cab0801058a838f4a4aa659506cc82e64130a276d04928333aa4ab0801058a838f42faa1fd5342a82fd298ab0801058a838f4c0aa17d5068f83034d0ab09851bad5215610a609230fe982632c0ab0801071e94e541b320b99058782c54972a08551f4a8246c16e6084b0f5c52e56162a0985228254e563ffe6595059b8267c162a09851bad95792eb2b1fdb059d96052cb2b2be122cac200411920b15204a85ac43d6209b106d882ec42f920da7052b85b5c17ae0937045b87adc12021f0105648272482b21699224a83584d92a17952df25b2568132375b0406838f410ea3a9aa24ac2c54ec2a08250f9282edc11ae0a732c8c8bd1a812b7b1530f28fad41ae60b73047582c5417460a7304af5ec56dc2a0b150439831cc14e6711504af820041c7a08530ba98f70412360b1b05b9823cc2e56096b060695f9410197115851182cd4181a1f2b047982bac13456e15950d957929c2b245514005d856123a42d8ab0ac2e746ab966158b6d8276c3d36179b071d830ec93497215848e87f74c42b094705a385d1c3d36179b042d85a6c18760ddb1b66510564ec21f48bc0ac288cb8a15815848e92692d02b2c250b6d520562f360c3b38985405618f6610504729e412ffcb1f49152b8bfbadfcb0801046487fc4586157e58b9a87ef41cea1f80bdf2c5f0414055be585db82c5414e649452b228d6eac7cb1f81069c820843d715de58400830346db6080cbaf2d251493c955e58400838f4181a080d059a85cd483c949e5871e959149b0a1fbcb0f2cf7047d6941e5863a97b92fdcb77112e5457b9610ea2b80b772c200411920b150fff83a0413020911068882c442e221f110fe48269c10ce16e705f38245c162e08970f4b838042d920985207256396ee225208b472cb07419620dd11c3a543966762203112dd50396f24a0d613cd287a64162a085326b282db4172e0a7304928ee7c8cca35bb2b328294c9b4a0d67249291b4457a54d65858a90c9492ca1ed51400924941c7a39d3273252596924a4fa52f3282784174e7c6511cd57996102e7c652a32539961ace3a9b2b32c28e447ea0ba2a332dc094773e4da5154e8399c16e60d850465828141acd7c6585c289ad41ace4da53bfc96b02a8cb2e810bcd8331c127a0ba31add823ac3e060b730f7e87aac2d6a0d4d0bda8cc529f4b0e3d046a8ea6c127a1f0322d282e9c13c20817174085e6c198e1efd0b5a8cc542f6a2dc8a6d2c2c541cca51a906918cdb28b4b172504735e6961c7a0d3d04fe94692934b40050fa45c696ee224050a8d2c2c541c7a1e99315282db4172e0a73049288bec2f4608eb057582dcc11e61eab060d8aeec162962a585119fc94f14a17a3067585dcc3e9644a5135a91c92894b17590bbc5e296162a09951f4a91c94123626b505b985d2c3ef17f2593848fa84166a0aab1aef82dcc12363e94a392c2c54127a2e810bcd85c1c198e1efd3e9290c9614e60b96be92c5e8c19d617730b558fa84102e3575049a82e32f24b0b15209282494172d4925938492c14174551258bcd82e6cb0894125871e9b0947d2a091b068d82c6c16e6177304798212c155609ab04b5826e41b727c253c2287ef2f84b0e3d0bfe9f512d84b6d45040b87a644e12674533629009476da09b905cb9c0961c7a35bb064189272804b0b6d24628208ccb8a1f5514008349c3e4e7f450f4d8216c1ace1fbb0bdd9861456aa087905358399c16e61ef90425825641b7165c5938499b14d58a1fff05d18239c19d617250bb982e5c174e0923049585aac10d616ed14ee59b164d6a0b8506b38ad54c3096ac585918248c1cce3a1d04298314c12362e530ba98359c2e667f4504738374c3fca0ce5198e83752918b0e3d212285e8aa18b178d1aef830b415697f45860085c9c73a6179b060885f846de16745871e975142f460ceb057585dcc11e616ab0525836e4fa8b0c0305c657516aa8a0e3cb6a2c38f4cc8a45452aa2c5ff476da0db8a2a2c5e8c19d617730b558fa82928b0e3d2f2285e8c52120aeb060189a22bc8b0e3d05fe85ff478e20c0cab22d35a41c796645871e8d6ec174608eb057582dcc11e61eab052591112848b08eb057582dcc11e61eab05358292c3f7a444584dc9e11615060d4cac22c300417c2081105605c1161c7a08eb2bc28a782808b179b38345fe16123e0b2505775be166282173339fc5de163dda0bfeabc2c200411d60aeb05b9823cc1ae60a4b04dc836e41c723154a1c2c292c6f4a2fe0aec2c388c2eb23560a6c2c200414d60b6b05b985bcc1096172b0579926161372080d1aab8ef52c30b0e3d0fde82e8c147250f0b742c2c8c13194e85847582bac16e608f305358292c9bc15a85846482c5414d6096b05b9823cc1056088b1b28899a2d90b0b2333825321611920b152d6089c84b20a0ba30414823ac2dd60ad105b9833cc1a9608cb07158381414aa0e6505dc55c16562a0ab0b382ccb5414d60b7304758368ad60b0dcd0baf52c161c7a08eb067582dcc2ee61eab053585aac1a9a08750fde8288c7d4145059db687ae2f20b0c5104fc56416162a1f95134e8d942e20b2ced0629544166e5631e4b082c33241a760e7b0654828541ba21f04bb02c200411920e3d0fea820d41bae0ba3047582dcc2e161eab04148357412995c05940082bbc1a4e1727045387a6c2f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c9058a838f4f6da5ac10ffe8200c1bca16b914ba87b046a7e1f8d0b548e26c14a9676db5b69c1a28edb22530fc95edb66a622764adb6c2d742e996b6d8f789105296db0b15071282494184a0bf70b5f82bbc123e0dcd0708901146a01656da02282e6a8adb0b15071e8214c10c60c6306a9830fc197e4a6d04c2901b42f0a0e2f058a82ffc14e60993060d823cc15d63c34a536c2c54104a0985058a82ffc14e609930ff58286c1c360b73067985bcc1ae6170b072582c2cb7ea09f73036c5c94143d406d858a82ffc14e60993049287fac14360e1b05b9833cc2de60d730b858392c16165bf529aa827dafb5b0e3d0429974b410c616970b5b82c54f95a0d950bca946b4935b3eb522b4835caa35b0acd35968a342835b0b1514008349c2e4e08a705ff87a6c2f360a5b0692828943fb60b9b059d827dc11de6b4d3cba5f2b657c20b1505ff829cc3f261feb050d82dcc19e60d730725822ac7d6a080105668d55cd01a1f80af96c332413b60d3b0bfd9841419520dd1050a9734416616b2d8400823ac15d60b730479835cc3e56293aae96c2c541c7a0853336687b0c3e2e1f37059e832f4130a6fcd37168fad41ae60b73047582b3413456e2d858a9e0b42f2a2065047582bac16e608f306b985e2c14961f2b05668a424d01a63e504005b0b62e4a081ea616c23ac15d60b730479835ccce19782d840082b34134608eb057582dcc11e60d73052587cac93096fcd858a90f34152a179505668268c11d60aeb05b9823cc6faa0a4b0f958d55a879b2065047582bac16e608f306b98292c3e563eb5058a82b34181a61cd0f8a85cd46fa961cd9aab8bf82839b0b1527668bf843e2a37d4a766c2c5416b22d61240659b363ffe4c4d058b82cdc133e2be12a665cb361c7a0a39061c87ef4eb1a2a5905355b3363f2617931b8896332a99b0b153ea685e54159a7b4cac66c38f410a6084b052582dcc11e60a6b0575893746f261fbca7a6c3324173638750bcd830a44c597b4d9bad94d32b69b17210fc05ad36162a584539a6c2494159d534db0f290032c69b0c010fd08ed82fa9b6d4d3ca657536971a5c4cb6a6c2b34c3c94d4dac228c55aea9b09b906dc880841472758cbca6c38f4e89a3e95048d82c6c16e608f30b9587dcc12d60acd0406977946bb5564d8400823243d6209b106d882ec4116e1eb7048087c04159209c9338c57136159a6d8d1cdd531369fea748cba26c2b34ebc9544d840087fac1436404d05b9833cc3f020a6b0725822acd419404d871e87fac14360b730679829ac1c96648d0fde51e36e71a0e3d057989ac45ea94b8d85668c66ae71b0e3d06b982dcc3fd61f9306fe8e0c2db1b0875150d82032eb1b0801071e82d642eb22b80bcc6c2e146fda080eb4c6c7a6ca519498d858a829cce60224b10ff58386c44120b730b79835cc2e160b0b1b2883124dfca0bed0bdf52a36199a2c693c7a54a3618023e2b066450a3613fa1fbcbe46c2c5418aa3651152a8f0f2e91b16cd32ca55236117209c4b246c38e41371448d8f6a8a004d02a08b0b446c3334f26a408cb846d6c341629508d858a96c34811b0ccd1ee082e8c11d60aeb05b9823ccce1b170b04858292cb7e95b0d862a8fa5412360b1b05b9823cc1416084b0fb99b752da1b0ccd252853436779609d1051e958541961450d866182832f21b0c01049e82a8c164e21f33fa2544361ae222093b06838f43f260ce315f887ef2ec1b0a6b04b582dcc11e60a0b044588fc2d41b0801071e8de941b7209b90fde8208415061ff4b606c5b3498a94c0d8400823243d420bf104dc820a474aa084ab406c2b34472d480d840087de42f820b78b006c2d942df1400d8406821d473755ff586e8994d2dfeb6fe5062453fd6159a6ee4bbfac957c3f2557f58b66820dacfeb6bf52fda51fd67cca24b5261a56fd66ca26dd4b5fac2b54500231e50ba48ecac1a4d43f586648314c1a760b47186085c743e3a17dcb2fac20041c7a0c39051c87e043f7a0dc10671926a2c3eb0c01049e83434c752090cb77ac38f41ae60af305b985bcc109608eb05b58d4d41b714af59e6a94bd2e5eb0b8519e554bd656aa4cf4b17ac2c2cdba942f591f089c84c1ea6f7519fa533d64d2a3e952ec298612c9eb0c610560513d62dda78f58fc987d8c19c63b9ea47ac3324187a17e910ba583d6496a40f585798c2d441415f75857a83832deeb08c917a082d4496ea32d516ea88f2476820828b5bac5fe414a94b7584008232412d60b6b047985bcc11160af304148ed043f0155758fa18333acaeb0bf7058e85afaf2eb1f253802565d61ab20b78b4bad54643df949758bba82b02e2eb08c9203a9f1d47d2a091b068d87c6c16e617730b7982aac13560c8b0bc28bf541b9e0b23374282e341b525074be3ac23242f0a2fd506e782c8c855217a31aef823ac17220b730b8587aaca0eb0829303ac2b441a994075b1da9fed69f6a0b76afdac3734a20a4c50a7dac38fc85525bb525da83844a76a0b5eaddac2db4163a7fd0a5dadc694b1c973b59d0e87aaaa76b0d6122da58ed6e36a0b5f26da9b6d2bb6b17433fe85b6d611867554a6dac7bb41c7d75b584f08230c62122f34a2dac230c6eb62f34acdac314c168e172712065c6d6162a0dcd071f829cc1a4a70b505b6833b43ebe335d239a8f9cc855274b51d0e8214c3d56091b0ba99d81415520d4d1aae82544196174b5862982f4c12460dd31aef85d7415225705061e5c2d6f66a0923215485e8c19d60aeb0bb9823cc2d560c1b242a87e4a8e6b76a906005ecd610a642a905d1823ac15d60b73047987aac12360c1b04a685d4c3e661792aa9ac5a741c6565358472832a28a6b71051f305e4d6162a1fb3053982a54132a1795042a831547d2a091b068d82c6c2e360b730bb9823cc19e60a0b042585d2c11d60ccb0fb9825ac169616bf071f960d2986b08010464820c418621e9104c8882d2b06b0b7f2eea95ea4e06b08012bea8b374137209c10fc087c84120a4d55141a55f56100263d506dc822843f021ec1266a85ee41af2) (ReplayFast.packedGroup 6 0x8e3151b50f0e18020b15071e824f4d5860d3d04fe8288cb7d21efd055c8d5d413060d83049a87ad414060ac10bb187a4c467a0cd7069c87c241bca0d6d062e9f902d5870b15071e824f410a61fff0fde9be143e060a53049187bf416ba16b5070685ed42e9a094d0b68828e42d720e831f3887a4c14aa1745071987fe413b20c8d0fbc51d0e162a0e3d042987ffc787a73b50475833ac15d60b730bb9823cc1be60c6b053582fac123609f306e585aac10d6090b052582e2413720db90f4a9110cd4861fbd30c29be14150616d1052996db2d4870e3d042987ffc1a7a0a232ec28200c1806179106c987e343d3a0a530f895110e11aa3e73266e85d5cc30a0cd7296c89a0ac087321723c15010e15aa2801069385c9c114e1e9b0bcd8296ceb294783b1c19ce0c3fb61e9b06939760ae707641d270a96052c7070b3b052d8229cbb072801320e5b60ed57a1fb305aa82b543daa280107398349c2e4e08a70f4d85e6c14b61fdb068387b1c17360b3b066699a0aad071fa9179559a0e162a0e3d04299fc0c10c60c6306a985adc3e9e0c3f05ff8264c3fd60b730b859f6b4835a0cbf239a9b7f41b9a39d304fb82ebc6ca20a852ade5fc0e100208c9368187ac413620db105d885f2414ae0bd70f9b824043e020ac904e490b64fb5a4735041b5b40e1c7a0853250187b0c16a6094f05ef827fc2d4608eb057582dcc11e60d730b858242c14960b153ed687cfc8e6a6dfd0b7b83494130a5bf4a501caf84fdfa7c033ed69ac14b8f97c03858a91ff4159e7dad04c783734f21a0c0f105089c847dea4ffd04928edb446a25bf53bfa821dc6bca0e0ea7fec2c541c22092510a9821da8ffb63fd239a974b42d7e58450fbb8fdacc0f963fda6fe82a24fb5a5cfd36fec3734cfe94dfdb0fe82fdcfb5a1f7706e69e4347b822c69063b8fdacebda1f92b0fedf6b47ed6688cbf7ec2c543e1e0b1f04af92bf4fb5a0977044f834941b9a790d2e6e52bf6b02a0b1506b0916a4113e09253d3e573f6131e1f771a37837bae9fb6fbd2cbe553f6100208c9058a838f4192a1e952dbe87e0419a20905049c836843f7a174d0474820a42d520b910fc68300c46095b7d8400823241c7a1fff06c888c142db208210fde87e342d521f19047487da42e9a0a830482565f6162a3dc13b3e831547d2a091b0f8d82dcc2de60bf30645930d2ecfb4fbd134e8f992ccfb2e4106119db62f4fb0e3d26c28c86c928a544d0fde96ef42f25427d87159f1f619e648f0ae3ec3004127a0aa3061a828d414fa0b7d228685d7ab0fb0c01056089a04121217a10f62581f68f1a3b6d11a889a74b7e96fbd9ee0892d29f7b3dc13dde82dcc17e6269d261a5eef62e165abcaddec38f4190650f105d15cef62ff60b4714d0830f419920c53229a8f9841766376caadec7fac14360e1b05b9833cc2de60d73072598bd2a37b0ccd1ee0586f611920e3d05248312412e20bf1041485c2c16e63e09192887ef2b57b5ff9261a5aaf61802093d0fe89f6b4ac7a0cc1062c8396414ae1f0f04a787d3c1682098f06e6922f4e69a0b14a45ec2c54130a508d043b838449a7a5b3d06079cbd4162a1f2505678383c14e65e5cad9ec2fe4e67a172506875ccf663ca361b1b958332440a6355d06f4832c29a7b0d55046a964f2aa7b0b59102d824128a7b17491d3287b12b27b0b150567829cc787a0aeb04798306c2f260a13068782714808a0cfaab1ec2324b87a17c905eb87cdc2d6e083706e682edc501a0b1504c295932b87b0c01058a824f48ada49dd061a828d4163e0bdf07209ac142ebe4fdd0bbb83894162a098528465bf76199a4af4a7eec33241c220e0d198a8341c160e17070f83823542f0a1e9b06cd85e6c10b60e3b069385d6c13b60b4714d0828ec187a1f49063488e5293bb465d041282354e2ba0dcd3cae98d74feba16ef058a85c9412ee09852a4e8c95c7ce6179b05cd8241c2e0e0ccd266e973763e5e6cdda04e82e8a99bb0c0106298ef2c9a1a0a3d061e82b041b3a1eb514d28374c6aea175d057a5fd76e6ba0b1504c293d76199a2c6923ae9dfd44155475db5ae839dc164a0a76b5aec5c943e4a086eb9aec2c54130a408cb1aec214c16a60b1504c288194985a6c2d0b7b55576147a0c3d06ce8f792f2bb0b150539827fc12be745cb8aec2c54113e1f3f372e829cc2d7d5e5d866696d82dcbb0b1504c2902343eee665d8b92837ba8cbb0b1525b682614ff396a5d8535825ac16e608f305058212c11165bf4ae2ecf0f44142545ca62ec25ac43a9745d86669e4d2a8bb08eb057582dcc11e60a6b05258875290bb1f81382ec20043e420ca10ba650176bb0a7044bfcec2c54c53a089f0f9f85afc14e6478d25ce51e7613ca0b5cbdcec20041b821ec10fc652e7610a6469d04668edb4d11a4a8d3c0a8b1a417461f770fc9833ac2dd6255f0bb9833cc2d56086b071593a741ac24bb505c293fb4155d4e9d871e836e413720803381251a76811a1f773686834fc66ba70692c2292052c53b0dcd3a4e50a761736179b229a8f9841c2a24ecba4ed9274a93b656d239a59276162a6b1d05cf8257c14e6509d397a87cbaa13b471d304ecf0f4813b08eb057597c7616e608f306b9829ac14966aa910ea51c76ada20cf30b758f0f2d63b0b153b0e829cc152a099504ff9c2347d2a0bf7048d8346c1636171b38d282dcc2ee608f306798212c2e9608eb066587dcc12d60b4b06669c0d2ec3b5c1d04ff99074811a0bf6bd0ec38f410a60b2304918288c177217530fde828e47e195c1daa0e88194985a741db20e85bdaa83b478d2c0e59076e0d2179b05cd90ae2b03b476d3af697fb4151271a506668957cceda5004aff6dcbd4811a0c76a7f6d93b42ec61fd333f6c2004199a3c3d1db68b1a4e04a0ceb166e826e42ee609c105c5824ac2d567cecbaf6c200410a60ccd25468f0f476da255f16349e05411d60ceb0b7582dcc2ee60cf3053582e2c125616ab0435838ac43aa64ed0bb187f4ce04a2cdd04e09f3b63f0209d9055a87c843f1a0e792872593b61002))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ed04df5922e3ffe0aa304df87abccc2a3d97389887f6c18761e9b0bcd838ec110e0bcd10165dc2e19920c530fff85c743e3a0c7f059f837343fb9730b84008232485e61eb106d885f243e6e16b7048087c04159209c9041b92fcc159a6bf31daa8278413ea6af3190b838f4127a0c53055182edcfdca08ed06aa82e14d2b20a370bab87ef484023d9722208a34414721f030f7e9c4c411d61fdb041d830ec16e61e9b06cd85e6c3ed60e3b0fe38361c194e0b47074191ae419460a1306e985d7441b96bf38fe898fca97e7404305db87bb43f2d63f3858a8214c3ffe62f30fcb9abcc642e0ba30475833ac15d616eb05b985dcc11e60cf30fe5829ac12360a4b06c5838acc30a6f8506dc87c6414a63e71110e5abcec1721f2505db9d76411ad62f38f7682eda85e708c90429902ccfee60ca5055287b241b92089f0fe89c3ccd1e70cf30b758a342e1e70b150fff8362c1c563b64bfb9d6dcc197e09f72021926b4c0da7b72b3b9d7cb43f726104bdb9d9f4cfdc95b73871e8214cb36666730f618270c167a0cbd103285bdca06608eb067582bac16e617730479835cc2d563eb53616836e4159a40432b198ff54fdc94e73aa2e99a4aece748733cd98a0d2cce70acd1bad8f7047d6a6a73bcd9838f4787a08eb057582dcc11e6178b05358292c13720db93239d50cc1a721fbd063a82cd42fe94873a02e82e8ae0e70acd2839ceb447b8240739f5a9fecef36608531e1e9ced4dc6608eb067582bac9d0a0b730bb9823cc2f160beb048d82e2c1bd60a4b04dc836e4a8667a13052987c4cc7b179b3aa2e8a342b3671f3f0fbb9010ce36716bf332e9fb94170a0aaf066690bd44142178505e78ad5499ea0ba30475833ac15d60b730bb9823cc1a9608cb0f55831ac3ed6091b064d85dac3de60a4b0fd587ffc82c6446332fa827b2c16708cd2e2e502ceafa647333554827843e7e089f28de55cce12be1eed044f51ccec2661f3f044f85afc199a73339ee08b1a4787a73b50475833ac15d60b730bb9823cc2f160a6b05f58246c171616ab06f58292ca62561338f76827fc12be0acd33195b8ce1646405d0bd15d8ce78a60a4aab19dbe4c100166339db6836e413720e3d2a199bbd484661fbd14a9829aa84670801071e85ff418060cd91dea9d6d2a8670801071e82a0c1c723dc11bad85fd410421f80a819c38f410960a4b05b9823cc14d60aeb103287ef2afa77785065f59f4e406a17851468838bc15d608f305258f252a7a716f52ba982ffc13fe095f058a95b4c15aa1ed514008349c2e4e0bb70f4d85e6c130a0dcd3fa287f6c17360ccd0fd799fd4d9ba0bf6ab69c2c54130a0dcd3c6982edc199a3dc11e1e823ac15d60b730479829ac14964cd390559aaa4ff0a64d386dc9c38c137178d386668f704176e641d05fb9aaa4fea673e3192b5fd4e170a17850fd792bd41a5d77539b28953f2aea72be12aa959d4e467a358ca3a9c5ad43d6a6974ada9c2324162a08530b8a827941bca08292a9a85d4abaa70b150429820cc14ca265eaaa9c38f410a645930f5e87b0c13860dc30f9b82cf4197a20650475833ac15d60b730bb9823cc1ae61f4b049585aac14960dcd2bc9995b4199a6453046a8ff542f0a0c2f20e69aaa4e8396453992b85e6c120e1707282985bdcd85a5fb4a829c2004d5520db93dd1826bcdf272fe10be08208417195793840087b5450023257069385e6c3d360b9b061d85b6c199a6bf5055885bdc15226aa928628a55c171945938fe89a64c44a67300b4c9dae8c90260ad50f6a8a0041a4e17270f4d85e6c3fb60b9b066696a4acd2717a31d208248cb5815a9396348c86c85260dcd3fa2973748ec542939e1e9ced4acc208eb067582bac16e61773047985e2c1a9608cb053587dac17d6091b064d82e2c2d56176b06f58292ca626082d0fff827b482c60dcd3fa29b7f418ed531384008214c19da16ed35549b37480ba09b906dc9c38cf4260a5304919044c14020e3904ec87c4ccfb1411384008214c3f020d39041085f04b77a1f8d0fe98364af4270801042985d4cb8261f81069c833641c260be306c95704e10020e3d0429828042d420da104ec85d3410061f3306c95204e199a0dcd30095404e153a3010b009d838c19da6cdd2df187cbc153e706919ae99f8e2f3609070b839ee8ab7c73dc135549c1a4e7c7179b05cd8f0f4f91a08eb067582bac2dd6409d202e82dcc2ee608f306798a0d414d617cb0525838ac64ae3e73148a826e41b72179b048385c1ce1c60cc9058a8314c99ba16cf0b9782cbc164a0b6506ea87b94182a0815052a8374c17a60d9d06b2828f415523160b871c2004cd520e3cb071c20b4e0d2179b05cd8241c2e0e7ba323b18c86cf6c54763be3e95b42f6c71fff2b30827b4787a73b50475833ac15d60b730bb9823cc1a9608cb053587dac12360c9b0bb58292c82c60c77320e85c942e5d4163840082c541c7a7a1d10ea9098ce0ba1f8104e08370459ba0a390fde8280c3d2630a1119e5098e155a0a5d0b5699a24c7b14c63840088754f43a705d2fd15118e10020b150fff8b37413820de10f909c174120a260123ce57e8ef73a1f80b7d1c2c541ab21fa50b5c9add4543947a3a04e87a8af7470b853fa293372d7470801046487ac413620db10be4824043e020ac904e483734199a0e3d049e8214c3ffe2c69302187e5c19da16ed051b8cd7492460b550f6a8a0041ce6325706939e4342f361e9b0bab85c1c170e0cc70b6d8a884787a73b530fa82ac4196208eb067582a4412a20b730bb98352c11960c6b05358246c125616ab3d0e98c8c1a7a09fd06ba87bf42e9a357505ae824d414a627a4b191c38f4127a1fbd055a87c0c3f1a1efd064e85ad41c062ca1069682eb41c194923858a838f4e0d2179b048385c1c108e0cc730fa8f0f4e76a47430475833ac15d616eb06c482dcc2ee608f30679837cc2f160d4b0465831ac14d61f6b048d82e2c3e960dcb0bb58226c14960e2b21e1823547ce64cdd0bab8335c164a08d73aec87ef4147216b906ac82ee4423a) (ReplayFast.packedGroup 6 0xc3b3ed687bb41bee1749041287c9419de098505668f7049d0a0ba2a03dc300415aa1ed50bff85d0cfb5a1eed0476837dc3f7e174916d7998543fb61f5d065882ac43d3617871f728318412d975bb8bff85d0cfb5a1eed0476837dc3f7e0b09070f5c6ee190a178504978230c162a17ff053982494e4d620a1335dcfad490e546bb8664917ac1bee535b2b9d8341c2e0e1e9b0bcd8236c1c7609db05a39e2ecc7360ca90f6a8b5d2f1770c010664830a4be761fa131a685cc43daa0e69051e57cee7dca1731055882e142fa1573b86649bf6c82760c292a9d9e4ec1aaa08d505c2974ec3d3609472cad574ee17b61ebb0fbd952341111553b860082984e276090cbc9dcf2046e56179b05c399faae2770aa306619156c138d413b866482a8cc9b6663b0bf4830f48db60b46b31dc300419920ca9071d824ec1a761e9b06cd85e6c16b616db04a385f6c17360c3d051e980ec10820a610fd098d341c1a17310bc29956ac0770c01064482b043f5a29a4b7edc332415461ed53aed87a6c2db609870f63832c415620de936ed832a41a76179b05cd9bdaadbb70cc90fd499faaebb70c01066485a6c1c765adb065497b6c15823ee5055887b6c1b360d872e8d57b6e18020aa3053098d34121a09db236dc5e6c138e0cc2ad6dc33241bd20cb104ed85e6c138e5cdb0b848387ab9b70c01055182b0419861eb506865936e18020cc906868243414c2775b0f4d8251c187a17e90fd6832a419122ef1049d5dd6e18020cc90b4d838ec140e0ac106549786c1c4238e0a9adc2c54d2b60c8505c285e142f5e092f071291facdfb9655b8526839428ab7179b05a39656e173a0a3cb4add396c13360b9b06cd85e6c11f63c8105aa82b54c6d54e5b858a9346c3f660b55056a85ffc1a4a719b31cd9516cfa360aa3065882ac4a51a4f6b0f4d87b1c1985545b860082104ef3616db0f6d87a6c1b360a070bc38361c3d6a1f2d06969d7ac13ba0e6cbbcdc300415620e21061087cb4130e1e9b050385e1c97d63ee4b1cdc30041a0e0b070b8387a6c1b36179b06c38276c19620ab129468388418421f2cb8cdc300419920c2905549b26c1a0e17070f4d85e6c11b60e3b0bc38311c13b60b471016832c4156217d10630839a412da7eeab64dc300411920b15042998c6c15821f433e8d832c415620c6104e882a4418a20e0d0bd7824bc199a0935054282c8c4d3a3ef50414913d413ca27a5052993212c6371f9105589f46ee6d616daae8dc7ad4173a0d2ca68dc2c547902179b0b8382e1c108e09c70bff829cc1a4a47eb2c0d9286c6e5667eaaf0dc33242db60ddb0f4d8216c1c7617470654830f43eba7beaa50dc2a8cfed60cc90b6d8376c3d36085b071d85d1c19520c3d0fae87efc57c26d0cac0dc300419920ced0fdf839b412da17750fae82b043d6a1f2d1b95830845f0167eb85ce899aa8fd71f430bff5efae18020841057a8a69297d70c010664832c41562528d0ff487b441c420e6d2fba5d7ae18020841049097dd28bd759eb0b928387ab3d7476b0f6a9d3acd5d61f492f759985475997eeb8b6e87f72bdd70cc90b4d82e6c3d36179b0b6d834ec1962568305585abae19921fdb061d87a6c2f3609db065882ac4c69a0de91f725d3ae154617490fed830ec14761e9b0bcd8216c2d3650eb84ed87c1c1b8e7f6b865882ac4ded70cc327b5c30041a1a090d0710993d28ed7436b0ba48d86c3fb60d5539b5c7a6c3ef6636b86e28387a86d7466b36b59b9acfcd56d6b855187f6c18760a3b0f4d85e6c10b60c4705a387c1c1b8e0c3d0661969ac12197e6b86009ff9419916e6b871d834ec3d36179b068396da28cd7169b1450923d2b4d70cc90bf487eb42db9726b856682afaa4d70c01066485a6c1c767718ae35c24f4154616f10f5a87d24a9720a3b042d87c1c1b8e0d0d1aba8380c1985606b9e1e8333458d2321b0475833ac15d616eb134e95984e76a0b730bb9823cc19e6098b0bc582b2c14d60beb048d8326c10160dcb0b5585dac1bd6089b0525838acf55642ab066a93d7416da56ab2e65833dced5717250bf755aae3ffe0af72355c5c943fdd7aab8b6a94aace556628b3e655caae170a16aea955c7ffc170a1eaea155c2c543ffe6ccb052a85e94b456628b2c5582a643d320af6ac55c300419920b15049e8314cff961f1d044e833dc3d7e4e2b0bf782c242e922daf0fed820ec14260a930f4d8366c2f260d93132f85a6c2f0e08c705bd82d8cbaa60865053687bf43f9e0b6f04fe82f6417c616c5057682bc492ea0b3ea715c214c10660d9305098b6bc161217eead15c200411920b15071e8214cda1a5e8b0ba98248c12ca08330519820a41b260e5d068987ab413d21fbd046887e04196a7be50fc65ff2e199208530fff98b2cad161eaf04df9110484021fef0ff282c242e921fdb061d87a6c2f360e3b065d87dec2ff60dd52b6585d4cc3960ab3132f831741552362d06545872e1c7a093d05098b8bc2f8a1fbd059c9b142ad97085306298294c17a6083306e98364c19262e2f0f8958b2e3ffe0af73e65db60cb99753d339855b32e162a0a190f4a98a2cd1965d4d3c65c2bb411da4072b465c7ffccd165f4b063f82cfcee160dcd310a57d2e1c7a08530fff95a2c2e7e1eaf36a585e4c3f262a1f069e8200c467a1f33274e85ae4e0ba0d38b6a5c200410a61fff3745832b43eda35930ff787f94bd16175305e98248caf16090905049692ce8e208e31c6685a742e8a1fc105b85692e19921fff269885dbc195235010f7885d942f361f49045d87f6c10761e9b06cd8321c118e3ee506c387f341ad2749133a95012ee8e208e31c6687d642d3a0b710ba255e2e18a617490fed820ec18761e9b06cd85e6c1b761f7b06438231c1a4e0d870fe68374cb31609b30b599dc44cee5598b871e824f457de17c50f7882ce4e922428d0f7e57a2e12264800b745c7ffc105a09ecbb45c248ca025568ba02192ed2cd171fff057b831dc19ee1f7706e688fccaaa672f4b145c2db4da1a5d4d26459b22e123a25b2a645c7ffc2e7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4042a6abc7bb4bb697557ada685f42aaaf0b150429829541bca3234acabc7ffc2f0a4a0704175c55e3ffe6e57057f5855e3ffe6417057f5f95e3d9a74fcaf2bdcf9c902d6e578fff832b4b02e0af72ecb82e142f0a0ccd0f57820bc7b826693213e8ad5499ea0b230475833ac15d60b730bb9823cc11961eab063587d2c2d56086b0bb587bcc14961fab0400838f43ffe4463045082ae4147265f50fc087ef413da1ec106e0926a4540264ecaecbd685c10020c01071e824f43ffe0ccd1e1e9ced47b8208eb067582bac16e6177304798232c18d60a6b0b55821ac2ed61ef3052595aac84026615065882ac49e2e5b1705ba85dd43dfa0ac104fe85b0458ea1f91061087ef43f02082f0fa4838e4dc660c3b223185e6c4c5a1eaea78bc341c3e0e1e9b042d838ec14764d4cad8bc200418020e3d049e8214c3ffe61f50706824d412060e210f7e82b043e06172131a6827443f7a1f810ba487abc14464385066c9ee743fb6082d050187f4c3d3a1e9b055494a32b42f169b0f4d87f6cad5617492f7587d22842f0beb048d82e2c2d560deb05259505ea626408cb20bc7ffc15320af72c0bc3334e666408ca40bc33b4ab7a235123c687e4c2f266dd504898344c10960b73119e59f9e2e921f490578823c4bdd63b2b29355cf9e6ca20ced0b8582dcc3fd61f930bc98244c1a26315caaf3c20acbe3a0a2aa2f3c7d0c1bfd79e78b4d8e31c2e921f49233587b54bdd561e78fee827542fb97ee78b7688d448f1a0801058a9aaa4d4ba510d0fc0986f41a320e191b28930342e163b3105b988c42b9cf09731400837741a4e1e9b0fed8261c144e1f49069687bc4182570e786669c5d2a1cf172504f75839ebece0b1d060e834fabecf1f77040e823da9ecf092513765dd9e162a1fb706928ae728ecf0b15048983794a74d6b6785448d044be8e6d830f7695ccc176e09ff05ff9359e7b82375b15489959e7ed67a2728b39a9cab2cf6da70fcb5a59ef44e375b33199459e13720db91f4a9f99ea8666e66af33dd69c102d6e67848d8346c16360b730bb9823cc10961f8b04b5836e413723ed52833834e284cf0cc906fc97fd416616c678600833242f621f49042b5919e3e8609253c33d5d4cdb0558678f4c8cd748e694867a9e99b60ae0cf174322bd5419e10020e3d06d0838e42fea0c030fde53e9e162a0a730fa1824947b822c693cbd83734157e78cb22ca54e9e14ba0ab2b1d3c30041a1a090d04908b31adb4f082d2ad39d69e11865f46aad3c2c54c34e08a50b6b85c3c3f3e0a5f2f638357aa34f092528395869ed38e6a27202192c9c11860b152e5382094954e652706679795414e63b6ca553c2c541c7a0dbd0f9b827fcaa4e6d82ae53dfb94ee4e0b15071e9a29c2f7a16b705ff829cc935968a7b2939229e10020b15071e836641732179905878333c124a798cbb93c2c541c7a0dbd0f9b827fcdb060a73269352c9e824e0b15329387cdc13fe0a730ba19b60c9a4f0b15049290bcaaa4f0a7321795949e162a0853046196d1cdb060d530b5b82ffc124a4f46a093c20041c7a0d9905cc82c3c149e0b4f046187ae4f44f084b1dad8292ad44f0d612be39889c998e2800b113d209c18a658450b4d82e6c66ba1e9b0bcd824c42e760d3b0b9398d1c1ba548278bae9611413360b9b19ae8366c2f360e31055d8e084ab8d57c7b9e38293c169e0d8f066785d0c11da6c0cb9e3df71cdb8e0bff20639e71afb8f09ff3fa39e71adb8f59c70739825ccb58d55c78664834ec168e5346bce3c5d0cdb0559c7846196d1ad38f16c3045b8393c2f3e1eff058a837fcbd8f0a730ba199654ed8f3dc11634823b4162a0925203956b1e958e72c7202152b1eb98e72c78fcf8297c2d3e0d5f0ba19831ab98f0c5306e99331ea24a1726ba63c2f5417ce0c8f0f8f82b7c2fbe08df049f85d0c11da6d82b063c23b4989940c7a19882ffafe8f5d3104ff57d1e3e2e1697377253d1e14e67f72bba3c33241c920cf11f12829b2f68f2197066456d1e3fa27dad370383584ca8d534792d2820f2c68f0cc9062987d4c1b3a59b50fae832a415ca4280b2a3c3324162a7047041285e54124a3f6b048f8df2c159e095f2c2285a6c17361f9b0f4d85e6c10b61fdb04c3834ec1d0e0acd1bad95984b08e087f0fe687ed43de217f506a4824d4141225a505965611e3ffe0cad0416837b2e08f0b152fc38257cada20a73347957e1e162a093d06299161c19fa0bc30be187f0c116e1ef706ff9611414e60b9b0bcd85b347b824a07051785e14a02a79b306d75161e100208c9058a92c1c3d620db1052b87c04176e1f970539823b4b08a0a370b4d82e6c66ba1e9b0bcd823341a620931071887eec17763c3d047582bac16e608f30bc5829ac12360a4b04dc836e412b232172b8382fe4c30a08790bac9d7641aae600d046b55c1e1c7a1757159382f4cdf0a0d3d069c52c1e1c7a51071f4a8246c1a360b1b05b985dcc11e6084b0b9587e2c3ee6096b04dc836e443aa0acd32395441e159a61079ee08dd6cd4e57e079ee08eb44ff656e07858a9c81c14ae1f0f0567829cc11da0aed04929c1ca940f321b335d5c81e162a4efb2c039901c116e179f06ff829cc11da0aed38395901e162a730b0539882aab00f73fb380382b34abf57007858a822dc2f3e1ef706ff829cc11da0bbf1ecb9c4c4187616cd1ee085e6c7d6a76731e405cfee162a08cd2afd822dc2f3e0dff0539823b415da5072aafdc2c54e6160a7305db82fdc12be7ee51f4a8f704170a17851f5a87ebc4d2a0d2ea77dc2004162a0e3d041282e542f2a169504928fdac176e0dff04af9fb94170a178505668f7046eb656610fd7834bc4e422b5505d18fad411d60ceb05b985dcc3d561f6b05f58246c1d160deb044d82c8cdaf67bf90bfa85db42e6a0b350fc087ef418720cd1100d5b5ee10ea0c753ac688f241b222304a2bdc7bb4ba59797b849e8314c3f460a6307318258c1ac61e970f5b85d3c18be083f0b7f831f41afa08d3235d82afceb76407b38dd82c54790217ff0bcd829cc2e86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b046587aac3ed6091b064d85dac14960d0f229e82c2482c60b8ea077c32143d327d2eafb7c2c543f4a5974a7b7dd5344d2a55e7204e8212c7d2a0b730f518352c1c460d232aab9cb3466a2211caeb7c3004199217b10fd882d2410ad656f8bcd82e6c8e69796f858a83154c15d696f85449aabc119a269d1ee08b1a41c220a991e1e9ced4f01e08eb067582bac16e61773047985e2c3f96091b05c585aac11360a4b0fff82bfcad566615046483324162a08530fff939ccdc660db904dc9934c3d5e52ab3035820bc3fde0959041c85dbc3dca17151a8082d942f360d3b045d831ec1cf60c272f57832a415520c510478820a484ce0d6905f28208c193a175307199044c1c72233caf57c2a8c16d20dd10bf2822142e6608a32e0987c0c1a716aafb0ab87ffc8d561fff0708833347b824e733719998543d5e52ab3472820ba895f365133675e2be3ffe173f220782bfa915f3a1b0f515c2be87ea7068a857c3734131d60af858a87a546ca20d192d428cb545ba9772f84dc9f99c1b71672fa7398fa5412360b1b05b9823cc10964c5ca997c2c541c4a6966a197c2a24d7ad7d2fb86783584959e592f068f82c7c12be440f3d678227ab25f0b153e17838fc199e0b9705db824fc13fe0bff04c29eb3c2d7e7a2f04669ad9cb38d7a2fb9de85e6c173658451a0885b347b82375b32b35f0be10020b1505399e0bc2f020c8f22079eb3c1d1d782f871e980bc177a0c3f22079eb3c197d602f871e9df3c137a0bdf22079eb3c3e7d77cfa0e79663ce79e4bcf3de7c20041302440f040b52f3e682243ceb9e7c20041702440f041b50f3e162a55cf220792f5c1a4a09852c0b5573e10020b15071e85f543faa0b5f0b6693154130a1eed3fda5073e2dea7acf35829cef42f3676cf8b838271cb8f966cf86769bfd414917acf86e691cd444e273bca567c2c5413320867052b87c3c151e094f0fa782b3c881e0a7304c78af84124a1f4307089233eb02e0876b867c3004162a093d3e278330413320867052b87c3c151e094f0fa782d041cfa177d05679103c14e6098f04c282c54124a1f4336c19d53e3ffe0aa306e68c95c2f3609070b838271c1986090d057a820b4195a3c3d3c07833347b8273b51634823ac19d60aeb2b3082dcc2ee608f304f685e2c842d7c4f840082c541c7a584f06cc82e64199e0a732aba91fdab09f0b1524c79663caf1e1fdf071f82d7c2e8609853bc79fb9416ed778f8b669355aaf1f0b1529c7829cc881e081715f08a0346822640ea9c7c2c54172e0bb704ff82ffc12be16bf056682614b38e0a891a089359ab31f0bd52a0785d7a931f16f528879ea3c921e668f27479da3cbf6a0ba6a747d7ed417ed768f858a829cc8d1d668fafda82dda8d1f6467058a5ea3e162a0a892387838fc172e0bb7049f827fc17fe095f0fd782a141b9a32570bcd82e6c2e0e0cc71fb58333479aa6f0f204e9e03c99aa7a2704dc5bc3e1802093d05218c22c8ea6090ca387c2c5414e6730f3587c7d0c961f0ccd2fa35cc3e921e430f068f9383a861f0801058a838f49c1e17d50fea820d41bae09df0fef832bc150a70e6a487c3004fc1e093ca887c3004127a560f3f07c30d4146a6b05198a5383e7ed61f433c335583e1b9a3257214e99f8af41f1ecd3f2b8cb5414d6096b05b582dcc11e616f305f98222c15e647f4ba07d103c199d540fa207824fac81f730b355e5103e2dea400ebc07c29ac12d60b730479823ac16363e951e1e5003e10020b15071e829cc2e867bf706cc82e648fef4f67058a5efde162a08530fff91bdc3f46095306a985a5c132e16b704db87d3c14be0c3f04bf87bfc11fe6ef704fb85a64fb5a0b6d20639755cc44e098532935bbde162a0d250f76926343d326d82a37bc7ffcc1ee16c30f8b8325c3e6e0cb704a787e7c17be0a7f0b7f85dfcc9ee70670b7b593de162a16993ed682db4fe8e5d573113826149a4d60f7866487ffce0ce72772d3b999dc8eee1729213b85cda8eef4377048b9f6b411da0aed056682c54130a74b6a1bbc2c543ffe4277058b85c5c189e0d9f0f6f9f6b415320b6d047682bb4130a09252f3b9b9dc159a5956af3bc7ffc8d556e7785669cedca96e0b0d3245599de3ffe0af7067b909dab4ef1fff0f4f909dc133d72778fff824dc166e4277a5eb87a64e0ee09e704eb8223c3e3e0e5f06bb980dc162a098505669b69ae0ef2be123db82e9c3f2e0df70bd3825dc3dee0857301b972dcdb0547b7aadb93adc2d6209a70f6b9e6dae76f0d613f0354ede18a61fdb061d88d043d36179b0bae8349c7d5555b784888369c3dce79b785669313415da76c6a4dbc22c4e36f0c530b6d8376c3d36085b069385d1caab94eb7af9b9e2dc856e5ab705eb82c7cf96d5ab7b95b87c3c2d9a5036b95bdf2dc14ae57f5281b50ade159a5f46be5bdf6b4b96f08ed057682b34e96f51a7058a552de41423eb53cd9512debaae5b46bc5bc24f415fa16fd0f4b87adc18be0acd301b9ccdcf2f55f37849e82334bcce4337057e85bf43d6e0c5f262682db49f4e733786b082c54124a6106a19bd10dcd06e0ad5140082f741bba0d27059385c9c114e6d830f4d8366c2f360a5b047682bb43fb609870fc382e6c16766a372d1b930dc3e1e61a6ad1bc295cb2cd6a378600824f4186a0a35071a829f4e98e0b2d3ba39739a986f61a705c79ed1cd69a5072a21bc24f411fa0cfd281b5a0de806e1f0f058f940dedb4e603785b693132806f0c013beb83304989a0b6d2da35df5e162a6bd705eb9f6b411da0aed28d35af5e123a6da6a5ebc20dc102e1f77045f830dc131e175f055f8327c182e089f0b4c82c54130a0b15376b87b54124a635705b69c6ccb08a0d3132b65bb5e199a5cd7056a8a0041a4e1727045387a6c2f360a5b0fed82e6c16765845048e973f2b9af665d140698d5c16da4bb521ab83584b08a60b31ee085a6c155e1e9b37198f0f417f60bcf047582bac16e608f305358292c460209b906f79c38c3fca322d04b758d5ed9166d82a1abdfb94a24a73bcaeabca004998e) (ReplayFast.packedGroup 6 0xccd16e4609073d02535efe20c5b5c2e1e171f3fdf671063e860b96f620c32142daa1ed5046ab510568836b0f05cb7510618020cc9058aa5e042d620d29072b85f5c18820d410514838a42f6e09250fa182e142f0a1f5705ab82c34164647a3363387f6c10760c3b0f4d8366c2f3608db0bad8276c1ca22164cbc0f86050f020ccf0fa19229b0f031fff75c085c5db7030d9f4dc0c5b7cbefdeb81860083324162aa9810448832442fce7a0f05c285e142e620b6704b38276c1bb60b230bcd8216c2f2e0c3b0ba3824943e860a3d23d1832742f4e1f490666903d4f1be0d590f7887d9b53030801071e9fefc2faa1fd5041a85c7ce1cde181840087ffc1b020b8106d385b5c166e9e81a34782edbdd031fff0466bda041b9a1736fb40c2c54130a9680eb40c7ffd4d0196818fffb1a054d030dcd04cf71a06162a1fff0fe8943fc1b9a177f058b85c5c166e084f06cf85b7c15fe0a73327f82495da021f4339da8f70458d23c3d3c0795984efea08eb067582bac2dd60b730bb9823cc19e60c0b0bc58352c11960acb06d585eac18d61f6b05f58326c10160b8b06e585aac2ed60deb0f798292c1c560e3d0fff9934ca82e35937d80981ac82c6446304f6830e4147274a10fde7ec06162a08530b8aa2c042ea67471054e9012b16030e3d042987ffc196608b3382e8364ccd722993057185f3413da5cb90fde7b4063ffe176f3aaf82bdc15321f250fa1903d4e76a3ec11e1e9e03cacc2696f330a823ac19d60aeb0b7582dcc2ee608f30679837cc2f160d4b046587f2c18d61f6b064d87d2c2d56086b0bb58226c3de60a4b06c5838ad0c021eaf29559bffb0c030801071e8214c3ffe7a1d6c00b70042ea647672231830e415720a390fc087ef41b82323b0501827b4c9d9dc01858a8214c14a6f40105dc9dd4c4869f4018400838f464ca0c050fc082ae414720dc10fde88cf41405d801858a8214c2e2a09e506f296d4c49821753119e9da2c2d3a1763051c9318ccfda426322315bffe10020b15071e8214c3ffe0bf9303585ee42e2a1fef1a8085e6c1a7659ff0ba982f941966705d0fc085b441382174d13ea85ae2b3ff080104648332410a61fff05298248c2fca0b690f7487bc419521f490fed820ec3d360d9b0b4d8396c85fe082f24069217285ff0c01062882cc413a20ac106ec87ad4164164ff848d82c6c16e608f30475825ac6c663c3ca87fc7ffc1b9a08fea07fc2c54184a6fa2afbfc2c543ffe677f2dbf829cc15fd677f858a87ffc124a0afeadbfc7ffcf41e6d7f057b82bfc3e8664172f2b9c55c137d6d7f8fff82a2415320aff060082c543ffe1f43372b826fcda1a0ccd3c078f0f4e76a40f50475833ac15d60b730bb9823cc1a9608cb0fb58246c19361f4b0bb58292c82c656ab303585ee4f5561eaf330a971ac2e2a0ab106588274415220ac11f9a93d34105d7fbf858a942fc167e78bf06e69397c128e0b470ba387a6c2f36085b0b4d830ec1bb664bf3d0787a6416fe09250fa1952fc19ee0ccd207a8fb04ed561f490ba48eb342f0a0b850fe785abc16462b55213e99a4c11d60ceb057585bac16e617730479833cc11961eab0b558292c1b1654fd37d18ad92a97f755f05bf592fe162a0a7305bf5e2fe1b9a4e5f04a387a6c2d364734a85fc332418a6575f04d283694174a092906698327c199a0b15359f829cc1abd6b3f858a8357c3e8609252c0b835dc2d3240f506e683844ca7e17250f77594fee07e1ed50bc282e14139e08af15aa99a4c11d60ceb057582dcc2ee608f306a58232c3d56091b0b558292c3dde74df391fc5e6c168e0c3d051e83174193a4c62b61fc200411920b150f6082e443f02082933608228413ca0904b81fdef7c17f20c010f779d37c2f360adb04ed832c42fa209090430914f2f7bf08af1e1e823ac19d60b730bb98352c3e9617b938ef829bcd6da09db065882ac413a232e506cd820ec3de21f48b8efc7bbce9be179b04ed8391c196209d1336f8273c16465f6eb36fcb0742d36099b0f4d8366c3fb60d07070387d242e920b090b6e9c85499bf092d197a5d37e17360c3b067d8a95cb0f978df840099a4cce5e0ceb057585dcc11e616ab0f798292cf73a0de1045085ae2aebf5e5f29af83734162a4b5f04929197a96bf635f34af9197aa6bf5d5f2aaf58d7e68225817232f5f57ef2de4f6eaeafc2c541c4a465f3aafc7d0cb02d555f8f4c9657cfd3e468f3c2f5657e2d7e695f8fa1909da92bf1fff0f8f82b7c3dbe6b053bcf9db3abcbf0b1505399aa7a9cbf0cc9062985c743e3a61e6a32fc5ffc127e0dff362f5a97e3e864a5f8bff824fc1bfe16bf070e9117af8bf16bf2e2fcd044ba596c5f8f4c82c548f3e16f504c29117ed53e785f858a83734ff3e082506128fdac1c225c0525b65fe7edf3e699f24335be7e8e6a0b9b3bcfc5e6c2e4e2801385751e7e2d7e2be1354f9767c1ac23411288382c541c4a44b71fb55767e162a341136c19cc2c104a0e2506128fdacb80a5b46b4cfc33341b9a419f0bc29b2141a5d419fab4f9fa7e8e6a0b9b0bcd85c9c50027068ab4fcba042f360b9b0b838331cde1d6a9f858a87ecc2f2a3e95048d82c6c16e608f30425823ac3ee6096b06ff85ffc199a1e99196a9427c99a67d2ea84fc5e149aaa0d2ea04fc3004127a1fff06608216418b20a59072c8299c12ae088f0fc78313c1a9e08cf052082d041cfa177d058a9f87c823e734d058a82b3c14e6440f04c782c74103a08772f2b82e3a823f1f4305675f87eec3e50af220782b3a9c3f3eb53b975d87eb83e0825046a83354162a0acf05399103c3e86098f36c19233c1c22754eae0fc2c54abde1fb305aa87d543daa09d504b9839cc50020acf06939103c3d36098f05ad85b6c3f760bc704c283324162a0aa3049287d0c161a17230f7c9e434181e609d043b8384463ca0ab10fd483942abdf0b150567829cc881e098f2077824943e861e993e979b60c1aaa178505c287fdc181e0b233d7791e8c10ed7aef87088333441422b5505d1823ac19d60aeb05b985dcc11e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95116e476446159a7fd0cc88c2d7daf420dcd787082ddc3ebe0ced5708835848e6a36a505cd832bc5faa179b3fa28a004726670aed708ce4cd8041ce11a207b18443ffe1fd70f6f85f7c2ebe8be1507071847b4220d37073fa2f8557c1da118fffac8442e6e0ab7061bb5e84eabe0856d908c7ffd842208bf0b9fa2f8497adc2118fffab044bcaed7e10f7b87dfc163ae760d608c38f5ffc2478d11a8bc04590220bbf040eb9d84d5527ee767708d944dbaa4c2d51b0956f4d999c811c5f09839dcfc1f0118fff87dfc19fe0d9f04dfa2f8415ee0a1d4df07ff863ffe0b6d5950bdf843efe0cff4df0a2f8415edf7e18666ac6857b41d7e1d3f083875cfc3f9a175b069f863ffe0cff06cf82bdc3e860d1d4df0ea0841ac2696ed5f0c35fda1c20b3ec5f0c2c543ffe0a890692bb784122e178f056f831fc14fe0d7f6ef0c2cfc1c3a7fbef6f0c38f43ffec1e106de87c5c3f3e0bdf0b7f82cf4197a177f0f9f87d0c40ca61a92819823ac15d60b730479835cc12166dd5067683735e1c20dbee0f0c20041c7a9ee106cc87d0ceecd9ee18fffa4b84162e755ee770c38f42e16088b1b9a82dcc11e6084b0475827ac3fd61f7304b5826e4c9a6cae10bfe87a8b95c30e3d042987ef4190648af06c964b863e86755f0b7382f9c3d2e08172fa3823343d32f0e1050b833b5c9c20ad5070eaa084cade70aef270f13841c3aa820e270c35848e6a36a505cd8359c2f360b850b938a0041c3a7d2ef870c2074b0cea820e870c245c126e1e9f4fb0683863fce1fd7051fafd83fec30a8f204f6fd8692be0b1d0bbb67d863ffe0d3751d0831fb9ec366cd7bb063d86989a78aefbb0c2e5c176e409f0bdba9d83cec30ccd5ed069d863ffe0b7f057f8357c8cbe508d32ba66d86caea465ef5b0d257cff7dab618fff85cfc2ebe08bf059f830dc157e8560f1b0c2a5d3cc1a361848d82c6c3e360b73047985bcc1416084b0fb98322cb7e98d61858a931342ebe08bf059f8263c102e098542b0d42fc16dae96105cf93134113de96195f09f6b4106e1f3f040bbf984162a0bed12199f17c14e60d252f2b7f986162a7c5f0539909db3cc30c01066487ffc2e821f4104888224419221f2906d387b9c2e2e0c9704cb8365d94c20b6d262683874182dca61858a8261548c208cd05668305d97820d61058a85e5c14e609250f4c83844891a17a72f2b8385c936e178505c28259cfabe0b66d230efe84881e1796c230fa1843d323eb529979b69c1aede861858a9aa7c6eb6d061154883894d4e5d0618f4c90cbc17ede06186e687a64b0ce6d830676828db7f430cc940d08b1a50f421729055b830ddcf4208576bd0c2c741c22a820f3d0c2c541c4a755f0bdb61e8717420c17045f82afc167e16bf3fdfb468484ed8ba1c8d0ac685b34283a1073f835fd47430cf7058e9fefb0743bda105b6ada837b43093d0629aca850b420bc30fe1821f412fa1ef70b4c838441b9a7a0f7c10a8a830b43575f7cd0ea0841c220df6ecd0c332411520a9706cb85e9c163a0e1160106c6875e820b14e8d0c2db51d4191a18bcb82dfc1abe1e99252f60686162a0a730bdb85e5c2d7e0e1d5750eca8515425e5ec750c2c541a4ac6a0db50e9a8417ee6575058e9717b4d43440f364571a862f260bed1933890cb7543440f05bf76a863ffe1f7f067f831fd8042173ec550c39fc1afe7fbed950c7ffc1b3e085f072fbf10345431ef73cf3903d586421ed505c285e141b5e0a2f059199c14162a269d33498ad5484fa08eb067582bac16e6177304798352c11961eab048d87d2c2d560a4b5d9087c542d2a0c250fb78307c6a02179b056d8276c168e0c3d0400b9c8411f20cb905ac8fe041209e721840082a441b22173114709d55b7643672f361fbcc8481fe1f6f060f9c8fc6a01f321840082c54192a1e95047c82ae4aa79c32186ff87d0c4d3a8c210faab44842f36fe2106d78f0f4c9fe73b53c07b788411d60ceb0b758307c16e617730679a48841a9608cb0b558362c145e7a1d2a7e7448615460c3b0b838271c3e9284210ba47f88613b60d3b10167788615466693047582bac2dd60b730479833cc1a9608cb05358246c14960e2b3d0e8307d24420a2f207f87dbccfce3501051d85e6c10b650eac910c30046dea2681056085e6c121209db0ba482ac419621fdb06289a63318430aa31e408d86c2f366aeb0b838271c3e928421866198e9bf0430825741087bdc2e4a0c1ef410dd57c1bfda821862987ffd804216d306cb836dc19fe0dcd0f4c9e5eb80431fff7740b5f04114a0ae70f7387b5c161e0d1f04cf87a64ed1e095eebe0c38f43ffecbc105de85ef42d2e099704db8297c11fe1e993b4782ffb97830e3d0fffbb704137a0dbd0f8b8325c196e1f9f0bbf82c5413fe0a730f4c91a3bdb830b150fffbfb0414e608551f4a82c6c11e6096b6ce085b9c13ce09d77e208367bb383d1c10bdb8333c1c7e32d5258785e5c176e465ee8e0c7ffc162e1717059b85cdc109e9b80ff60fb10457c20c01066487ffd698209110448832443e520da7063385f9c2e2e0941756082095158217a70b928339bd5830b157960838951583755f0bcb7cb062f4e16990f98912342db609db06ed87a6c2f36085b0503830ec2e0e17470fa4828f4e36e4cdeda60c7ffd688284c1059b85cdc109edb80c260c30041992a9410b5885ec43f62087105948395c2fae0d41071487a642f6e0b1567a082b5450020d270f4d87f6cbadeaf4186929d57b9e830b15049287d0c199a2c69071e8214ceabe085704a487f6c10760c3b11a087a6c1b36179b046d8311c118e0d2706c38276c2ff60b4714d0832c4193a17d13c07993fc174608eb05b9ba504a76e0e373ac885b74e9220dd50b9987ef4467a17a5333e85d4bd2831725056b6a506162afc410f4ca8504199e1f4304929d8ccbca9a1418400838f504821fd5041a8375d14822e811f3985e6c173609070b8383334855273b5046489a7499ba0caf303a835341052095105548d57419618a41940090aa41a4e1e9b0b6d832c412a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9e6148e88230daf420c16c8e8eab442f4de1d1858aa074583a3083f756860746162a093d6b6882bf43f4616ff04c2b094411860abf6bd0a5b43ada32be14fa865b4755a20df6f368c2c543ffe091104d38219c162e08970f4bbab46130a9f50d568c2c543ffe8cd10bf385f5c151e0cdf0b6f8377c130a9150c168c26148bcec250de68c2c54130ada50ce68c2c541cfe0985606873346130aa0d0c668caf8541a284d1626885b0c192e0cb7772871347f1a2c250c268c39fd81a1f8d1ec6887d0c2f6dd8d1a2f382c543ffe90d10b8b82bfc14e6440f0692b078321a31f430bcbbf14341a3094f204f703463ffe0d17069b831fc1afe9f51d3a88245c126e178f066f82b7c14fe097f61288230dbbc1a7518400a6d442f020a4f05a7955d584a19b51871e8214d92a20bbd04318318c2d2e16b7052f830fdfaa20cbf220782ffbfaa30b150b7a82ffc14e627b3541083584501a62a906c987fac1c360b730b79835cc2e160b0b4ca8b5e8413ed9951a25785efc1b9af0e0e4a8c200522a209810f8ba710584a19151871ebd944137a1f3705efbb9442dee8e516bd087cfbdca38e51058aaf14413fd8e51a207827fbeca3e6510b8fb09443e860d5ef328e6945f4a2da510461b8943f4a3080105c0b69461186c250cd28c2005e4a20b81612887d0c176df251c92890aa43d326a5ec928f0945c4a30b154128838fb84a3ec51462860946124adc50fe28c357c8cbdbc518539a2f83b8a30b150539b9c43d8a30cc904548319dc6c18c51858aa5e4414e617951f4a8246c16360b7304798212c2e561f730bdbafe44199e7dad05b6a8144176e0b9706af82dfc8cbda0518fff82c5c166e0acd270f6fe463ffe0aff2f2a82e5c1bfe0bb75bc88387556c1b791d750828fdd6c19791858a87ffd672216b105eb824dc166e08b779c8820ddaf42e691071287e5be723440f05db6ce4618021fff6ec882304134e0e570b9bb8244881e17b6eec8c314d1b221ed373488a0341bfd8d91d2c885e3c15bebaa155f0a2f8416fda591858a87ffdcd22899106478213ce81e0e8f6bd0838943f6d8991858a99dfd03220be727fa8205daf420e2505d3606471d22ab612207a3d8416da598f0bff83335ae218e918b7a8a0341abe0b150712a6d83cd231fff7948a724418ae0c8f04278393ce81e0e8f5f88b5e8517c21fb6f948c20043ffe0a8105f382c5c112ebf112207a2f84f79ed7a105d36724719220bd70befb9c457e218c918fffb124416dacf614b88b9c441c3a0b36e248c7ffda12216d7059b822dc3d6e0bb72207a5c4550420e11703087e5ba123e71106ffa8243c1230ccd5fd068246176ebf1104cc8219dfec1bf118fff82bfc2ffe0b97071f8333ccce6eb6105b6b3d83ae233dc1423065c46e79ee7118400838f43ffece1105ea85f543faa08350beb85c7c19be16df06ef820fc3d3299110b7aa7444119a4d5705bb9755ca1ce7174ce88f644416da1eed3ef882ddca76e335d2eab96114e26271b7046a82b341962) (ReplayFast.packedGroup 3 0xc37046193133e4630b150fffa40c584621fa37568823fb84630b150fffb30c42efe16df04c2b09443e860afee618c2c5583a2e8314218b90c42deebcd0f218ef344162a09857728610c6162a2be14fa8837dd78a217fef418c2c7560621f3f055f8d0451ac1b031a20785ffdada190318b618377c3dfe82d1058a600c6127a0c530fffb9b4537a20cfd0b6187b4c13a60a97055b8377c3dfe1f7f5ce882c5579a20985612887d0d36c19bd1d5e887e3d39a1abd1858aacf4517a30a8f0fa7b334367a30c010fffab744118217d70b9b832dc136eb9d1042baf345af420c36d6e8c7ffdb3a2177f047f85b7c3dbeb9d1057baf3443ffedaa1070885cfb73a30a894668767461802e1d10fa085f9c132e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb1f0f4f8267c2f3e0c5f6a988227c881e095eea98c5bd412be1f437498b5a043d32f0e1054f833b41c3a6d82f498f5e8412eda931858aa00c416dad1310433a2f43a2630cc95f18822a42fce0a974f3087d0c2f2dbe31860083324162a1fff7918823042e5209a70beb85cdc196e09b7651885bd4163a17b7042b829cc1a4a09850fa1b68439463) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fff43988266418ce0e5705878213c1c9e174f756861cc611920b150fffb4cc42d6217c906d38295c166e08b70f5bbab43a6631fff54988229415ce1ee70f6b87c3c1a3e) (ReplayFast.packedGroup 0 0x162a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 77, 79, 90, 110, 113, 145, 168, 193, 206, 213, 248] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h77, h79, h90, h110, h113, h145, h168, h193, h206, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b55 b56 b72 b84 b96 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
