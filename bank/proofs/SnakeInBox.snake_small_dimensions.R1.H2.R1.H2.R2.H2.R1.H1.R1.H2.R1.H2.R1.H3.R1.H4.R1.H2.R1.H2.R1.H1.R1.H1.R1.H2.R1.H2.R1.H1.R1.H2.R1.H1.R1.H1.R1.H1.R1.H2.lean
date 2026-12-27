import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,true,true),(45,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
  (∀ z ∈ ([(59,false,true),(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H2 := by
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

end Packed34Bank.R1


namespace Packed34Bank.R2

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
  (∀ z ∈ ([(11,false,true),(59,false,true),(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,false,false),(59,false,true),(59,true,false),(45,true,false),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R2

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (leaf 37934560485379) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 110512261111943) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 1155085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 119690002524450360552145028))) (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 122109330011298504329281668) (leaf 30238650343447))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1253401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 121506572230805)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 1351717))) (.fork (leaf 55528894308389) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 1368103))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 129966536164050399005032590))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 134702322573461))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362575929) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 97926681079912863791333380) (leaf 112713432342661)))) (.fork (.fork (leaf 136616439954784637960077444) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 1646665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342860))) (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 62128917192783) (leaf 62128917192781)))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 135804653084887) (leaf 142056975131983386175389846))) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 119311441666201) (leaf 1794139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (.fork (leaf 146289027247455171178430628) (leaf 61029942616163))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 128108608430249)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 135805189939383) (leaf 66528440393833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 1252872095844639916863203786938) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))) (.fork (leaf 141304224768221) (.fork (leaf 69827243729007) (leaf 69827243728991)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4210967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4243773)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4243797)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4440461) (leaf 4440469))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4407711))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4489665) (.fork (leaf 4440517) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440525))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4407767)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 13422362635) (.fork (leaf 13690830859) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 942091))) (.fork (leaf 1138803) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11543085075))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 942099))) (.fork (leaf 1204339) (.fork (leaf 10200834072) (leaf 10201030680)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 10201292824) (leaf 10201489432))) (.fork (leaf 11274616867) (.fork (leaf 11543085091) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13690830883) (.fork (leaf 13825064995) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1925155))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 11274838056) (leaf 112161460944936))) (.fork (leaf 11275034664) (.fork (leaf 11275231272) (leaf 95669054717996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 112161729380396))) (.fork (leaf 11543470124) (.fork (leaf 11543666732) (leaf 11677425710)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 11677687854) (leaf 11677884462))) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 12214558774) (leaf 12214755382))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 13422362691) (leaf 13690830915))) (.fork (leaf 13825065027) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1925187) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 13422518344) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1925235) (leaf 469803011)))) (.fork (.fork (leaf 738238467) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 20341569134595) (leaf 20341837570051))) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21442020302851)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 92919001325701))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))) (.fork (leaf 17043571204103) (.fork (leaf 43432789794823) (leaf 113811198697607)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 46730922074117) (leaf 46732801187861))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238247673863)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 48929945329673) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 1946378251) (leaf 6107160603))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 10671595675)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 88521223397517)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 103914386186381))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 34636696870935) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357615247) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31338833174537) (.fork (leaf 31338833158153) (leaf 57728185999369))) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 90068884532266470469812234))) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))))) (.fork (.fork (.fork (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 31339638464533) (.fork (leaf 64325255864357) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787))) (.fork (leaf 134702322573477) (.fork (leaf 134702859460757) (leaf 134702322458773)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 35737953443865))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 136902151184567) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592289) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 55530505183301) (.fork (leaf 55530236715013) (leaf 55531042086981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 125907840344261))) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821735768226848834) (.fork (leaf 127007486189767) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 57730333745221))) (.fork (leaf 57730333745161) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107668906181)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 50033081294923))))) (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 59928551710733) (leaf 100344827885064449117683724))) (.fork (leaf 114912724082885) (.fork (leaf 130305886871749) (leaf 130306155323589)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 52232104501263) (.fork (leaf 100948774286038799349235726) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 122609573945543) (.fork (leaf 114912858267791) (leaf 122609573945487))) (.fork (leaf 122609439694991) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (leaf 140244250521373594038632592) (.fork (leaf 64327403610181) (leaf 48933972254741)))) (.fork (.fork (leaf 64327403610133) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 136903762043081) (leaf 136903762043033))) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 139103053652125))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 140203773452463) (leaf 131407143362735))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 151125025714356761367576756) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 141303956300021)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 8389615731) (leaf 8523833459))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 2072701) (leaf 68727732084797))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728959) (.fork (leaf 140204578889967) (leaf 140204578824415)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 4243715) (.fork (leaf 4309251) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4260105) (.fork (leaf 4227341) (leaf 4260111))) (.fork (leaf 4325657) (.fork (leaf 4325659) (leaf 4227357)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4276517))) (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4260151) (leaf 4227385))) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4292925))))) (.fork (.fork (.fork (leaf 4260159) (.fork (leaf 4227397) (leaf 4260167))) (.fork (leaf 4260169) (.fork (leaf 4342089) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4292941) (leaf 4342093))) (.fork (leaf 4260175) (.fork (leaf 4243795) (leaf 4276563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4276565))) (.fork (leaf 4309347) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))) (.fork (leaf 4243829) (.fork (leaf 4325755) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4260223) (leaf 4440451))) (.fork (leaf 4505987) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4424077))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (.fork (leaf 4473241) (leaf 4538777))) (.fork (leaf 4440475) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4440499))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4473269)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4424133)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4538825))) (.fork (leaf 4424141) (.fork (leaf 4489677) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))) (.fork (leaf 4424145) (.fork (leaf 4440531) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4522461) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4424165) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1335435) (.fork (leaf 11275427880) (leaf 11543863340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1597579)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 13825564750))) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 1335443))) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1532051) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1990803) (leaf 11275624488))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 13423108168) (leaf 13691543628))) (.fork (leaf 13825761358) (.fork (leaf 1794211) (leaf 1925283)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 12550733864) (leaf 13087604776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (leaf 16308830248) (.fork (leaf 12550766636) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 14698250284) (leaf 15771992108))) (.fork (leaf 12550783022) (.fork (leaf 109962840309806) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652)))))) (.fork (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 1597627) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 1990843) (leaf 13423370312))) (.fork (leaf 13691805772) (.fork (leaf 13826023502) (leaf 1794243)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 14698479688) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 1925339) (.fork (leaf 1990875) (leaf 38119047188))))) (.fork (.fork (.fork (leaf 38253281302) (.fork (leaf 38656098346) (leaf 38790381618))) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 40133034092))) (.fork (leaf 5210681) (.fork (leaf 43491762747) (leaf 5390985)))))) (.fork (.fork (.fork (.fork (leaf 5472915) (.fork (leaf 5538369) (leaf 5554845))) (.fork (leaf 46176444995) (.fork (leaf 5636775) (leaf 5718705)))) (.fork (.fork (leaf 46981849669) (.fork (leaf 47653020231) (leaf 47787254343))) (.fork (leaf 5898951) (.fork (leaf 48458424905) (leaf 5915337))))) (.fork (.fork (.fork (leaf 49129595467) (.fork (leaf 49263829579) (leaf 49935000141))) (.fork (leaf 6021709) (.fork (leaf 6177513) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6431319))) (.fork (leaf 39034206347267) (.fork (leaf 40133852209159) (leaf 40133852209157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 23641312026627) (leaf 15944596496389))) (.fork (leaf 29138736029701) (.fork (leaf 46732801122309) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 48932092846089) (leaf 1946378259))) (.fork (leaf 2080595987) (.fork (leaf 121506840682651) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 97318121824421) (leaf 34638307680279))) (.fork (leaf 100617327796375) (.fork (leaf 136617030286625992909299906) (leaf 121509793849541)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306155323533) (leaf 61028197523471))) (.fork (leaf 122610110881943) (.fork (leaf 106390194929471084095537184) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (.fork (leaf 149311710749391465442033838) (leaf 113038991888536552793096246))) (.fork (leaf 4260121) (.fork (leaf 4342045) (leaf 4309353)))) (.fork (.fork (leaf 4358525) (.fork (leaf 4473221) (leaf 4505993))) (.fork (leaf 4407703) (.fork (leaf 4424093) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4424189) (leaf 10201686040))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 13825064971)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 12550602776))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (leaf 16308699160) (.fork (leaf 113263388508236) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 13825171534) (.fork (leaf 120295719893927177464438922) (leaf 84023517546408279848181778))) (.fork (leaf 88520954912905) (.fork (leaf 135801968418983) (leaf 135804653068487)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 135805324288227) (leaf 147498100659037338362216616))) (.fork (leaf 140204310192311) (.fork (leaf 4309261) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 136350717116456) (leaf 136350985551916))) (.fork (leaf 136351119769646) (.fork (leaf 136351522422836) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353133035596)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.holeEC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 4 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scCapC 13 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xdb805b90cdc826e006e43d73075c035c86ae4157005721cb9c1970097218b9045c005c87ce60f3807390d9c82ce00ce7874e034e40a7219380939009cc3c701c7206390d1c051ce02381c39061c810e060e41073001c0fec83f640fb037b3e0bd803d90eec83760176433b304ec00ec87b641db00db386b602b6405b21cd80cd9026cc31b011b200d90fac07acf03ac0dac82d6406b03ab20d5981560656412b201581e59c1cb00cb21a59052c012c871660c5804590c2c821600167e1f980f9903cc86e602e6407330ecc06cc81664333013320199c3d301d3206990d4c054c80a661c980c99024c862602267802607c641e3207181b19058cc06303a320d19028c0c8ce091801190f0c8386018643433050c010c8706418300833e18180819000c87fa03fa40fd30df405f480fa43bd01bd3817a067a413d201e81ee90774c0dd035d20ae901740e74f06740274863a411d001d21f6983da01da436d20b680369c3ad01ad205690cb404b4805a61e680e690334869a029a7f01340e34831a408d030d20869801a07ea41f5207a81ba905d4e03a81da906d4816a066a4135300d40f5483aa40d503553c155005521ca906540254862a608a800a90f9483ca01ca70d94059480ca43a501a520529864a024a402521e280e29f03140d14828a4045038520c29810a060a4105200281fc9c1f900f921bc905e401e4877260dc805c90ce482720072787b203b240d921ac80ac90164c3990199204c90c640464e00c81f4907a481d206d24169301a40ea4835240a903293f04a400a4879241c900c921a4982920092438920c480449c3090109200490fc407c481e261b880b8901c4876203627816206624131201881e890744c0d1035120a8901440e44e0c8804890c448222002243e130784038486c2416100613e1d080d09028486420242402130f04070481824341014138082070241812040808090004c3fe01fe207f10df805f8f01f80ef8837c40be033e209f1807c07bc41de206f01af1c15e005e21cf106780278863c608f000f10fb883dc01dc7f86dc02dc406e21d700d7102b8c32e012e201710f380738819c70d380538809c438e018e20471861c021c400e21fb00fb1e07b01bb105d880ec076c41b6302d80cd8826c403603d6383ac01ac435620ab002b10e58c1960096218b104580058f87cc03cc40e621b300b310198c3a601a6205310c980498e01301e310718818c068c4146301180e18830c408603063c106000621fd107e803e886f460bd003d10ee88374017470ce804e8807443da01da206d186b402b4405a21cd00cd1f81340634411a200d01f5107a8c0ea036a20b5101a80ea88354702a80ca88254402a03ca20e5181940694414a202501c51e0c5004510c288214001443f2307c803c886e44172007238764036440b221990099100c8c3d201d2206910d480548f80a4072441922049018910448c01203e220f1103880d88e0b1003110e88834401444322304880088878441c200c23c3420142202110e08060881046081000110ff083f801f870df005f080f843bc01bc205e186780278403c21ee00ee1fc0dc035c20ae101700e708338604e018e10470803807d841ec381d806d8416c203601d6106b0c0ac032c2096100b00f30f073003308698414c004c21c6183180118430c208600061c3f401f4207a10dd005d080e861da00da102d0866802687c03403d420ea103500d5082a8602a01ca106508128062870450005087c841e400e421b2182c800c843a420d200521e1920092100908788038840c430d1005108088438401843810806084104200201fc107e0c0f8037820bc101e00ee0fc1b800b8219c104e000e087b060ec006c10d6082b000b070e600660813043180118200c187d003d040e821b400b41e03401d4106a0815006504128300a00f20839040c80348382900090438820c4004410c20c108000821f8107c003c0f86e002e0407021d800d8102c0c3300130201810f400740e06801a81054080a007204190302400c408220401003e03c1e000e021b0105800180874060d0005010c808240004070f00070081804340014020201870003004080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a9105bd82f2c090e0ea3022946e56370213e889cac10041ee615e5032082fdc1e5e056f057782c0435220a7b073d82dec09960acb05e5816ec0a8e0fab05dd82b1c090e0b9303098182c1da60add0245814d41faa0571024e82e7227cb10850bfc477960b220b048af2c4914084612a50d7247b960aaa05a307f746b961efa0f730eb28154c16a610e58d48815ec0b960447056e819ca3acb0f230a62810041efa0f0d023b82a3c0bbe0fbf082283cec097604cb0565839ec160e0e7d05be82e4c1d7a05b30e9c45a960a6e05e1055b44a960c2a17250822812ec15960e7b096245c9633d20f7d07b98154c1ea604ff05e784b141cf60b7b056582f2c1776048705c982c4c0cbe043d056e83a541e2a0b9d028f83b7c0b6205e10e4244b1617660b7c8e62c3a440ad114c58d48863161efa0a7b05bd8132c179604fb0243859122a8b1a0505c9465163a520b7c88a2c141c31120eec8b22c120c1fc60b928922c114c090e0bcb05bd86a42208b040107be83c34151a05ac89c2c3b241ee60f55026a81832230b0401076483f840c220fac8942c2c9416c91c85824487c143a020f488842c13440a611f0587ba8109424091b05830983af4176a0b3307c98152c0a0e04cb02e3468160c26060a8902c14e41ef11c0587e38155c16ae1e588802c13e434e204848bfcc3a441d511bf9820083b241efa0f73030983f8c152619b9053d839ec16f604cb056582f2c1e960f6b05f5813ec0a8e04bb0563816ac090e04830305878a409221c49074885e640a8205310754850a409ea052107f4466e61efa10b9024183e0c17061d39026583cec0a0e15d8885cc13ec09961f89096c839f2267305a3020f474e6335216688a9cc17b415da04a107a6478e6094605230241468e609fa056705b3869641f8e0527027383b5c09f20f79076c875022bb30f7d0a8c82e4c0b5a0fe307c18120a25b304ab079d829ec0c620e9108e483f8c1526142889acc127408b91d5987d982dcc1e2a04b288acc5c440af91e59854e82d722cb3053905bc469660c02056705b383f1c0a4e04e7031384ba22f330f7d03318586408a51d998a68815f22b330f1303058181c15960b468b4cc141c090e04cb05e583dac16f614d105be47c66081a14d107c9857841ed51d198f70815f22a330a7b0283839f416da0b928b0cc2e0c09151a1987be829ec1cf604cb0565813ec0976048302b183eb227d304f907bc83ce4264119e989c0813ec099616e9853d86a4235d312f1027d44ba63da20b408e74c2d041fb20a828c74c3dd4084a0625058f45da61ee60a7b05bd8132c17960547024384d223cd30ac10598459a61ee60e7d02de82db41f5a0f3b055d8132c17960f6b02a383b1c3292060a8cd4c3b241ee60f6b02a38182c1cfa05bd05b683aa40b5a0669055d8122c17960ec68e94c29ec099604fb09c0444a61f4205408f14c3df41fc60a93024183e0c08d91429876483df40b7a0b6d075482bac0b960efb024183e0c0b5911c9876483dcc1cfa0ebd02de83aa41ed60eeb0265810ac0a0e04c709a4c2e4c1ec6060a8aa4c18d40a091949876483aa40a6a0b7d0549816cc09151c49820083b2416a204d1095847e2609da0e7c8bc4c12ac175604cb02158151c150e0f7d07b983e4c08a60fe303098602229131a7105bc4622609960eba8844c14b415920b970d84c2c9c0ccd130985e582dec16f915098ff8815f232130fdd05be4442614f60b7b026582f2c09f60547024386ac23013048303318182a3fe30ec907b983dac0a8e1dd10754457c608020ba10330815023de304010230816840a8112f18265873c614f60b7c8a78c2a641d3205a88878c172c0af60b7c8bb8c3dcc15ba1381022983e4c16e6057305858162c0c151a71820b8109c15cd1c71874a851c614f604cb027d85144296117b182e582daa3763054d02ec82bc4084115b18300813e41ef205d9025c82d02356313810fa844ac61d520b1102a0452c61efa057b05bd8172c17960f1b0243848c23a630f7d075582eac0b96042b078d82a1c24630e7902bc8114c1f260fc305a18120a2fa305ab05e582dec33a11dd185de8182a2ba30a7b0ce8c3b7416f911d185d4816a23da30ad9027c45b460906060b077d8172c1e8d14d187648146416320ea88fa8c3df41ee6045307c982d8c09c61951824182f8c0c151e51824c818322ca3109107834694628420f5a8928c3a6c15960aaa8a28c3df416461d108828c29ec1cf604cb056582cec09760f2d07d6466460c620b310310815022d231ee1027d46a4615ba0b7c8948c29ec2dc20b7a8a48c15ec0ae6109182e58111a3e230b7d0b88c111c362305cb02bd44c46093a0e9c8e88c2a8c0905151182e4813241592060905b8816a2342305c907ba813cc08fa0b6902d483bc4097a0b75055a83a2c0a1915e182658141a33c30489021e813223dc304cb053d45b8609960bcb027d8121c268114e185ec8176415060eb905a045d861db6045305e58121a3ac30f7d078c83f740c1a0f5b056d83b6c099605cb05e5813ec088e04870241815cc0b860f928ed0c3df40b3604fb024182b0c1d8604448d50c64041dad12a18a50811ea39430acb07c34528615960afa8c50c3df40cb604fb077283ccc090513218300813f415b20ed905a0878861506162187938129c0bad1221854a83f4c204114218265813ea304304330810c2dcc1d4a0f870de0c2b2c08b513c187e38139a3b830505022983a6c15960b068f60c114c0c860b728d60c132c170d12c187e98120a398304d707e383e9a3183041307c9811140a0e04cb02cd44d0630820f7c8ea0c3ae415051541827e83e8c17460a828f20c3e4c2c830f7d021683f341f1a0bc30241461061f26045307f18158c09051b81859c83de227030f7d031183c8c09051981876483dcc0a7a0e7c8b40c3df41f2604530c408150c21011881826e810b22103048305e1813741f991b0187f682b8c08a51d01833382c9c0bcd1901829382d9a22030ec9078f83a7c1d511a01820083b241e960f6b02a083efc1d51) (ReplayFast.packedGroup 6 0x14e1027e467ae25e2065a88f5c7c441f651eeb8fce818022dd719bd020046bae1d92196b075483dac15d604cb02e5812ac0ad60ecb0eb5c2cc433c614e28cb5c3b2430d6057d0c2e82dec09d20bcb02d58538a30d70ec90574817a435c517ab8d8983e4a375705a3023c44eae25421b128ed5c29ec093a04cb02dd446ae1e5a0bac8f55c29ec16f604cb05e583f6c16760ebb02438524c17260ae3059644cae1ef20ab9025c873a2325705950f15444ae0c76042c8f15c10041efa1c9302cc82e641f320459032c812dc081e04af027782bbc1dde048105fe8180c29960b6107dc879f41e3514cb87e7844cc1dba169907ba83dcc33e60b7d053d839ec16f60f7b0c318132c15960bcb021583a8416b605bb02038151c1d360ac702d58176c093a060b0911814d4085e060d031285c2c08a60b0b0d9a45c2e1eea042305498122c2ca604d302e982c4c0a5e0e75022a813641eca04f9027382b9c1f8e0427058b83c5c164a10a28cf9c3e4c1726042305be83dd41ee60a7b073d815ec1ef61863026582b2c0b96042b075083a1c0a8e0e9b022d82dac088e05db03058488c0a6a0b0b0217818341d4a06730312814bc096604e5022a813641e6a0f6507c4813e40b6204e7057383f1c084e0b17078b82c9434f9113387b982bcc1dba1ed305be870ce1cf60b7b07bd82b2c1796042b02f583a6c1ff6048702ed8488c3aa51ed38764813d408d20b7d0c16829ec0996046b032d83fc416660ee489a9c3ea416611d5387b98183408960b93096683b8a2ca70f75054983c4c0916058505c283ad40ba606310597814bc0a220b95026c83cd409f210050273869b40bf11c938c49867422927153902004624e14f61d13026583d2c3de11b1387b983e2c1f791d13820083b2414f6057b05bd8132c0b960bcb07a582dac0b560b310a7182c441f5205410590816222bc718e305be4678e08020449032482c8424f91ae38a71811242f620eaa8a71c18740a6118e3853d82dec09960bcb07a5816ac32c51d638984816aa2ac712f107b54658e0a620b31081684bf22cc70f73030583c4c2b86176905c84618e1d920a7b02bd82dec099605cb05e5811ac16d605ab059883ea439991aa38d74856b2254714a3075183eba29470ea3075f867a221470f75079a813640ac91b23827d83bec099605cb053d82bac3b311e2387be8160c088605048911c10d4152206048a11c2f9c0c2e17ac8811c3e9c0cce0fc7059382f1c0bce15b08ae1c138c2a9119c3820083b242d060fa903388664225870fa905c84730e1efa0f73022983e4c0cc60b0b05be8120c0af605c302e587a0a22870f6309ee4790e1efa0afd03218490e09660fb28e21c3df41ee604fb02a382df43ea2060b02bd848f40b1605cb032187a0e088e0fb28b41c10040cba056902e08193229070b7d0b4c829ec1cf6057b022983e4c09960acb02e5816ec09f6054705ed82eec0c76049d0c01c10041efa0f730b20855f409060be3030583d8c16160e9d05ce82f040c9912fd820083b2416220fa902a082c841711177d876483dcc1f1605e907de455f61efa0543032183a723cfb05cb02bd8674234fb04d90332449f61d8205408e3ec29ec0af60b7b083ec132c0b960bcb027d818ec090e1e408adec2dec2a1119bd82b0844a2237b060b0f5ec427439e116bd87be83dcc09061c5d027d83e2c3a3110bd82b183d8c32a1173d827d8132c0955133d87b98182c1dc60547026582fea3c7b0e7907e183e4a347b109d0305448f61cf6136d05bd450f616fa1699073d8114c15960ffb077144f762d3204528eeec4e741d9115dd884882dca33bb0f7307c582e2c1f26165102b944b761ed60aeb07758132c0b96042b028382e1c1df604c70bb84557614f61a5d0a3844576095614210e984597621e2063a8d2ec132c1e9615f08e2ec3df42da20f728c2ec11243f9a057c8fcec13242a220b0905a044e7617d20fbc8ecec3df41ee604fb02a38182c270a1bb5056d82d0c0b960f1b02bc44276099605468f8ec18040b9204d7076b8175c1f8e0527025383e9c16ce0f270564813240a120f090df6816a23fdb040905e88106237db0b7105a044fb609560a7b02be817a40a6111ed87c983db41f9916ed87b5813ac09960acb053d811ec1f7a0e7c8fb6c10d40c19176d8f5a82df236db04d90b2c44db615960bcb07fd8121c1dc604528f36c3f7422b206728d36c3f1c17cd126d856b83b5c084e0527028b83f9c2f5b0ef905a246eb61d220b3089d6c126433591dad85dd82e722b5b1e3907be466b608020ec909aa876d42f9a0f810220812c415620f290254850b40bea0edd07be82df41cf618c50d6a84a4415960b8305638122a285b0edd0c16c3e24205b0b7d0fe6c6c4416d517cd876487d341f9204290d48839ec35aa0acb029a817ac259b0fb10e624733617120649058a83fc2219b0bb1055247d36369a10750ce846d361d920f7d07b9841341e7a056f0cc084a441cf618c5056583e0c097605ac8826c3df41ee6190d059b83cbc0c061a91053d815ec35aa04cb02e582bcc1ed6065b07438111c2a1a0fdd02ca83b4c3a1b04b3033945436162a1d748c86c3b241ee615f507aa813543819120d826585742381b0595030685ba41db604cb05e5813ec090e13810229457d61ee61cf50d4884a4435aa0af30dfc85da239eb0401076483f840c2219d107be8631415fa1a188ebac10041d920f7d07cc819641e5e056f0754816d40be20ae48c3ac132c34011075873d82b2c097610448ddac4e1428a217608edac3df41ee6055305a9860d23d6b0e7b089a83a72356b060107ba813f4084a04f907bc83ce416721ce88d9ac3b741f6219d105ce839ec226b0acb05dd478d6162e0497029283f92246b0601077082b841681183587ee816543e2206728beac2f1c0c4e13d587e38149c1f4e0b670cf087b560b9214f107ba46b5629aa0f72896ac14540baa060c8a6ac29ec16f604cb05e58151c090e154489aac515427291d5582008141c150e04cb021583d2c1756054105a8814c228ab)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cb07a585baa5043169907c94c0860b2a06729010c3dcc1ed60eeb0265810ac0a0e04c714e04cf061ee60a7b05bd8132c1796054702438a7064802060a98e0c18b4380a05969f60c3b24177a13be9b60c10041eea0f7d032082e641f320459032c812dc1dde0bfd0301867fc50023d411f2081314084a2c4103178cd061f6a0f5107c24f5061eea061505ca81154165e052f0a8682f5421993e4187b98910415e605951d20c3b2458820bc90769854343a192c41876487f7c1d51244187ba83dcc0c1605950edf82f141d4220811a0082e4c0c5e248102a58183416660b2f0ddf815d40a721f050c6f8139c1e4a0fc7059a82f9c0c2e0bf9020283be40c62065102a2492061d9204f5053a870cc1d51208182e483dd41ee605e302c58112c0c2605130772818340cde062f0597815d40a721d470f828637c09ce0f2507e38185c28460f4505fc83f4423a20b349a00c11d40889240185628144c1f2528018bef857fc1d92059502b9812cc2a1a0bc90fef457fe2cfe0f728cffc108c3afe16fe8f7fc3b142b8516ff82ca815cc16e6137f0a7fc3dcc15e6058b07c983a4c1d8a0ee289bfc51fc1ee51d7f87b982f141f2611430305859fe0b161e3a8d3fc15cc16e6058b0a3fc3b4c0c15187f820083df41e1a048d05e646efe2eb60ec889dfc64ac1d511dbf876482f1432d6192b0754848341ed51abf8cb582df414f618630c3a462fe1f62059c885fc14cc0c151f3f87b9829ec0af604cb02e58151c088e060b05c5815ca2c7f0f7305be83d8c36351c3f85e28603a287f138102b9460fe0b8a14510ced47f7e178a192a8befc2f141f251bdf85b3868e40a4e0ed70aa04677e1f6a060c88efc18042faa1bcf0cf046b7e1efa0fbf0cc085a44090518df820083b241efa0f73032082e641f320459032c82cdc096e0bf702b782bbc1602048105fe8180c1f9e052f075182a5415ba12cf0a1787f3c35de057d053d839ec1ef604cb0565810ac1ed6059b02a38116c0bb60ea90cf7813d41faa060b0e0f810cc3cd91c1f87ba83dcc0c66058b0222818bc0aea05390f8284f043c6919ef87b9818341d4a0a750c3746bbe1d920f730ad783aa41ed604eb07758132c1596042b02b583e6c1eb60b8703358131c20de060d07528192c30df05d30305441be1ee60fd5030583fc41716112f07c4456be1d920f7305f482ba4177a1e2f030587fc4168e04cb0565815ac1eb60b8702c383e240c1a04b30897c12940ce51e2f87ea8174c0c1a0ea50de08136a285f0ec905e48532c3f9f04e10878814aa379f0489033382c9c0bce0f79027c812e4157213b705a044b3e1d92164f05ea82df41cf60b7b056582f2c08b605ab09a982a92329f0a910911849441661164f876483dd42ac60ea90a078132c080e054702e382df41cf60b7b056582f2c16560e9b02d582cc429c61085032883d440bd20ee903178598c0aea05390f828139c1f8e06170f1a83d140c6605e302a54503e27da0ec88c07c578c35d5100f820083b241fc20ef7059885cf4270115f7875183afa33ef061d0e7b447de2a8204d709ea83b5a35ef0b59091044bde1e3219268e7bc1264270a19db0d2e83d6a3eef15410b10848d236ef1d470b93810fc083a1037021c812e40a720b9f0562841dc159e0f190f93441de3daa04990e9b85adc0abd13b78300813f41fb20fc1054187304169116b782ee83a8c152a138507ad82b6c099605cb0b838111c1fa60b728e9bc1804204618fb027383f1c178e0b4102ee8449c159e04f10db3440de1ef204e7057383b9c0bce0fc702138149c164e0bc707b382f9c092e0f97026b83f5c0b4e0ba7020b83a5c08ae0f5705eb82a5c0cae06670e5381264178a136702e483dd40bba1127056787bac29ce1a97025a816a40c120be505d282d22352f060102e483dd409fa04f30249811f40a1a0489020a82f9416920b4b023283e9409e20f71028582d04342205a905458157415661fed020c82a0c095a0f1d02e88130c0bf20b4d0542811440cd914e782e483dd416ea05a907b886d9e09120b4889b3c157c20ce0acf0f7583d74152a0ea309c282b6c0b960447021982dca20cf0bdd07b081254270a0f5b056d83b6c099605cb05e583d2c16d605ab0eb54729e0c321ed5056782f143e4f0bdd089345c9e2b8e0acf078c82f140c3a192787ee8449e244e059509c0869442709122787be81654270a1d61056d83b6c0b960bcb02238121c3d8115c78f6a81874238f0bc5086382f1c1f8e04e70c7d8157c093218468863c5d1c203605e68ba3c56c40abe04990a834751e0c0204fd02b382d9c1f8e052702738189c1dae132b027c4611e09fa150705e383c9c1f8e04a702738175c3e0a0f7905cf810e415720a83074185c1c09960f5b054a84e122e0f0f7d027d87684318204828a83c3df4152a138507ad8136c1db604cb056582f2c09f6045b024384e041f26043d0f758199c164e05e7027c87c140ab20b9f07528104c258118fb827e813e41ef215b105ec82ae43c411d7b8300817240c120b0902d482d041f221bb0893dc18040b9204f102a483dc4168205a9025c82f4421b51dbb820083dd4084a062505cf83c7c166214e30788815440a8118bb87ba83df4084a062505cf83c7c08260b630241464ee1d920469059a478ee0b2a05728b1dc3dcc39861c4303058158c17c61d1a881dc29ec16f604cb05e58121c1f261c4302294676e15ba1b5a88edc3e9c08ce0fc7021382c5c1e2e12848a6dc2f8c0a66054a886dc3b3415411f5b876e8133a2eb70bc90c9546d6e08020f7d0f2d82e641f32131b053c4796e1ee6185b0a4183bcc0be60e950dcd4616e38e21980882dc660438fa0f7e8bcdc7b543dd51b9b87be84e141eb60adb076d8132c0b960bcb027d876741e3604870f1e8120a213711ed09d5859022e370bbb07ce46c6e347a0a7a898dc43c41e351d1b87be85af409060f930af0813ea2c370f7d07b98154c16a61fea8a0dc172c089a112a880dc6c2433c11feb856e847aa2fd71f1d0aa046fae0996065b0772477ae0c02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fb031d8121c0bb60bc509c283e4c1e2a0e9507af82fbc5552242908fb810fc2dd616409b9cc3df41f26045308f683f8c0a76048305e58191c6ac1253985e28c44458720b7c989cc84442a821aa10f6a4b8e608020ec91d6c83f840c222fd905e28ff6458730a7b05bd840ec09960bcb027d8121c39853fd99ab4815f25fb30f73188886a4434320bf5053d839ec0af604cb05658172c09f60547025d8111c230a0b730a1f82c2c217d3ad987be83dcc50b216991aac8a6c435220ef505fa829ec0af61f3f02658172c3646054702e38111c0c160b730a6d82f4c0905355985be829ec1cf6057b081d8132c159605cb05fa813ec68b13a5987ba815d40a7225e10936855043e09345982a383fec088e3ee8942cc3b4c42420b7d05fa8eda25f332b99075182f145e22261095ccc10041efa31e905cc83e6408b2048105fe8180c1d461699110c815f414f60e7b02bd8132c159605cb023583dac17d60fdb07438151c1d360ffb031d8111c099a0fcd05e283dcc1f2604530d3f83b2415ea05f5078a82fc474320ee30911818141d52043107f44e8661ee60af307698490a44330f731ef482fd415ea0f93022983e2c4fd20acb05a38182c09c6221093f4c2e6c08f606070bbe83e141e253de985e28114c73d204e313084e7a63e7e0b7c94f4ccf0416f931e98d5182f1444413ee987b9850fc16e60ed305e9853fc0c1532e98586829dc1d1e05af1a74c1874178a2b689c74c6a44171a0a7b073d8132c15960b3b025d846aa76d315dd02bd4ada65ad20519058c83fd47f912d698cf48c4826ad30ec90314888a409560bab0265810ac1f7604fb054385e242f552a6987be8651467521981030f815ec16f60e9502e582f2c088e048702b982dcc1f2605c305e986b7a6753040107648fc84735204b107588928273533aa9074a82df40af6103b02e583b4c088e0b729d54c2adc62412aa9853d82dec09960bcb027d8121c545124a9820083c8c0c4613810ed082bec0bf604cb0565810ac09560feb054d8146c17360fcb0edd8b8a415260f05028283d041eb12e298200811140c8a0f21031c4a8a608a618bb07c9488a608020ec907f0810440c612429876483dcc15aa0ed505878e6227f930ec9096e83aa26f930ff50a68819cc57931ac107b54cf26080225c907ce819341e221e6892e4c10040ae20f11026082cc243930f7d07b982ab41fda20c902a983d4c15ba04990d48839ec15960bbb074e81634087a10889064c126453123589076483dcc4f120f55026a82b541daa0eb7058783cbc1f9205290d48829ec16f60f7b026582f2c08560f6b027d8121c0bb6138105e283dd4270a1b01074a8440417de06250d1c8471a4f13040107648e4241f020b2905e289fc456e1358985478177c721139898dbb82fba5313056f07df8660414f6057b05bd82b74099605cb05e5813ec088e048709c082f141eea0f7d0d808114c1f260e9f02b186b7c082605c3022f850fc1f8a0e9508ef8187a4a1319451f904e42677e2040107ba83df4178a37f105cc83e6408b21a91073d815ec159605cb074d83c6c5fe2042f1ff88f1c41f9d3ff1874a86eaa5fe30ae30ef24dfc675e227f1888486a4277e3040107be83c34151a0e8d07808d7c615ba25f185be839ec15960fab025d82eec175a059d0748815c275e3040107648adc41fc2041105bb83fb409320631025582eac0996042b027d8151c150e138117084adc61eea2c7102d184e0409f60efb02658172c14f60aeb15388534474e213391e3882a7a74e30fed0d484a9c61eea050f03078f1c60c4a11de9638ca1c41f1e0fed024c8c44250e32fb1024c8187415ba35e097d8c3fb4622214d107b582bac1dd604cb02e5810ac0a0e0efb02638c6c253630fed18884c6c61fda1f1917908114a5d632dd1078c8f2c4178a0595105882d8432d53cb18ce8829ec1cf604cb056586804177618be9058c3b241ee60bc905be829ec1cf60f7b026582b2c08560beb024d8151c0b8e041b074d8156c177605db074e816741da60eb3021987fc40c160f590cb5829d41d12060d02a583fa432760a930289810c415f20b0495e8c3d440a260631020282e4a5ba30ecf1fa88bd44098a049902d183b2416fa0e7b02bd82dec159605cb05e583eac1776052b02d583a740b3a04e10598810cc48213f518f7283dd25ea3049902d183fbc7b22043d08ef8137c1e2a0bc505be829ec1cf60f7b026582b2c0856054707d582eec0bb63f91024f83dd40b3a0e9d02d88134c08660ac905af83cd423b53f9187b9816741d3a0ed302198182c0ae20bb50fb64f6463daa056705b3868e43a8e0bc507e38149c093e04df02738189c1dae04f907bc86ad43bd60f9f1c4882d7a492305cd0afb4e2461d6a12d502ed810ac1ef60b7c9788c3dcc2d32045307c98138c0c2611bc9188c114c16c6045307c98138c0c260fe30e2e4c44615ba3f209088c3dd40aaa17ea9708c114c5e420f929308c3df46bc20bfd0301888462d32045307c98e0447fc1241187d4815c270230f73057983e2c247a057c9ff0c3dcc267a0b0b05be829ec0af604cb02e583a1c088e1d589af0c888445c125e182738179c1f8e0b2705e38159c0cce179a9b70c4bc41e5526e18200818c416620621076848b8659c22d611fd04b3865ac230e09a70c141c090e04cb05e5856f261c30b7d0b4c829ec1cf60453026582b2c0a8e0bbb12b0855f428792d618ed582df26ac30f150f214958608020f7305be85a6414f60e7b02bd8114c1f2604cb05658172c0cc60b0b027d82f6c1776063b0c0183a740982064c9fd0c3dcc7b420b7d0b4c839ec08a60acb0585876b27b43169907be8114c16fa0e7b091e82b2c0a8606430b8d4ba861efa0b7d073d82b2c17b60bbb02ce82e741e86064c9a50c7284177524a185be839ec20760acb0769876b27e43272105be4bc861efa10bd07b949c861efa0f73053d82dec09960bcb027d8151c090e0453085e83e4a62430add1090c2df42d320a7b022983e4c099604fb02a3858ea444304dd05be829ec38fa) (ReplayFast.packedGroup 6 0xb7b19e082f2c78ca048707c94e3b608020f7d056e85a64419a1a91053d839ec0af60b7b07bd8132c159605cb05e5810ac1ed6059b032d82cec0b7604fb020383a1c0a8e05c7059583a6c08b6055b05dd83fec0a56044702d58176c515a0595175689154161a0f0d0746839fc0afe0f010540817f40806204d1fc683e4c67823c649756c10041efa0f730320816bc09de06031b60892b415e63a409256c3dcc7d82060a9456c10041eea0f7d116683cb4659a0b9907cc811640cb205af027783bbc1602048103018133c09c205550764817241eea0f7317f882cc429c6042f07488189437be0ea90f6a83da41ea204e90774816a42cc60af312e68108c08a63565075682a54093a25f092e6cbb340c1a0ae5059a82cbc1e4a164e9766c3c54152a0b2f029783dc4439132cd89c08c442459b040107be83c34151a0e8d078083a74086625f09066c10041eea0f7d17c682c341e1a0e8d0781839fc0afe0f010540817f408063f8d102683e4c0bc6304d1c3a83b3c4802381102aa8f1941f3e0bf9078a8109409be043d1d2c4c1360b2a2a149026c108c5d613f8d876985db25f1b040107ba83df41ee63e5505cc83e6408b2065902d7813bc1dde0b01024082ff40c06046f03378dfd4084a06250317810bc741a05950be88ef14377e390d1b868182c0c6a19df1be24dc360a8e0b47026582b2c14f60b9b023d815f43bba27e902224e4360a263401023a82e6c0c1a0acb15e8813ac58813a0d87648c1d470ea05131a008166c173604cb0565818ac153604eb02708488c644937f587ba88cd4099e0555183a8e1d46dea0f15054a82cbc0a5e3b250c7d8108c480227f903174dbd61ee620b502118fdd40afa0abd05c58192c159a043d18e0867ac1dca048905974fdd614f60e7b02bd82dec1ef604cb05658172c1796042b07958166c0cb6055b07fd814ac0b5605db027088204166214e305c98d0041dc604050768829d40c19387587b98aad40c153075876483b4c16fa0a7b073d815ec16f604cb05658172c179605bb059583a6c17b60bbb0295816ac3dfe064d027084d6425860b30955ac151c168e04cb0565818ac14f6047b0270815f4281e0fbc905ac3b241ee6045307c98984409c63c6514328f0d2466b0ec907ba83dcc0b2a17d11de286efc52aa2fd5029781154406a045307c98984409c63c651e1ac9004678220210305815f41d520be917f2480d6084629d513ea4bf560866047102d249f5675aa0b7d053d815ec099605cb07b58196c1d0e04471d204a7561eea0f7305798ab540866052f022a8eb5625e228d4956ac3dcc46aa28d50265829ec170e057d05c58c08251ab0f6b02cd8196c0a8e05c70ce887fc41cf60acb02ad8910246ab0f7505ca82cbc2ba20b3305da86faa52ab045b0565839ec33a13e558ca28eb625cab0f6b057583bac099605cb02158141c170e0efb026389a9248ab0a7b02bd82dec099605cb05e5813ec0a8e0447024389a92572b34e51d328d99462ca2e65056e8ba542bee0ea307d78aa540c3a1944974acbc541f5e0ebf030e8ba12552b0ff50a6883dac15d60eeb02658172c0856050705c383bec098e3d64978ac10041efa041d11728190417320459030185a6408a60f930231812641ee63c151b0a83c2c4ac936159ab2898445e222a159e328cf0473d2057c9e0ac18540bea0595078a82a544aca0b2f02978b7945f312fe587b98151c168e04cb0565829ec0afa0f8b13f44b7961eea1a910d808b194678218e902178e3a40c5e04d9079a814440a721489074248b967d4a187f024c8597269cb0f7d07b98154c16a60bf307f983bdc169e04ff020e83a8c0bba1feb11e283eca7acb0faf075f89a926acb2c651932495962286261102718770262cb056f07df8fa941efd2e6585ef8f7126ccb040107c08ae9274cb040102c089e9264cb29e914108f1967b4a0f729632c15b42d3229a507c94e19615c61dc09432c2a441d920bc90eb18db8453d226e093d2c2e047d4a057695d2c100408823ea505c74f696734a0f8b02c5852440af939a58acc83dca534b066f0309886962c7e19ac9f52c107456892ea582e6818744c4926a587be83dcc287e138105b98c2940c16053302c58120c0c8605929852c3df41ee60ad305858120c0b8605929d92c139c15ce05e712f083f1c084e0b2705e383a9c0ace0aa7033387b5424f61d7b05a44989609322225056e89422644b140f07544889608020ec91812812c41d620501056e8ba82604b19e917e2480966bc2169911884bf1615ba2e389be2c3b242dda0ea89de2c176c08560f7b0ce848f16579214d09ee2c3b241ee60b5507aa813541daa0bb7058783cbc155e05df059f83cfc097e061d19228bd14084620c50fbb84bdc159e043d189c48316087e04dd17424bd16668a043f026e8fa145d092b4582ee8a912668b2d45024c82b7458892d45897b82b3c0bc2242907af83c543ca20f5b0265813ec27023a45856e8ba12548b0ea317424c9161eea0555097b82b3a588b0f75021281894173e0f1f15c2818341e2a0a9512548ba124f0b0591057184142570b0f5b026d83b6c09960acb05e5813ec1d36048715148788c3b413e85824c84a8a5d0b0ec907b988fe40c7a053d059e8102c1eee0af702278153c1ede053f053f82bfc0bfe0a7d053d839ec0af60b7b026582b2c0b960bcb07a5813ec17760447024382f141efa045307c9855f4090605c30209815cc3c76045f030a83fd41e2a05cf153482b7c4ff20f7f0b758416a4ff3043d02f08c4e44bc21f0491fcc12647bf30ec907b9894e416aa0f55026a82b541d6e0bb705878123c155e0bdf031f82cfc097e052902f98a3e4159e0bc508934a3e678f23db9075082f1433b60bef02f0810fc38fa057d153c8183462f204cb021d8141c21360f9298bcc3eec09f60e8707de8dce41e0e141b0eaa4a9e61eb60adb083e83b6a78f30f75030a815540caa0f9505f78157c1ebe05c50ced86bdc3042138505dc83d6c099618a09edcc6a4414f6057b05bd83dec099605cb05e5810ac1e96)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa8902aa82b746f92161b021183dd421ca0af502fa83c54152a0edf1e61810940c4a065f02cf8d70c35220a7b073d82dec09960acb05e583d2c1f5605eb05ed82eec0b5627850ce18cf226b870b13056882df414f60b7b026582f2c0c36059b02d58121c5c52063107fc82e4a79871d470f6a87c440ce60f1508ef83b7a61870bcf078c860d27e8704011e218d50c66860b81030e8e50a6687040117328ae0c08822ea49aa1c2cdc17ee2b829ca1c10041d922243074082aa40932222902558132c09f6138117e24890e5cca26249e21c3b241ee6053d02b783efc0c3a0add053e829ec099604fb09c08ba1277070fdd17424ae0e5cca0499020083dd41efa061d17ae8a4f40c820b9907cc811640cb205af027783bbc1602048105fe8180c667a0aad1d3e8adf415120555056e83dd44c0627fd02118550453d23565026b818bc0bea0f15054a83f1c084a38650597814bc09ce1b6d02174980e1d920f73057983d8c2d320b9305be829ec20a204cb074883dac0b36040707548cd041e2527fd821e83b241eea38750d48829ec1cf6057b05bd8132c159605cb05e583dac0cb60e9b0295816ac5fe204e1021782cc40a620625074883aa414ea04e907a8818bc372a25e1059782ccc0bc92b7d826783f74377e357d1a708f8726afb0f73057983d8c2d320b9305be829ec09960407170e83c4a74fb0f7507b9815b4275a1a91057183d8c14f60e7b02bd82dec1ef6042f026582b2c0b960bcb0215818941ed6059b032d83a1c0a8e05c7022d8156c088e05ab02438176c0c160613075e8d0041f26062f02118c2f4099e0fdd1ea08f902617b0f750249811f40aaa1b9507738149c0cae0b1c999ec11bc0a3a066f056e82df47d3a2b1d183a4a4f677ba3e3d109ec2b747ca93e3d820083df41e1a0a8d074683c040bfa040305df814740b7e0add18f68450c6fba1a911af882a5445d937dd82ca88bb435213bdd820083df465d23f5d078681234151a0e8d073f815fc0bfa36dd07ee85a644ab936dd87ba83b3c0aaa22dd056e8c7b245bb28dd07cf89fe409be1b05056e8c57251bb0b130568845141f253f5d856e8b9725ebb38ed132e810041efa0add0b4c8b9741e1a0e8d02fe8957663da0f9303098c5761ee61ebd1fc68182a5cbb25ed0ca2880924cbb040107be819041732045902d7813bc1602048105fe8180c413a0add07648e274433a1a91053d815ec16f604cb02e582f2c1ed6052b02d58138427ca0b3090cec2df47d3b0f73053d839ec35aa04cb05658151c1ff6060b07718184c1d7a1eaa9c4ec3dcc15e621a5183a482761ee60fdd0b4c8847415e621a5158ec67441da60a7b073d8132c159605bb05ed82eec0c9a1310908ec6efc7c3b3a1d0ce84b8761ed6059b19a08b102743b0a7b073d815ec16f60f7b026582b2c0b960bcb021583dac0b36065b07438151c0b8e1ff1022d8156c1ff6044702d58176c6d8125ed988883c8c328a31ed820083df4161a0f0d0746839fc0afe0f0105408813245db) (ReplayFast.packedGroup 4 0xea11da9c168c33b52b53934987d6c0bc205dd07d74b54e63260fcf134983a8477262e5302f08994c1f5d2e538267816543b7d2653875183b2416fa0a7b02bd82dec099605cb05e583dac1fb6063b02d583aa41f9a053102688133277270ec905e48653c532605e107d783a8c3ac61bad13084a64e325604ce98c9c17140c3a0e9502d184c6c08f126939249818f409ee064f05b7818fc08fe0bff1a744924e1d920f731dd18b44c0a7a0f770227815bc1f7e0eff030f817141d2a049913094b44e54260eb7058783cbc0bbe0f3f05f7817140b460e950cfb4984e0c3a155d073e4a84e1efa0f7315f18154c16a60ef705a78147c0b460e95023982e1c09960f6b0a68818742c352be3820083df44ec60f0d0746811dc151e39e3820183fbc0b8a05a3074a82b74093222e3076982dcc69420e9c9171c3dcc51c6060b02a38132c14f62a629471cbd8c0c3a19dd1176815f25ec70bed03098a0824ec7040107be8c98c17320f99059b82fdc1f9e05c51ff882c6c1e3604cb02e583dac0af614d1056e8a98e0c3a0b7c9931cd18c156e05a3030e8e91268c7206303078171415ba049917d14818e4f460add1bd14be8e0c3a2a689bd1c18745d4527a3856e8a68a774705b91f5183cc4086e040f02478163c0a9e0f4f1a744a68e1fea040d172a853427d470bc51b514ba8e328a3df89b51c3dd41efa0f7315ca817347e86050305818194c0aa60b5307a982fcc1fe60ef705a782dfc1ffe0efd07fe818746186)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58105c082f841e6e05b7077b888a409560eab02d582eac099605cb05e5810ac09f6063b05bd82a1c4566057713498403c321216a5074a84572456715ad0b404f2ce1efa0f7312998140c16060ff302fb82d3c0bde0abf0b0d8168c0a3e26931a7281784179e0fdd02ca870fa4a67040107be888cc0c82059905cc83e6408b204b705fb83cbc095e3dd29119cc0cc161e048f02ef818fc76a62e6505f74c0ce080237d302208ba946cc937d3909e839dc175e0fdf023f82b746ba53dd382408180c41a535d3820083df45da63ed3078683a3473c53ed385e28a9a25da70bc5124983a8465a62a4513124cb4e08020f0105408934c492222e49269c3afc0bc20ecf02ca86afa41a72d5315a983f3c4d26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf6f02f78126469e529f3957982f840c6e04b705db839dc15ee05f71a744abce4d260ea105e281874093223729a79c16641e6e0ff7055782ebc66e520f3934982d540b6e0f0f025783f7c0a7e3373830e884f246e7247307bb82bdc089e056f07b7814fc1f7e0eff0cc0829ec099604fb0c1f8187c4d26316509c081784770605ce9239c10047966) (ReplayFast.packedGroup 0 0xbc5024c8187446e60ea116f983edc1d5e0abf10794b7ce53e6)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 86, 92, 97, 106, 113, 121, 128, 144, 212, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h85, h86, h92, h97, h106, h113, h121, h128, h144, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6f702f7407ba1ddc0ddd02eec33b813ba01dd0f6e076ee06dc1add056e80b7073760cdc04dd0c6e82370037787d703d740eba1b5c0b5d01aec3ab81aba055d0cae04aee015c1e5d06dc8397016e619b809b9032e806e06977c14b804ba1c5d062e022e86176085c005d0f5c87e703e77075c03ce86e7417380d730d5c01ce82ae43b380573c397019720d9d02ce0cce822e6099c00b90f9c83ce00677039c0d9c82ce43d381d3b034e0d4e80ce415383a73f069c029c80a743270393a0c9d824e01274313a0138089dc3c70013a1f1d078e038ec3638163a031d0e8e068ef071c028e818e43238123a1a398047078741c3a0238061dc387018721a1d050e021cc0438383a0839060e001cf87f6010741fb2181c081d03ecc00383fda0bd907f601ece07ec1bed05f680fb077660dd805d90ef68676037b78276007643db205ec19ed04f6c35b015b202d90e6c066ce04d818d900f6823607bb600d80eed0fac81bb03d67f0d7603ac82bb40ab005da1959873b033b409da09580159c3cb031da08ed0076032cc3ed834b20a59012c07b6f0e2c062c811640ed836da0b6d80db075b41ada1858056dc10b032da00590fcc07ccc12d80f32016d0dcc0f36f839b019b4173203981d990d36c14d804da05990e360ccce099801990f4c83a601a661a980c6d0236861b021b7801b07eb41f5a0a9807ad014cc393019321899044c0dd6e0bac03ad0ed6836b016b6009819ad04d6806b07ab7e0eac06ad0d5682ab00ab4395b06560f8c812b41e300e3386c602c64315a08ac00ad87cb00c641e5a072c1b2de0b2c1d190196874b034b41a33028c0296864b41258025b878b038b43232062c0919868b00464145a022c1e19f070c0e16818641858085a182d820b000b434321fcc0a19c1f980f9a1bcd010c05e6c079838320c190ee606e6f02e6020c867341398303208198073000643fd20fe807e9c3d981d9a06cd0d660566c37d0059a1ccd066605f4ff026601f4863343bd0119a0de9817a0033433d21f4c0f4dc0e9813d21b4d05a601a6c3a981a9a01e90f740774f03740d748153415d005d21ce98653033a409d2094c18e9c11d0029a00e90f260fb4c1c981ed207690db402b4f865a0193412d201681e690734c0cd014d202690e340d26e0a4c024d0e268313031a6044c04690c34821a001a787ea03ea40f521ba80ba901d4c30983b52084d00260fc6e0f8c0da903c6816a06e3619a80b8d04d4806a00e37e1d8c1ea906c681aa0163435530cc6055480aa413183953832a012a4315208a8018d802a07a343e520e8c068de1a8c0a8d079481ca06ca4051b0e46064682ca40650091b8623074a41a52088c008d814a07c341e1a1928070df04940094878a436181c521a2982c300c3414521d0c0229c1a1838520c2902140286c3050105200290fe407e4f03e40de482f2407903b92190d837201724121a19c8010dc13903c1a01c90f640764c1c180d921ac905640306fe02c81cc90d06828300834381b060602648632411900193810307d241e92080c000d87fd03fd40fea0b480349e1bf41d4905fa835200fd43beb06fa02fa867d413e803eb87bd03bd40dea0548094980520792435ea0e480af5f03240d248292405e839ea0cf5813d063d411ea00f41f75c1ee80eea1b7505ba01bac3ae81aea05750cba0ec4f04ba00ba879d41ce80cea1a75829d009d438ea0c740e89c08e830ea0875003a0fdac0d1035120a8901440e44fc1910091200890f8407da81ed61bb40bb5078481c206c2705840184874241a100a1301da0eda836d40b68336bc3210121201090f040704818261a080a0904da806d07ad7075a035a86ad40410156b015a0e04872d41968096be18b40809000483fc01fc417e3045a005a87cd41e680e6b86cd02cd4066a1d340d3580fc077c41be205f00535e193419f1049a827c004d43c6b071a031a868d41468046b870d030d43de20ef006f186bc02bc405e21cf00cf1ff0278021a860d41068006a1fd583f501f5437aa0bd403d5c3ba81baa05d50cea0c78c11e001e21f7107b803b8f0db805b880dc43ae01ae20571865c025c402e21e700e71c0ce013aa01d50f6a076ac34e014e202710e380638f811c01b5435aa0ad402d50e6ac19a830e2087100380fd8e04d418d507d8823506ec603b00db102d8803507d5783d5066c40eaa1b540b5500d8c3d601d6206b10d580558e03541d5506aa80ac072c605540cb10258862c022c7e00b01f310caa8255005543cab072a032a8695414a804ab871501cc436620c540b3180cc011543a6218540855e0d300055029887e503e54326303ca0dca82e5407283b2b836501654126201301995878c038c4132a01941a31f05180118870c43d281862043183a501a54352a0a940295c3928192a04950c4a044ac0128306208310f8a078af0018038a86c543fa0162a03158745034540a2a19140fd1c12280fa21bd105e8008ac3c281c2a06150d0a050afe02141c15060a810507744302b06e8040a800543fc81fcb8174067440fca09d001d186f902f9407ca1de40ed1e06d01ad1056880b4037940bcb0cf204f2807943dc81dcb81b906b9415ca02e41ce587340334409a218d008d1f06720fa883d440ea009ca18e582390039436a20b500351c3aa01aa205510ca804a8c02a03eca0f6503b20db2f05b20f28839440ca034a20a5180940714418a204501851c06c83aca0d6502b20cb2c10a000a21f9107c803c8fc12c802ca1b910f3205c8839960d9006650d328064029970748013281a44352015230e32063280a44392008cbc30c810ca00650fd2064883e9607a41ba5024882e900e970f88078881c443b481b4b0d8802d2866941348034be1ea40d11028883a901a94122300880f0886a941548054b83840184434220a10021187040304408221ca40811e0ca404a5000887f806294114b00520f9283c941fc00e4b81f806f84364a0b240325874900f843bc20d240525fe19240de102f082490049433c304f000f087b841dc03c4b8389018940dc21ae00ae187380689419c204e00a25e02241c250c7083090109411c300700fb083d840ec0304b82090009416c21fc40fc581f106f1406c21d600d61f02b00cb082584178802c203c58771037140b8a19c409c5c03883d8a0ec503620f30c3588158a02c50e620662f026207308198434c014c2026187180631418c208c400c5c08c03e8a0f4503a20da2c30c0168a03450ea206a2fc10c000c21fa107d003d086e860ba003a10ed08368016870cd004d0815143288128b00a20f22806843d401d43c0d4035420e4505500150819161a441ca105228091071170650025086284114001430f900622811143088108be00441f8507c281e106e14170b01c20ec283c841b080b0b81c806c841642032019858748034840a4219200985e092001210f10838801884344300c20510808843d08384383080108430420e841fc181a106a141f8207c01bc1fc178007821dc102e0054280a161c8419c106428121027070f60076081b043580310b05600442873040980010bc3e081e0a07050c600d828230600c01f4107a081d006d0705a0058280c143a080a8306820ca08250402803c83e0e4005050320864106904120b008205208781404801c0b818106814140a1c400c41811006104108200401f81e02041c050602810103e040f030dc005c08201407003b03800107fe41b020ff807f9816006fe417f219800981f80fe077e403021e800e8106fcc0bf00d021a8105400140e1c8019f904fc807e07be60ef806f90d7c82be00be7873e0120431020cf804f90440c010031f21f01047c007ce0f001f7907bc81de06de60b7803790ebc835e01c07c0af03602197905800180825e61d000d0100bc8140079e7073c033c869e414f004f30e3c063c811e430f010f3c00f03f720fb903dc0c808240601001e01070081800280701000ddc82ee438001803020001dc876e410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fa9840082e2411d20ce905648b4041a9609e10ff987f2c13d61eb904308ca0253530c010bc4877545e621ec50af78efc41ade0b651e14832842e4222510fc98ffc43b9e093904a28c8a43ff20b2f044a824644a521eaf0bc282e14126a09691a94c26a43c5125298f2a83564425216e90f1a484a61ad6176b0ff98582c18b60c2b150482ae264531dd51114c26d43ba53c298f6685734101a0bed0b868bf242fbd302985648242c3e953fc98ff9835aa5f930b890bc4877543bc61f3d050e85ba41a8a082d1f4482a842b5a27490b2a824d4166a0805059782964112a0c790f1a834e41ad608eb0f6a87fcc16161e2906a58216c12522f49865e828f4159127498bc4877543e7a3c4904cc82cbc112a21490f5785d143f0a2d510b98485263caa0ce30b18878d41ad61ff30bf58346c44930bcd05b64f1263baa1dcf049c829641af2398905a287abc3caa0d590671858c44e120a85064a832ac3fe60a8b0ac58334411613989840282e143e2a27090f574fa26180217890eea82144164216d10f68878a4165e0a55044a8ffc43b9e0939048c89c243d5e1ed5198482e124e131e5506ac8338c5ee133098eea8778c136a08c517d88581417a208b10ac58762c3fe60c0b0f1585cac3cf20af89504c7af43b8629e09104c200418b6095b0ff982c2c2b160d0b045888026106215809ff8c775414f208790ba2834e277e30c010bc48775456e21721059087b342b9a0b250f8a832d4126a1ea90eca829e43c520b2f0ee7824e442a21e450bb282e142fbe1eaf0f2a8356419c616e917b8c58c43c6a0a851110835aa56e32bb10f668573415421d990fcc824e452e13971862987a9252e31de30f9e85c34143a15ad0bc4877543e7a0d1d0fee85b24172a173d0b9887c943f3a08d317d882cd42f0a15d497d8c77543bc61db506228231257630c010eea825d42bea0ca104ef82c942fda1f15065a824d43b2a0a7905978773c12721e450bd185d94170a1eaf0f2a85ba41aa21e35059682dac7e630c0b050d4bcc675a2170d199885b143ea62ed09998c30043baa1f3d1b1887d4c2ba61f3516288347419421f9d181885cf26c630c010bc4877543bc61f3d0b9082c842b9a0a1d0b68878a415aa30318bc4877543ea615d304b2826d414f2355095e8c766c17361ff3060585fac143617cd06964e74611620ab118e8c7a842b0121d1856485f442b012ed18eea859943e6a15d29d68c347465a12ad19cb08316a65a31f53042e48b4617121d9b05cd8d3463fe60c0b06a585fac14360ac90be68bd4612a21e2c9ba8c5c342fbe2351065e820f462a123518ecd8a5843f352d518b6487f726aa31e39068e87e141ad21f9c98a8c7d4c3f3921518676823b42ed12e519928877526ca3090b0fcd499462c16179a9d28c2ae42b4209b89928c7e54100922518f9e857d42fb92c51855087d4c2cca162504e94a1462b9a30518b5d8209a40a30c010bc4826f42fa60d13058987c4c2ede0bef12c88562440221d8892c8c30043baa1efb04fd82fec2d7609bb043d82aec118e1617066087b4c3ee216b50f924d2462e3a1f289248c5dc43c5138918bf985602512315890fb087bec2d760a7a9788c5f4c4b421dd30ae98564c66230d530ed948c462b121efb05fd85aec10f61e170b0b8818262231ebd0bd58fd8418161dc3052d825f27423097d0ac08c84612b60b0b06854f0463b760d1712d04d046137a1fbb1bf0821ec19ce1ffc9008c5fc47fc317710fb88ac026fc317d3055d856ec58c216bb0edd8354c102e0d170ed98564c3ba529e18be1825f263c30cab107085f8a7dc323611770c7bec17f616bb043d8785c2c2e25a11e70c7d4c2ba52ce18bc4856243b1217f105b8878a261c31ff10f14483863fe61eda9fb0c2eac2f561ff3060587b6c14b6202099b0c21942ba52361850482d742b112d61848e832726ac31ee10bf08560272c31ff30ecd4a5863fe6090b062d8776c40412e618ff8856226cc30b990ecc8e9863ffa2a61851c8330264c31f6b04098242c3bb52c61855d856ec2d761dbb040b8345c40c325a10ae94fe866c42158897d0c96843ba537a1866a82e124f4317cd04964ee863d7a0cab062d825f42f062da1862187c126b431db512d0c77542fa60bf30ef9876ca434336a10acd4fa8615320af89750c7b6c102536a186058296a4d430c0104de826642b3222a186608f2863ffa2ca18fdd821ec19cd24a185f887d82714316bb0bb34a2863daa1e289850c5b644c4120a18f1482fc411e216889b90c25f44e431ff3062d4ec86110e0c789590c5aec110d33218b7c8204c7a43172b06058276a6a4317890eea85fec148e1e290f6a876127c431ff305d54b8862ece36218b5d87bea4c4317630ff187c143db622218ff9832aa784316bb0bfd4b08612b217d91fe087cba70431fd90ffe4a0862b12302185f8878a2404337410f5e4ff062c8a0ce30f824df0614721ffc93e0c26f41a4616230ffe4cf0610021ebd0b2682934638216430ac0823d412f931c18f5e85fcc1a161ff30585827ac3db6095b052687f8c102616430681825f2498328c10ff14e3063db61fe29460c7af42c9a0a4d0bba8bd062c86097c9ba0c7f8c10260b6304d1825f266830ce3064248d062fb20c789ea0c5aec15752d41863d82a826a830b8905e983374197929418f5e87f8c10263641068188e026c83165d0b26499063d7a09450ff18204c5f0215bd068182c0c650209b90b5c85d94161a0ce30eec4be063d7a097d0f2185ae43d7208e50b4c48e0612fa164316c0c59741499358185c482f4c3c66093305644c60617121f5f050f82b225d0309bd0f118308c3ff93a818bf685e8c102532818ff687f0c18993c8184918288c3ff934818efd85eec2d0d388184de82aec3f7616bb043d8221c19ce0a79049187ff256030cc11980c78a42b761dbb04034b40610020b890f8f8297c187e26009880c26f42fa61f23055185fe4165d26018ac082b24141632018b0585d2a44030b890417824bc15913401840082e242fe60d4b0ac085e7c1591) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd11066082aec3d7615bb0b5d826ec3b761efb05c38349c14ce08fb06538201c4bea085104e882ac43c521d8b1cba856a43dd20c0b06b2820d42eca0ac90565857bc2fe21f5d0f44831c43e5125f585c485e243baa1f3d0f56826b458ea094d05a287f743d5e16c9049482cc4159215ed061882d54668217de987ac5e243baa15a90618878a43d5e0b4517284add63d7a179b0fcd8582c12160c2b0eed899d272eb1ebd05c587e2c2c160b0b061582f6c4ceb1eb904dc8204c3fc61e430581825f258eb1f3d04d68b9443fb938759f9a8b6d419221dce903ac32c4156217d11bdac29442b0127b5855885e2c576b090b0fcd8cf52476b163d06994f6d63b3633d496dac200417122a09155a87fcc2fe60d4b061d894e417b60b0b1d5ac7e2c4a692ab58f5e8562c3f961edb05588204c3fc615a3047c825f43c8616b89f9ac200417120c5b0b2d8256c3fe6160b05858562c2e960d0b129ac32c415620a510f2888742426b08010f5e85fcc18b60c3b129c8576c2c160c2b04dc87ae41a320b190ac08336412f930358ecd87e6c3fe6090b062d830ec3bb62bd59504894e267ab1e5d0b5e48f56111a15ec9eeac5c342bd92dd5849482b226bab15f5066049756180215890f7d827ec2bf61dfb05fd85aec13761dbb0bdd821ec15761f7b0bfd8781c2e0e0a4706a382b1c2b8e09a70bd38359c18f61607068385e1c118e09c705938599c2fce094705e387a9c2d0e16270b0b8330415822e151c2a82fb42fda1fed04ef8337c48ab15f50ae64e156180217890eea87cf45a2a0c710fb88348416e21f210450894541ade1e290fee87e4c2b5a0b2f0ad48277c112a17a3104a8204c792a2a090ee7888a414f13c9585c48316c2cb61ff30b058332c2e963314904ac2e243db609db0ff98302c1a960acb198acb5e4159208d10f944b45653522215066f4945618021dd5069087c84422b0c05065a87fe25c2b0a450f2282514165e1dcf190ac266414f122158eea8aa94136a0b35065a89994165e23e51e72828d457ca1dcf0bb28f3842bdd2be584008a3943ba923e58400877543d7a1fc30ae182f0c3b9e097d0ba28316c12b61eaf0ff982c2c2dd2158b06858cd9279cb16e904008775472ca1dcf1472c5d143d5e3d650f6d82f6c3fe60b0b0bf987e2c66cb15810fe88ffe27acb08130ff18568c17462a849cb2c896416322e190ff987b6c102608f9128c4999610021dd505a287d143d5e1e390ee785ba414221fc31b528b6943d7209b905ac878642b020c050bf982144474b1ff30ac582ac25b4b08010fe5830ac3fe6160b0bf982e2c2b021fd106584da962eca15ef0fa982592554b2ff9051a85f54106a2b2505978829413321f991d928773a414b1dd5053c8c4043b9e1d951d92c23941add2b2594428db143c320a790ee785d9416321f390af78af14644a0c5b0ff98562c3db60813047c82ac2644b1dd50f5e825f42ec61eaf066a87e1417a20cb10ac587e2c3fe60b0b13e2c30ec17b6253895e2c20043d7a1fe30f6d8576c3fe6160b0bf98316c3bd6158104be858345b0136c58400891143db609db0aed87fcc1816160b0bf9832ac18b60c3b059d830ac2b0226450ee7831e414f2218504ac876643d5e0d6f1c0287af417a617630471825f41a6615a30549831ca4c8b1dd50bb2827842bde16b904ac82d646f421eae9222c775410261fe30ad182e8c550a1eaf10c28773c2eca15ef066a82e1412b20a110b5c87f2c3fe60c5b061d894e2430b0c79053c82f643b3215ef05b2835ba550b1ebd05e985d8c11c62c8584be834cc2cb638858b05858ea510b08010f5e87f0c2b860bc30ee7825f418f20a79062d8296c12b609590f0c876643fe60c0b0585835bc2b160b2b0f6d82aac1a160b650ac0857bc17b21eaf140282f8c700b1fd105424a0162df217e304828ffe62dc20cb097fcc30043d7a31990f0c82c847bb21dcf0ecc8266418f20d6f0b6282cbc12b208951cbc8570c1786097d062d8596c3fe6160b0595835ac3b361edb0ba5824ac2c762d790f1a8ade42df217e30f02879e256f30bd305d1834cc15e60cbc96bcc2e2411d20ce905644e5e6171234790474833a415922e7986a585d2c11961ff30b0582c2c3db6165b049d894e268f308010f5e82f4c4c721ff30bf98352c3c5616ab062d82d6c18761581129c8276c3bb60c0b048585cac3b561f6b0f1a859546e722cb90ad182e8c12fa0d330b06833cc16852cb985c48cc842bf21e790f2a82d54158a0ac9069482f126e730bd3042987dcc2cca0d330af782e8c3caa1e791990494e63d7a0bd3040987f8c2b460ba3171cc25f41ac60d32931cc2e243d7a0bd306b58766c3db61e35040987f8c19e615a305d1834cc1476163b06058582c197a159b0b2d831a454b13dd98bc4877543f862b99112c82cbc100a2e510f8a824d43c5215a9106c87fcc3f960d6b0f6d82ae43c6a1fe304ac83414170a1eae906cc20043d7a0bd30bf98266c18b60c3b0ac08278413720c2b0b0585dac2f3615db0f1a8204c3fc60cf3069987a8c197a2a5984be82d8c3c792259840089e643fe617f3170c856042b4609e10409826e42bb6160b061549e6610023ae90f5e4ae66171208e9067482b245a020d4b04f08e6663fe61fcb04dc4c66614f21dcf0fe18d7a410a216e90eea89464165e31010eca835bc14220ab10ac58762c17161f8b0ff98302c2c160b0b062d8572c18560bdb04dc87f8c3e322f80928ccc06416322e190ff98562c14220ab0970cc20043d7a17f3062d8560412fa09e1066c858343d72162b058582fac5b01301984008f7a43fe617f30ac08278413720c2b0b0582e2c15613de98fe582844137135e9840087af415421ff904ba82cbc7f523169147487fcc75d31fcb0f6d826e4157208130ff1827843c8615a31d084a3a610021ebd0bf98316c2b0209e104dc830ac2c56160b05858576c17d608130ff18ca042b462f4098b4c20043d7a0b19183487fcc2fe60c5b0ac0825f413c20cd90b0687ae46502162b058582faa60d31d9b1034c59742d79) (ReplayFast.packedGroup 6 0x17f30bc58776c7aca09c30fae8a50c2bea3c53182987bea78a715890ec483004408609ad06938c14e2d760abb04538fa4c1981379386008908c1a4e0b270b5d826ec157617fb04fd8309c65261ff30f6d8d24a432732010b2d4fa4e100216a10ac085b0411620bd112e64ca4e180217f306a58bc4c69273d6504e187d742b1209cd0ae682d846ba92f1385c48276c17b60c0b058582b2c3f162113056485a543ca216bd0f948297473d921138400830044a460c310660822c42d4232138b608560244273ec30eea87af417a617f305058342c3fe6160b058587b6c2c76095b1504894e410261fe3059782d143d5e25e38bb18238c53c7097d0f51834ca43c717890eea88e0c578637a30ee782b843bc23ec30bf98282c3c160d0b0ff98582c12160b0b0fe5856ac1ad61d9b0f6d858ec1356095b12118a8241a4e1f27129c85aec10f60b2f0bfd8311c771a2e510402878643c521f150eca856a41ade2d0104b8823943c6a0bc5055c83294158937a3840082e241672302312118349c164e24c30b5d826ec165e17fb04fd8b30c15822523179187fcc2fe60d4b062d830ec2b020ac916a187a843ca225391851c22c417b63f23858587e2a5e47080105c487c2c2b161edb0f088f88c3d420ac91a91c7944116125238bc4856a43c520b711091c2d743b113e238ba58232c2c160b0b0b2d824ec4d85322385c482f4c1a960c3b1a11c8ed4159124238f56826b42bea38029811c766c3f361ff304858316c18761ddb13614af0e2f121dd50f9e87ba413d21e290bfd85aec1a4e0a670fee826b27d8708010570877842b0126c396a1894e4165e24c30f56857d459870b230fae8b90a49870d27059385c9c3e4e16bb04dd876ec10f60abb0bfd827ec2df60c4714168ee325a8709c30fae8b90c2bea29438f568573442870b2704dd8309a5c870c011fde856243b12204304d68349c164e16bb04dd82aec184e0cc105b08273240870c010bc48abf42d5216bb055d85fec67073021066048e0e3cba3d839cc18b60e100215e1067085602730717f314c1c7fcc63071d9b0b5e4860e3dd209e90f144ba0e2c1636838bcd85af24d0708f306994ea0e17121f3d154e87ab4135a15f5109e8880c1aca38030ecd87fcc1a960ac9049487f7414ce16670f338259c2d7609bb0edd85eec157617fb05238229c13f60c8706138305c2df61fe704238987244071dd50ff28a7f459fa3ffd1c01c5af414ba2afd1001c5aec4df93ffd85c4877543b361f9b132e87fcc12161dcf06a585e2c3e8a0ac916be82cba53fb1f4d157e85aec4dfa265d1b7ec2c8c3b9d26fd865e820f478f92afd8bc4877543e7a1efb1d3e4b3f661fa25bd0ee782cbc7e6a2db4987ec2e244b7a0b2f1abe8766c3f361ff304858cdf61a96178b05648b5f63ca20ab09abec5e243baa1f3d0b5e832f414ba083d1fde8f1f42d763a7d853387f7413d216a90ec44f1f618020abb04d385e9c19820d1d183ec3024151a179c9fdec30043df61dfb0b5d85eec157616870b138330418f2176104e6496f62f121dd50f9e8b2f42d7a0a5d179e87f7458ea09e90b5485e1c3b123cbd84dd827ea597b0b890f9e8766c3fe60d4b0564824a43fba2f3d85338599c3cce09670b5d826ec3b7617bb055d85fec148e09fb0b7d8211c6d59213d8ad48f174165e365d186e87e6c1216178b1a6e897747fba1dce9a1ec20043cba08890f84859c415e215809feec2c8c4fb92fdd8bc3826ec190d27dd8fae832c417a20a310bef85c345bbb09cd14ce857b24bbb17890eea8997411ca0d6f0eca82014170e17870b5d826ec2ff609fb0f14827a47a3934dd8eea82d143d5e0c3106584c376180216bd065e82974107a0a3d19ce85f7c3c9a1eed065382a9c13761dbb0f5d8569c10ce0cc1068e830242f39365d8ff2877524cbb1d9b0ff98316c54122b74912ec582c3c953c5d9f9a8b6d43b9e205d0b5e829741646339c902ec20043b361f9b0ff98242c2fe6178b103a4ce76197a083d051e85f7c2e1a1eed1ccec2734533b305104534c6763b361f9b1f4ec7fcc12160c5b061d8776c4a712a9d869382c9c2e4e1f270b5d826ec3b76087b055d85fec148e08a704fd8321c184e0c170b7d87f9c188e261c9e8ec23941ade1f5d128ec5dc43b11391d8ac587e2c3fe60b0b062d830ec17b62bd4930ec2e242f121dd51b5682cbc7e6a2db50ee78ebb453da158b0ec587fcc18160d4b056582b2412521e510b4a878a42fca1f290fae87ba473db0c710ec44a7b619620ab105e8829443ca22d0104188f9b275db22ed065882f4442d922ed8600877542b161f8b0ff982c2c18760bdb129c8270c2fca2e6d1ab649db63e1217a9055e4adb618020a79063c8766410720cc09ab6c31e43eba09cd0ae685d846ba9216d85188f9b67baa17de9736c77543d6a09b50ba287abc635a286d065882ac43fa20c3105288b40250db0b890bc48562c3f161ff305858352c17b60ac91eb2856a413861e290fae876243ba617710fc94c6b62f1209290f1487d745cc136ad860087754771a1e1914168773c565a0d65047285d941ade15ef0fcc876543eba0cc10402820243d6a15889596c2e243baa29cd1504826e472ea1fcb0615832c415621ff30b0582f4461ea0d4b0bb582b242e520c510f1a8b6942caa1eaf1c16c2d143f09282d860085e243baa1f450f4c8266417ca0805172883304156a20a09ee6c2f443f0a1eaf12e6c58c447aa17de94e6c200417120c5b0b2d8256c3fe6160b05858562c3f96174b0685832c415620cb9187a85e84619b0ac90628856027e9b0c010eea823842dd238750597892343fe6158b065882ac417a208511ec68349c2e4e1f270b5d876ec10f60abb045382c1c188e3b8d0f1083304162216610b2c857b43b2a17df0402858c4168a1eae9dc6c84543ba92b8d860087c441a220cc09ec6c30043baa1ead0afa825341a220cc1055d87aec2d7609bb05c38299c194e2c750af682d142fbe16310f574923618020b890bc4877541a961e2b06558316c2cf20c910ee78a8243e22))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb10b6085604627633c69553c2c8c7e7532a79a93822c410621631051887abc414e1ff30f6d881ea414f0801060082e242f121dd50bf98352c2b020ac90560824a461f535279f13881ec3db61ff30bf98352c47f53e278400830043d7a0cb10b608bd1c198233c70ff987b6c3fc6081305b1825f42b460b2f04cc87fe42f0e09bb064382c8c14f133c7840082e243d7a0bd30bf98352c2fd60d1b061d85604179a281b0ed0835b413b60b6d061e828f418160b63069982b241676097d04ca87a8c19260c7297a3c2004171217890eea82aec2b7616bb0edd87bec110e08070591829e418f21e19142387fcc2fe60d4b0bf58346c2b020bcd0ed0835b4147a0ac904948cfaa508f0b890f5e82a2c2b561edb0ff18204c19c60b630f57825f417b215a30481857bc165e0cd10f4c834a42e520d6f05b2830924d0f080105c482f4c18b60a5b0b2d8796c12b61ff306058582c12160b0b0ac5833ac1536175b0f6d834ec1636174b0ff5858ec19360d0b05e6897ec47f60cb11f6185b042b021da105b6835b416c61f63051e834cc123a0ac904ca834a44ff608130bd987a8c3dea1e9c93fdc7af417c62bfb86398280c104523fb840082e2410620a311866497ee18020b890bc48775444120ab1045882b043bc2163105188773c3d5e0ac904948feec3fc609c31f9d8c3ee19821ebb0add826ec3b76164704038a28479d5337b86008775410a20cad1cad8da6c2d421d8117dd8316c12b61ff305858562c3db60d0b0558822c47d8616310ee787abc17ca2abb04e1881ee3fc63fbb8f36832f25f771dd50f5e88cec13862a090ee785f947e7608b10ac587fcc2dd617eb068d82f3455761eaf067182db410860d0c955dc30042fb20c79044387a1c2d76087b05238789c2f0a09610f664fcee17a216310f5785f642f0a0c79199dcac84148d233b910d82ac411620bd10b18828c44c761eae989dc282c3fe6160b0f6d858ec5035263b8eea8ef6c1a6a08b505f28579479d61dcf0523877842d762d0105bd8241c170e092910758574277b70b890bc48876c3db61ff30bf98352c7d860ac90ee7824a461b521db8bc487af43fc6281b040982d8c2c76097d0b058568c14160b2f1f61827443b9e30db8bec8d4842f0a16bb0b238791c110e09bb0edd831e43ff61e7b05a6892843c51395b8eea8d96c50b6221b05588b1cc1161365b8eea8316c12b61ff305858562c1a160ab104588fb0c2c6222f2942dc77543d7a2a090ee785d143d5e16310671822c42b161f8b0ff982c2c2fd60d1b05ed82f3463370b6d0bf18210c1806097c9b4dc30046cba211b056087b441642220905978cf54663609c315048773c14f208870b4385aec2f7617fb0efd89faa663708011cf58886c156208b1168587a843fe61f0b0f084846e18020cc1055d856ec2d761dbb0f7d8201c4fd5221b8ac587e2c3fe60b0b061d82f6c50371ebd05e987f8c10260b630fb18a78a4fd717890eea8f7ac67d71e290f748b9827bd717890eea827a419521d889cf5c2b043da2220905978b6d47d862d0b050587fcc2c161edb0b1d894e279d70bd10b1887e143d5d24eb9fa68934c10a2365d1fb5483ae2cb217f89fb5cc74c2dd2080119958766c3f361ff3048585fcc1a960c5b061d85e2c3bb63e6b05608e7427cd70c010bc4877544f560cc1055d856ec2d761dbb0f7d8201c60d608a90f74878a260d717890fae856243b120ca9187049eae100216a10ac08d2ac3eba0b891555824a413a20ac90597894e411620a3104e182f442fbe088d16ee4aaae5a960a8d04e682ac43bc236fc9a55c5e243baa08a90b9a87ad43dd21e29045887fec1376164706538f73266570801060085e243baa0b5d11a582cbc3da209d11a6585cd4156a1eb50f74878a42ff61ffb040385aec13761dbb067d87bec170e08270b238329c2b7631010660878642d420c0904c4831c4151a16cd04ba823c43d321dcf1ee6822c42b161d8b0ff98302c2fe6170b1f61828842b012ccb8ff98346a699728cb0604882cc2b1128cb860085e2419820abb0add85aec3b761efb04038cd2e61c2158891a5c35e44c9629b296a5c30042f1208270b1385aec2f760abb0bfd877ec50420cc09325c5e243baa384b1085822a43dd215d10f148f08416f5384b860085e243baa0ac10afa834842da2258b0f748ef4c3c5209c30bfd85aec104e2e8a92c5ca0cc3b1209c30efd85eec2c4e2e8b8b668c22c3b9e3a8b9f618aa2e2fe60a0b068587fcc2c160b0b0f6d858ec12b625389845c20041672170d0bef888245a161ff30f858562c3c221ea104584b42e100217f3061d856044a721ea118514842e180225f30b5d82aec2ff60a470453833042d423bf31f798270c4fe62f7304588562c3f161ff305858316c4f8927f391098dbf277e7178906138589c137617bb0bbd877ec63e525f38bc482dec3df631f38ae8832a442453ef3860082aec2ff60a470453833042d422cf29179c7abc2e8a1dce9679cb9cc5ee608b11c8e8773c3eba09cd1fde8fcca5ee717890eea82f4447aa17df0518858c43d5e1f850bc287b542fb21e290ee7824a43bc22d009739c775450e61ff30ac5822c417a223d50bef8b1ce2c621eaf0ba28884c3b9d287385c4877542fe60d4b1f618773c2e8a1eaf1949827ec1376177b0ae8824a415921f5d19ce4a6ce15623f3516da8562c3f161dcf0ff982c2c18760bdb129c8270c3eba3bd314198d4cc139a3f331059c800c3df53f33860085e242b121d8905b0832a4198215d1055d85aec16f5353386008209c184e16270f1385aec137617bb043d82aec2ff617e70efd8285c3d0e0cc11736856241ac20c789419c30042bea0d211fe9c57343b1216270bdd877ea77a717890eea822a43dd21e290bfd85aec16f60827122a8574263a70ae911c189ed27da7090b0fcd85af26da70c950f9449b4e151a0cc09d69c28f4187a0ac906998232c1616093a9a69cd584100124d38eea85ba47506365d10f187ad418021dd511098773c2e8a1f450f5782cbc6f261d9b0fcd87fcc1216) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea311df8204a4eff09a314bf4edfe18160a3a95bfc7b6c3bb61ff304858352c3f36257f96bc85af272ff33df0bfd4a5fe1786081298bfc58d45af2367f0ff14b9fe3c1216649b3fc83841a95267f9cb082af274ff1f930b694a9fe3d7a163516bc85f8c3fc6174b06018582c2cb6097c983fc26f44d421ffd053c8ac842ecd27bf8ecd87b6c197a1fad0bf148efe14060c729edfc2f4c3c560cab061d859e41a6608e30f82486fe197a3abf0ecd8dafe2f9a1ff30bf54eafe3d7a1d9b05cd87fcc18160c5b050d825f413460d2c945fc29e418f21fd913504fcfe2b6a15d2979fc56ec3f761dbb043d8c4fa567f09bb0fd34ccfe7e620b9a919fc2aec2b761fbb0b5d876ec10f60817189fc345c19ce2e3e9f1fca60c18b52e3f84de85f4c58c225a105a98254c3ba63c3f8ffe8b0fe2b261db29a1fc977c6dbd243f8bdd8285a707f321506604a0fe2d761dbb0443856ec11ce0a7913efc33042f321ffc95efc5d9c3ff933df8b5d8205a47bf09bb060b4f77e3baa17450fa287f3a4bbf0bd30ecd87e6c3fe6090b061d8776c6aad36df84008feec10620cbd04368d57c1876163b049d87fcc2c160b0b0ac58306c141608cb0ac088fec3c5a15c105584cd7e3d7a0d1b062d8d69c12d9355f85c482f4c197a16bd061e828f410da0d330ed185f8c3db609db0ff98302c1a960a1b059d82b242c5a0995182fc2c7418e5205f9a48878b27f3f083505ea826926f3f1ebd0ae182f0c12fa0c5b0b2d87fcc2c161d9b0f6d858ec433e0be314e74867e5fae0bd29f4fc7af413be3f2f14378cc7c2b860bc304be8316c2cb6095b0ff98582c1616158b0ba58342c5e3f0801041888fec2b020be105584cc7e3baa0cdf127582d7410621631051887abc2e8a0801060082e243baa1ebd0bf28d8bc414e1ff30f858562c19960b2b067582a6c3db6262f0bf18300c45de163b0f1d824ec2c16090b05858282c1a5608cb0ac0879e4159223fb056082ac4198209c11db782cbc2d2a0af89177c2f4c4fae0c0105e982e8c10e60cbd0b5e82cbc76de0cc105608a5bc5a013b6f8eea82aec3d7616bb04dd82e1c2c8e0805049a87e1252df08011e37831443dea158105058782c2c16090b0ba5889be193631169e37c200415621f29068487b043c21286f840082e243d7a0bd30ecd82e6c3f361ff306058242c2fe60d4b0bf58346c18b60c3b056585e2c3bb60bcd0bf18300c12fa084304b6830f4147a083111fd834cc1592158105588c2be10e61ec10f944fcbe3baa1ebd067182d8c3cda1eaf0ba2832f43b361ff3062d825f4178617e5066f820c4146220a71b17c2c447e75262f84288cdec11c20ab09917c7af42fd60d1b062d82f3412fa084305b64a0be17a60cbd051e87eb41a5a0c1b050d8786c3fe60c0b04858352c18761f5b0f9d8e73e674e0d3294e7c7af41786097d062d87fcc183616bd05c688b3a559f1ff3060d88b3e197a1fad0b164b33e17120bd306a5830ec1a660cbd051e87eb41592162d0b948ed3e3c360c7319a7c242c3e75234f861d828ec2c761ff306058582c3db60b1b0b2d85f8c145a2da69b27c7e0c2de5264f85ea87ca2749f1dd505ec8335418f2333b05c24b13e17120bd306a58346c18b60c3b14c785f8c13b60c0b05658286c77ae0d33065e85af4165a0a3d0564826546921298f8f5e82f4c18061da304be834cc10860c3d0fb64aa3e17a62f37066f8d43c1162158b0ec585e2c3f161ff306058242c16160c5b061d8286c3f360bdb1feb8bbdc6bed2d0f84e8878a26a1f0b890eea82f4c70ee32f7177b8c7dc2fc635f70ff98562c196208e11f1b8f95c2e8a1f45052d8596c3d5e0b2f06058582c17461e5105bc82aac2e96163b069982b243eaa0c849afbc5fac1a360c5b05e68b69a63ef1edb0ff98316c7cad2ef78eea8338c3d5e174506488f8da65ef080105c487af417a61d9b05cd85e6c3f361ff306058582c121617f306a585fac1a360c5b061d82cec11b6178b0eed82f3419622da70b6082d8c3ec60be30ac08208c1a661da10501835b4147a0ac90b94831ca70ef080105c487af417a635d70b28825443b360b9b0bcd87e6c3fe60c0b0b058242c2fe60d4b04e58346c18760b3b046d85e2c2b020ac90658826843b420a3d0534835b43eda0bd50679828b416c62bfb06994bcde10021ebd0ae182f0c12fa0c5b04ad87fcc1616158b0685822c4196216c1109bc5b842b013e3785e98763472ae09df1aeb822c42b161d8b0fc587fcc18160b0b062d830ec14360bdb1febcaf5c5faf17e30ed189f5e1a663bd7861e832f257af1ebd05b182f8c12fa160305964d75e17120951186b82d8c17c636d71f6bc7fcc1a962f489b6bc306c197a3ad785c487af4147a1fad056485d2c2c16165b1c6bc25f451af16030b164c35e17120bd3065e830f4147a0ac906a58232c3fe60b0b0f6d824ec6aaf17e312abc768c1a6539578eea820b47cae0be513434f95e10021ebd18b38b79c3fe60a8b0ac582cac19d60a9b0f6d834ec196228578b608bc5c19c60b630fb182f8c12fa160305018780c197a0a3d114b82e2417a60ac9066887d2c1196090b0585834ac12761e7906998ca5e3d2a16f8914bc2e2417a60d290b9487a7418e6091d06998e21411353f178b9489fea5e2f1ebd0bf18300c12fa1ef5042189f9c4c2e0b1b060582d2c14760cbd188bc2e2417a60c3d051e82474402d261785c482f4c16da1f6d05e6830f4147a081b048e8242c3e961e3b100bc2b241a660d290bd987a724fcf1f1b044d8302c2c160b1b0ff5889225bcf08010f5e8352c2dd617eb068d85c6c18760bcd1a7382db45b4e084306868768417b63f2306584d39e17121ebd05e982d8c3ec60be304be834cc2c060a03065e828f4123a0ac904ca834a418e6173b0b0587a6c3d39316785e9822c42b161d8b05c587e2c3fe60c0b0b0582c2c1a9617eb068d830ec167608db05ed82f345b4e0b630fb1834cc674e0a3d065e4ce9e17120ac904ca89fea5b4f319b0f5e4d69e1086097c92d3c2004443632a70b508aa9c1162) (ReplayFast.packedGroup 6 0x79d104be8580c140646310699830ec3fe64dd0a318c2e249ba21ff306a585c6c1876783105cd87e6c1816090b059d85e2c88620a312c0082b22886332f704585e0c617123fbb3a40832f4147a091d0564826547efe0b3b0b9d8302c2c161d8b0f4d822c4f7a30d290f4e56f46137a17d304138589c2d7617bb0bb38785c142e55d10ffe537463b363fbb2970557463b6625a10f298574af3a30bd3062d8596c3fe6160b05458562c3b36175b069d858ec1a663fbb040082e24196208b10b608fc5c19a14ad1859c82e242f121dd50f5e826f417a64511264895a443fe617f306a585fac1a360c3b05e69e5441a660c3d19af85db410060c030518980442fc60ac90fec824a418f21e29044385a1c3daa16bb0bdd8adfc148e1e17050b82974108a25a104618574af2a31ebd04de82f4c2fa61fd305d9919442b7a08033b0898044198616e3063c9bf843b654651840083004171217890eea87af4137a17d30ef187cf412fa322f05c1828c41062601105648560414c61599049482b0414f238810f1483304110e0c87054385a1c3daa17d90b5d826ec3b7617bb2ec08d48414f609270ef38785c164e166705e387a9c142e09e30f7987f344b4215d30b6987a0c3fba0aad0ad6858743bf20d4d0eda859a43ec156918f5e85f4c3b360cdb0f6d85f8c18061fa304be82ecc2d7a0b83052e9e484c0214c9185c487af417a60c5b052d8596c12b61ff306058582c16161f0b0ac58332c3b36175b066d87b6c1636174b0ff58342c2fc60bcd060187e8c10e60823065e85af410860a3d05b682b24aa23083111fd8f1ba8a230bd304b187d8c16c67611062d8596c3fe6160b0bad858ec1046738106995d846171217890eea87af417a6097d0401980443fb20c792ec08221c176616bb06998291c1876093b042287fcc16161ed529708232c3c520a3116ea58046137a1ffd183f945042ecd6fe1844385aec3c2d77e1863c8ccec3b0967e1b0f098b84115e0ce33b3097784541243e0a9f0c2f0c2b86097ca1f0c58c45e6e5ae0aef0c296c2cb60c0b0b0582aac3dd60b1b049587fac2cf20bcd0b188bcdc900161e18b578338cecc256e10ae787f0cee822a08ab70c2ce42c622f373d70d4f04b5c352e10ff992b86187674811afb54b863db65440b170df30481826a61267057386541232111f6153386dec20b4f15048316c2cb6095b0ff98582c1616158b0ba58342c5af23ec32fb0dc50419616f6186719d98496c21ff30f15832ac2dd617eb068d94d0296c308010ac5833ac15361d9b0f6d858c4196208b10b608bc5c12b653c105858342c7d856961860085f4c157617a70f0b833043b660a8d0b048254c18b976618f5e87f545af20d4b05a59c9843e956a61859c9d184864172618ff98302c12161edb0555834ac54fe167916d05d18610020c0105c485e2410620a3106ae9e6843fe617f306a58560415920ac10494878a4c7426aa10acc827d414f238810f438330410f60a8d2d5058e8618021dd505a99df0458c215b50660828e42d1a0bf114485e6861802175b066d87b6c8e4217e305b18208c10066aa105a99df0458c225a10f0b85aec110e6bc0ad50c789c3d996aa1860087754137a1ffd183f85d9c11ce16bb0edd8221c170e082705f38205c2b0e0d17053c831e412f225a10f4c85d843ba61ecd04e6822b4195a1f93042a820128e431ebd04de85f4c180608230fd182e0c17666520a190d4f04bc421edb0ff98352c18762d793a4059486fc421ffd3c90c566414f26921844385a1c2d7617bb0f0b8285cfe817e21a61085f4abc431ebd05e985ba4a8821ff3061d8d7dc3ec60b630699825f41766080304de85f4c1aba58210ffe930862ece08e70b5d876ec102e0d173fa05608616a677c112d08785c2d76088705f38205c14f209d30f4c87e4aef830c010ae98b184142e17bb0b439af0614f20c7904cc8a982a783080105c482f4c18b60a5b0b2d8256c3fe60c0b0b0582c2c1516158b0ecd85d6c1a760b1b0ba587fac2c760d0b16bc82f34196208b10b60833442b0217290ed0832f416da0c3d05b189fec1a657cc18f5e82f0c2b86097d062d8596c12b61ff30b0582c2c2b16174b06858b5e4c1832f1f179b503069e820aaebfa0c9684be831db304a98574a9e837d413ba0c296c2cb60c0b0b0582aac3dd60b1b049587faca683167905e6858c490017d418b189c902ba8309bd0bfd8201c59fe16bb0edd8221c11ce0a79063c856646f81714191fd82ac2a28316bb0bec8ec8282831f950fee5f90616a615d2af20c338c3fc61edb0ff9878ac195616eb0bf58346c2cf20bcd24005c9063baa09c3150487b3c2fca16e934c097e043fe6544185458562c16560ceb054d8766c1a765040b820cb7fc3ff95041840087af419622857045857e063d7a0bd3061d8d7dc12c60ce30fb182d8c155e0d3304be9ce06176608032ec085f643fb2307eaec0c77542fa60c79044385aec148e1e1704229660613aa1db2b4c0c7b6c3fe60c3b3a40546063d7a27bf0bf1858b416c66e818b01825f29d03158b060d8766c11620951186b82d8c17c63ad6a540c34341ad97281945f85cc4110e16bb0fbd5f2062d7617bb0f0b8285c40c17481840082e2417a61edb04ed8576c3bb60bdb0ff98302c2c16090b058585fcc1a9617eb068d85a2c16760c8b046d87e6c3f160bcd0658822c45b0616c10668878443f121da1065e82db4187a0b631ce75e40610020b890f5e85ba4196208b10b609d004d802281b040987f8c1876163b05b187fcc2c16097d054582a6c113609030681833441a525c01848e87a72d8031edb0ff98cf1ae8030b89101088d4412a23ed70f6d56006132a0c72b400c7c743e51480184008bffc3d7950018f5e8a06c2fc60c030fd14bffe19c6088505b68350c10c20d0c99ffc562412ca3dff9e7f87bea5bff1599053c4d7fe17a617eb068d830ec179a0d330fb185db25dff0ac70b6385aec13761dc7048b8d68245ff2da70ff14f3fe2d760ac6967fc30042ff608070b5d876ec110e15bb1c1f4fdfe3d7a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3105b651c6611b21759046a56c66152a0bc4b58cc5f0c181609db040954c662fc6701906718306c13b21ff305e55346610021ebd0b5e82974f35209c322e4857a417d217e90ff48265c166e1f0f054785e3c189e1e4f0f8085ef418fa33d50eea87f94d8314a198518832c2e4331de30f9e8209c2d4e0a1d04e6570662ea63410b60cc8cfcb8d21fc30f478ae34a031441985e9832f4187a0d330ed19c066459e17e2a80cc7754197a083d061e828f487d21765068795fa614121f5339f485aec3df608171f9f88d82e7d309a70bd398fa61a3a1f9ca1f4c2e2417a66ce90699830ec1476093b0ff98302c1616158b06658306c149617ab041d8232c2be20c53056487a9412a20d0f04588282410da1e2d102f825d4192a1e0f2e7487dc4f9d32ee104c4573a69ad20c00b674c300417121dd505d98768cfc42766938b482654152a1e9505648783c101e0d4b05a587fcc18160c1b13df82aaccd52162d06968ff041a1e097504288283c14120cd53cb487dc49ad30cc11e3e82a342d7608270f665e5a613121efb0b5d95dc478f971698f1a82dac3ed60c0b04858286c16761ddb23d45d9a617aa72690ff98306c1a7627bf3534c31cc163a162cb934c32ac18764ba906718d57c11095c6985c482f4c2cba0cbd0411830f4147a175b0fad8236c3fe60c0b0b058352c18760a1b059d8576c15920d330ed1826548f5317e3063982c74459d6ba98fa998e2297530c4b05d5879ac3fb615f11cb882352bb531dd50ba291d229b530c010b8882444198165a9860b826ec118d79a9840087af4bc5277293754948a43bd20be9048087c04ce516ea9841a9c2a4197a0c3d255459aa6149617ab041d857c418a615a4a554c2f4cc9521ff3061d834cc3b46081304ed8302c15960b3b3594592a619960c1b0f6d87f8c12a248a98fd68817ae1532f4905c4542a63df60bfb0b5d821ec3c2e16172794c96843da5772986a5928a4e651672985c482ae4f8524d28ad94c2654d6536029063952ca610da0d2cb994c2f4c1a9608cb0ff982c2c3db6093b3ee4534a677ae0bd30699830ec3fe61f0b0ac587b6c3fc60cbd0f368597467aa7e298f08832c2bc530bd30fe5830ac3fe6160b061d8576c3fc608130fb18955a94531ff30ed18ba82a4530b891deb9df24f8531da30409832f43db609db051e87fcc18160d4b050d82cec159209953fe4831cac05309513400500a61926097cbfe4c2c74bf93095105965bf262c72080919ff5df2617a65bc906998808441c20c3aade4c2f4c18b6165b0ff98582c3db6163b3ee4c7f8cbb931f6306995b726100209b9055c85684cb931fe10ac05172617120bd31bcf90b2454121dc3062d8596c3fe6160b060d834ec2c7677f10fb182f8c2d7a0d33065e89efc459e3ad7069685ca460bd42c98f5e9b1243ec60b6305f19e322e9930c010bc482ec42f620988bc64dc9242c060a03156793fc2e19309bd0f7d877ec2d7617bb0bb385a1c3ffa1fd9063c55d262f761dfb0ac451d2617b20c78bda4c26f4110e63890b5d82d4c57bd534984de82aec3f762c610b5d821ec110e0ce7063c9952615861ffca2a4c7d443df1794984de85fec100e0a070b5d876ec10f60817047382c5cbfe16e498400877541aca09e50fa7825542de209a5053485e8413b172498f5e825f410460c5b0ff985d6ab8930b3d0f145b126197a0c3d3bf89a622a89316c704b2591262be61db2a224c795415097849840b8774ab0930a7917ee82fe2909309530ed95c1262ece7e210b5d82fcc102e15d2afc4c2c5c10f60a06a7c4c30043baa09bd040c83064191e084f05278353c3f7217e531c4c221cf9021686bec4c7754137a15b50b9a8574c102e16bb052385d9c70421d84b4c4dc6243fe64688b8c4c2f4c3db617e30ed1834cc14760cbd060582c6cd7e2086d274051a2617120d4b061d832f46abe0a3d162798a2612a20ac8a144c200417121ebd0ecd82e6c3f3625df0ff98302c12160c3d0bf98352c1a360c5b061d822ec1596178b0eed85f8c1806298f04be820c4146223fb0fc18560415920ab10b7987b044c9d7d09840082e243d7a0bd30fb182d8c17c674090ecd82e6c3f361ff306058242c2fe60d4b04e58316c18760a1b059d85e2c3bb6097d06998af5c2ca223fb04a88fdfc2b020cb105648eb5c17aa09a105345d0263d7a500904be8580c14064ff10ff98306c3db65180a804c316c3fe63fbb2740832f2bfe31ffd37f8c9684fc814ff196678a0baefe30c5b0b2d87fcc2c161edb0b1d8867ad7e3343f117f52fc676fe0d32b9f8c20b4cfc27cc10b7485e242fa674f137b887b7413ba15dd0eee8237c8e6215cf06ae9c7c6180252f130088298c13ea1599053c8e204190e1e8704dd821ec164e1e270ad687b343da226d2a978c7f6416a60c8d063c82e74110e4cf18b5d85e9ae9e317890be9824541a2a171523988333cc1e260110fec9df82c1e30a630acc9fdc614f22fdd0bfc5bdc695a24d70a7b8c2d4c3ff97771864687ff2aee309bd0be98785c3e2e1db312d08254c2be615d30b718305c3ffa09bb062c8b5029ae36d31239887b3cf2e27ae0a2b8d3244a5c17971840082e2417a60a3104189b1c43b360b9b0fcd87fcc1816090b0bf98352c18b60c3b056582b6c2f161ddb0ac082b2447f60ab10bf18c2bca0016c71840082e242f126bb10ff985fcc1a960c3b0ac082b24158209290f1487d743baa0bd30f74832f4187a47b105d9834ca8f63083d0ff88fe84d2c16bb18400830043d7a09bd05e987c2c2b160ccb067582a6c19b61edb0bf18300c3f46087305d9832f42d7a0a5d2648825f417067e210ffe827d4e162174b0b058282c2b020ac13e5885aec104e08170f668bcfc4da57cb1860085f4c15761e170660876cc4b420a8d04a987b342ba6243f0b135c2c617120ac92a888f1bc14161e0b06288582c12161ef50b1d889ba8e632a092e708316c2cb6095b0ff98582c1616158b0ba58342cbec16d318fb182d8c17c6513115049738418b61ff30ac58766c7f760cb0a898c7af417a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f3104ed5259610021ebd05e98304c14261e130b1b877dc129e169f04af824fc167e0adf0fae82bd4b8ca0cbd05cd8302c1436169b2cec571961802083d119f8f1f4571a0cc10b5d82a34e43158658f5e99114ab4a0bb5046b859dc2d1e081f0fcf8297c3cbe0bbd043e8267cca720a1b060582e6c3eb60cbd0b5e820f414ba0823119f85d94571a762506775569617121ebd05e991a9411920c3724cc8306c14361e1b2efc87fcc1816090b0501830ec13b61f3b24a251a96ac4a08010f5e8304c2c6e09f70efb8253c2d3e095f049f82cfc3b7a1fbd056f92c943b36179b0ff98582c2fe608db0ac085a8416ba0823119f823942eca2b8d05b7877bc8e4b0c01119f9d5e43ee20cc0a592c32f42d7a083d051e82974467e2b8d3b12877bc2eca08230bad87d6c11b61ff306058582c1a960acb050d8576c6b0270190b8e9389612a21f28bb12d5fa43ba95625840082e24a28a0a5d3a62977e4a04a3541268c85ac43d6209b10ad8876c4152e0d370bdb829dc11ee16f70afb825dc467e2b8d3be2540963d7a1d9b0fcd87fcc12160c5b0eed9e7e2ef8b0cbd041e830f4938a0975058e973a49b8a17e305b19c92411ca17650f5b9d8142b6d4dc585e987b6c13b61ff30605830ec16760c730699527163d7a0bd30596858b4e03222cf13df821b413b615db0ff988d3c1816160b05d58316c1a66169b04358a82412fa1e9d0fc18310c2d264eb8ba62c200417121ebd0be18580c14065b450f58876c42e921e9d054d85a6c3d361ff306058582c18760b9b04ed8586c88315b45a1a2858b414360c0b05cd8d5048591434585e9877344f7e45c90ff982e6c3f360c3b06058242c16761ddb24a2c31cce28b5dc90bf15451617121ebd05e985af43b360b9b0fcd87fcc1816090b062d830ec2d360b3b0eed8a8242fc61f6305b19c9242c060a031fbf8227415ba0d32b222c200417120bd3040a858543c2a1e5706ab82edc3f6e088f0bf787fbc163e1f1f064f82a7c18921e49050f9ec142b021f5d0eea87af4c30a091b2efc82c2c100617c30b018780c115608cf0b7c83244105e1f4529a49a7e2c30b7a850596858b44f7e1ff3062d8a824119e0c91119f94c12f50b1ebd0b0196214185a1ebd2b029c92412fa08b9062d87fcc2b161d9b0f6d832f42fc61e6d0658562163d7a0d2d13df87fcc18b6097d05b185f8c3bb60bdb048582c2c3f361f8b3b8c832f2f60b17f3068587fcc16160c1b2c8254c1610021ebd25028580c185a5df92482856042fe60d0b0ff982c2cb20b1edb04ad94602920b0c010b5083304ac0a7249047285d94175e1f6f3b02c7dc4eaf1560585b1878342fc608310f6d8b32c16d94a05840087af4d3f25df90b1689efc3fe617f305d58316c2b022a0904be8233c16c61f83062185f8c13b61ddb05ed8302c12160b0b0ae587e6c3f160cbd04369afe41aa20c98b5fcc2004e9f26389065887d4c134215a50fb7577e63d7a0c1b050d87fcc18160c5b04ed9e7e612fa0b630bf15a7e610021ebd040185f0c3c067b4904679d3e418360a1b048d87fcc18160b0b0bf98352c13b608ab0ac085f8c2df216a10671888043e5e3ddf145f5d3e610020c010eea858b44f7e1ff30bf98352c195615810b50833048ef20b9b060585cac2df222010fa28c8528ef31dd5065e88b3ce032086d04ed8321418161f2f0b9585d142df228bf11005d5e614127ce8aabcc200417121ebd05e98204c3db609db0aed8776c17b61ff306058582c12160b0b0bf98352c17960cab05d5879ac1a36171b062d82d6c3fb60c3b042582b2c2b96172b0ed58286c2d360d5b0bed82cec19160c2b043587dac3f361f8b1aa0832f42d7a0c3d051e8297493326439389c994e4ce7217d5041a9dae42c2a0bb7064f831242b02097d048e833d418a6162d0436946e43d3a08830ae2835c2a37308010f49832c42b423ec304d093ae62b4a16e4bb5cc7af4e5720b2d067a85c7412fa1f2904fb8d602e573080105c487af417a660b9225c87ac43b6209f70f4e900a41a6544b985c487af417a679a905648284c3c267bd0b05cc7af419ea753904be57ce6141223610fa987bec2d7673e8b39cda4e4ee32080105c487af417a6753906999346412fa1eb10ed8833d419261e9cba9cc27dcaa7309511ac0594e610021ebd0bda821d42c59693985c4938e417a57139840082e2417a61e010680968e4ac724e39860a828543c69563985c482b242ea20af50596568e610020b89041a970e4159217510f948208416595c398f5e8327c12fa16f52a1cc594416596439840082e243d7a0bd30fde821f4170615bd05b19876414021e013cd482474182a0a150f0a830cc3c6a49d90bd6821b4190a75d905a19b7643db208e522ec5b766cbb20800a6ecc2bd4b3b175d984008594ccbb30b6522ecc2bd4132659d98596877043d3949d98400858b42f820d2cb0ecc200417121dd505e996d64ef920815060a828543c2a0d5705db87edc111e1fef058f87c7c153e0a1f0f1a856041aca16a10f068c2843e5e675905a18214c2ca60b650bb282a64119e16f9064885d141646082f31c48a2faceb308010ad085e8419615b59840082e243d7a0bd3061982eccf3521eb10ad8876c41a6e17b7053b823dc2dee15f70b80825dcff32095906a199964106a0c73058e858b410da7e290b9c832c2ccb31dd504de85f4caf321eb70af29c164a8b21f37064882c8cfc421ffd05cc9a48410f1545985e991c6413721e350fd99dc64ae321e9cb82cc2a642d3247190f4a878d2ff337d9923cc95e642d320d513b8c55e662d260a950fe251e66106a0c730ee282a64163a17650b168594c2f5a0b42beccda664106a0c73058e858b42f5a086d05a18594c2eca7e28b4ccc2ae483314999840082e243d22159106965066610020b890eea826f43d620d370bdb829dc11ee16f70afb85c0412ee1f372d8c878442fca0c9105919f8843d6e1ffd05cc9dc6419620d510b36858c416863ddf042998e2414f1409984de85d9c3dce1ffd064687b0aee334b29045855c66185a) (ReplayFast.packedGroup 6 0x17450639828bc11264dccb116dbf342d2e7a8cbe16c20043d7a0bb50bda87ed411ae16770b47994e414360c0b0af58213465020c4d052e82b3c1386658cb7e6c200417127bcd0f4892664831a5df8bde6d6634859a7dcd0f5e8204c4efe4b8d0ae18dc82fb9b1ddb048587e6c40d14dcd84de85f4ccd9a56cd20e685aec3c2e25a10ed98254cc71277c1382050736137a0887040b829e413a6159927b855b36790209bcb366c5f4c2ece08e70b5d876ec102e0d1712d0986343b6542cd85e98304c3c6609330b1b827dc3bee094f0b4f8257c127e0b3f39a682384d69a095121c692e343fe617f306a588fec6b020cb1051e9ed362f165b4d9b28832f2d69b081304a890e32e69b7d4d05e787f0ce29a0812bea6c2e24c49a0a3d0bae925342ea2438d05648204c1a961ff325c652536a29a714d8b2e8adfaa29b08010eea8204c2fc609c325c68338c3fe609af0bf98352c2e8a15811ac085a84125208d128c65893610020cbd0ecd87e6c3fe6090b0bf98352c1396178b0eed8204c2fc609c30671826bc2ca215812a9c91e3412aa1def0fa9976a42eba6388a3c6c20043c620a6904d0832c2971b0c1b0ecd9c064171a16bca1c6c2e243db61ddb0ff98242c1a961f9b17a459636467e4da8a2c6c7d6416b208d4acc6c59741aea16bd199f82cb2a31b7dd50b975863612a61ed2a0c6c9dfc16ea09db1f9882cb29d1b668d281293462ad1b6965069659a361786468d91a893462f51b08010eea87af417a615e90ef482fa42fd21fe904cb824dc166e170f0f8782a3c171e178f06278593c3c9e1f01063e934643b360b9b0fcd87fcc1816090b06258352c13960bab0fed830ec2e560a1b059d85e2c3bb608130bf18270c3f860ce30fb185fdc141e0d330ba28ca5c101e410d06ba82cb2c21b2341145f50436171217890eea82544159215a9051e92864146208e12ea0878a413d2540d0bea820d414d20c7306788224c2eba54750ac4550362eba4d750b498224c3c1e5475128e5203610021ebd05e9955d4130215e90ef482fa43fd2169704cb824dc166e170f0f8782a3c171e178f06278593c3c9e1f010bde831f43d1e4d190ecd82e6c2f361f9b042d87fcc1816160b048582c2c18960d4b04e582eac3fb60c3b050d82cec185608db0bc58776c11d608130bf18270c19c61f630507834cc6cba08230fae923d411720ab105c492864c51148f585c482f4c197208e1285a825443e620ac9051e935d43f6616930f1a8783c2caa0955068791c943ea60a090546858e4e4323cff04b2535d618e60bd52ff2555d6aaf209c33bf28d9743d7a0bd33cea829f418260a130b098784c12261e330499830dc2c6e09f70efb8253c2d3e095f049f82cfc3b7a1fbd056f980d43eba4875263ac8cfc5719747584aa878d2a8eb1efb05fd85aec10f61e170b0b8be8290eb080105c49ead418360a1b0b0d8786c12361ff306058582c12160b0b0bf98352c3c560bab041582e6c13b61dcb0f65822ac197a17e3041e828f4b8ca0ce3056482b043cf2762531ea85604ea721def0fac82a943d4a0bd504d087ca4197209710b4c5ead610027f350ecd82e6c3f361ff306058242c2fe60d4b0b4d85e2c3bb617e3245a85604e16a1e31345acfb0c196148b5a6ec82002e16b7539285ac34b418da08b0a05ac25c46da57f35840082e24197a16bd041e828f4b8ca0ac13b12877bcb86a4e350bf187b6c13b615db0ff98302c2c1617f306a582eac2b961dab06158560415921f59055287a9417aa09a1065c85a6412e21fc4a71ac7eb43cda0d2d05c49a8d43fe60d4b31445a8d62b1609511ac085d2c1962160b05058fb0ab86b44351ac08352c3fe627bf06a8834b2886b16950468834b4165a1fad0b8e882542fc56035841185d6c3eb608db0ff98302c2c160d4b050d85e6c2bb60cbd0bf1828f43f5a7539069658f562d2a08d104fc5f7562f121dd52ea08a2fc3c5216870f7487fc4ae9179d5840082f4cf62a3541065e85af4107a0c3d051e82974b4aa17c30ee19fd542eae0c770bf78340411026539060d8786c3fe6090b061d8d0043d961f3b2d94834caa9ab1f710fcc822943b123cbd04635a356104e0817058b87b344b421d9d0ae95fd5610020b8905e98a824bbf23111062d8296c2cb649990ff98302c2c160d6b0f6d834ec1076163b349c9c06418a6779522e4834cc163a16b104d8856c4152e0d370bdb829dc11ee16f70afb831cc467e0bd515c685a94ec4a15b6ad2ac7af488aa6055349c82dac3ed60c0b04858286c3bb617e3380c82d8c2c067248a22ac7af4177a087d329c8208c14360c0b0fad58156ef2a679527ca9346419221d96a7cac32443e6d7795856b825dc8b916795840082e243d7a7a950b5887ac4136215b10ed88352414ee08f70afb9d8942b6e719505b187e0c188617e30f528f8843db571958f5e9c9242c060a033a6287a7417aa0a9b0ff982eac3fb60c530b525ea5610021ebd05e993464192e1f570eeb828dc16024999060d8286c3c365df90ff98302c121615bd0b019d89418960bab0fed830ec13b61f3b06298295c2be20d33298c8fe7c7efd7b158f5e82f4c3b360b9b0bcd87e6c10b61ff306058582c12160b0b06258352c13960bcb0b5582eac3fb60c3b050d82cec1916178b0eed823ac933265390bf19a4e4a04a0ce30fb182d8c2f8616030b168773418da1fad06998fdfc17aa0995054a9a05410027d09065885c043c216815840082e2414021e0104ec82b24198a5fe585348314c154a1df0bbf2c200417121ebd05e9835942faa08352c32828042c021e01068082b0492ca64e5040185bd42f860a030f0196d14119e08150f0a8355c3f6e088f0ff782c7c3e3e0a9f050f832443eba0c010eea88cfcf6920cc12a1c8306c12361ff30585832ac11562c2122a4831e43e8a082eb272c2e243d7a0bd32812977e46a820cbd0b5e9172493b2083d051e82974102a161506ab87edc111e1fef058f87c7c153e0a1f13df88cfc3fe62b8d062582eac18b615f104be87e0c188615a53b1287dbad2cb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178b0534822c413423212a381c32f43f36090b0bc592862960741033981c5fcc14161ff30b058562c1ad61d9b0f6d85d2c3c6a59030ff15140e6b0209293d7e5640e17120cbd051e879b46b02172904585040e10020b89200187e24147a3ec33bfe828c42b161d8b05c585e2c3fe60c0b0b058242c13960a6b061587dac14d209b90f5c878d43f42607cbc01cb8845d0158038415830ac1816160b053585dacd5594003bdfe8d6041a961ff30ac59dff610023ec3345a911b440117bfdb5fe8fb0cd5796bfd85c4878d416d6176b0fb5823ac1816160b048582c2c159615cb0ed58286c2d360c2b0eed8216c3fc616bd065e87eb4edfa0b6f0fe2834a440bd76fd84e2985f4cdfb1e71057a87a72f5fb0b890f8a832541652172905b7993f43fe6158b0ecd87b6c197a74fd8ff1879b4116164fd8eea85fcc18960bab2f3e832f41736179b0fcd8302c2c16090b0ae585a6c18561ddb0ff18338c135e0b4522be82f3cc6fa0a5d054e58df610021e9d06ba82bd415be1581064882c8c2d427dd4a2bec2004c2fa717d04dc857043d39717d8400830843d39617d8400856042d32533caf3ec20f42eba5c7d05e7989f43bde0a090fa99cfa42d761efb0ac482384d579627d855285a943eb215f0ae3ec77543e8a1e993c3e82b7c2cba796d0b5e5e1f619220b23053c97194f6920b932a6a581f6db5a1580a03ed6db43c517fbd85b587dacdf7b0c0b048582b6c3bb61fa3040951ef63b360b9b0fcd8216c3fe60c0b048582c2c1a960adb0eed823ac6b0208130f1a85a543f4545bd8bcd87e6c10b6160b048582c2c18561ddb0475826e410261f790f1a53af63f421580bb5ec7fcc12160d4b0bc58d60412a20ab0b55ec200417120c950b9482ac43b160b8b0bc587e2c1816160b048582c2c2b960a1b061587e6c17b609b9065e87f8c2d321fad0610878b2de7b08c71e5e87a22ee7b0801050082bd43d3a0c710af89d5e42d4a1deeb99ec57c42d49533d9d2882002c67b16e9229e50cf67dc21deebe9ed9b345d015d3d8ec4856243ee2753d860483302aa7b169b054e594f6a7c21ebca29ec200417124aad3c769b0f42d021e810f58826c416921749311e820d43cba1ebd0b5e82e6ca04a4fad11a88302c14060b3b0639588f63cba17093e1ec5af4b87b26510f255b0f610020b892eee8212418920a493bee826049a320b9b27d68302c132a0acb053893892bfbb17d30f0b92124e7d177dda6ee87af49a324e8d281293eb446a21603050185f0c132a5b44a1eec78a4bf121db2aeeed6c74ebba4ddda4f68cf52ebbb0b890f5e82f4cbdba16dd05c78d50446a20b9b28128302c2c060a1b0b1657b7610020b890f5e983743bd20be90b4b85c3c2f7a0c7d268c8766c2f361f9b0ff98582c12160d4b06158236c2f161ddb05648204ce1ba0823060892862e1bb0ae50408832e2c1bb0b8905e991274102a0c15050a858543c2a1e5706ab87edc111e1fef058f87c7c153e16333aae8233c15ca5ced13909d3b2eabb0b39232e87d943c6a74ed0fb587fcc12160bcb05d587f6c3bb617e3067182d8c18a616a5055287bc413b1465d8fb79c974c4ba0c5b0ff98f6d2e4bb09c311a88cf52c4bb5c5d0f978338cb0b95c5d8eea833542e8a0bd923ce8287c12ba485d2c2ec5f8c576a1ddaa42ec7af416c6097d05e189dfc16ea23510aed82af42c160a6d0ef587e328f3b0c010bc4877543d7a09bd19ea82e6c3f36085b281288d441816090b05858200c3c06172b0eed823ac2df217e3349c820bc12c60ce505d787a643b2a17b9044382a1c2d761dbb055d8291c158e17670f0b82f1c84da08450ffe896843b6a17530f34825943cc27280a24ec2f4cbe3a4e8d268c9409446a24fad0be187f4cfa1225deaf8ec200417121e910ac88cf543d7a50250ade8eafab63b08010eea83594ea3a0c810540974742fca1d96ae8ed266414366b192efc5d4763baa701d340e9d3b43fe60d4b04e582f2c17560c5b0fed958748c3a170f0fb7973b43dca08ceab0ec775413ca1eeea30ec2e243baa0ac9051e934643f36090b0eed8204c2fc60ce30fb182d8cc83a09e50687590763baa2a09052985f94dc91681d8eea8279419dd701d840082e243baa17e50ef29f7b41302170f05c78783ce9da4d190ff98216c9f5a0d4b058582a54159243ed84759d1d2fbdb61ed040085fbc1a02088124f6994e4197a0c1b051e87fcc680149ed85cd8302c14366538b0f6c7af4e9da1ff30bf98316c85da09cf046785d3c9a324e8d27d69409446a20a9505498580cb68942ed9a69933b4b9db693915048c98299db265d22765d3b61ad61d9b349c913b66a824d18bc76c7af417a60a7d0b3e8284c3c260c3704fb876f43f7a7b6d04ae9ddb667aa0d7505cd9a5b411397b6daab6925b2b6db1dd50fa982b543c120964a9b6c30043baa09bd0ba2829e418f21fd90bec89f7aaadb1e5d05388cf54f2db0a9d05cd9a5b61816169aa4b6ccf543b36179b0fcd87fcc2c16090b0bf98352c3c9608db0eed8d6041026082305728d34c6879726d86a382b1c2d8a0a64a136c300411220b1106605b1b62f1221830eea5d1b62fa61617058b9574288db165105585e1b62d220c97303682b5a90db16b1054b825dcc0db2b8d0fdd88cfcbf5b087b06738ba029f5b4ead05e95deb63df60bfb3f1085aec10f61ffd0f0b8585cdfe173adb6e487ae4db5a1e3504aa82d543bb16dad868c85c642b2975ad85b2822543c6965ad8eea828243ea60cd505ec82594158e16c70b5d826ec110e1f672b66976a29d5b1d9b0fcd87fcc12160c3b0eed9c512b55b3cff040b5aab62b2a1e34a556d20346cba7cad040f87e7cd9597cad8f5e952b4c4596cad8f5e912b414fa54ad8b3e830dcf79944ad85c4877543d7a0bd3311682ed43cfa1757046b831dc2cee168f0bf785e7c14be1e5f329c8306c14361e1b048d87fcc1816090b05858352c3c560c3b05cd8276c3e7608ab065e85af4102617e3061e828f414ba1fc30bc68338c1a660ac905679f0b43cf20caf05d982654c7aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68d30409916f43f457fb3b15996ecc6b020d4b0ff9827ac3b361edb200982af2b767080115bf85af43fc61d9b05cd85e6c8f7a0ce30ff98302c2c1617f30f3585a6c185608d5054e87ae43ce21f590ac0586ce180217890bb38239c19ce16bb0edd821ec3df608070fdd96ace3b1215890ff883024a5674d330f1458ace2d7a541334115f2cefba64f330fef5b2ce3b560c0b05cd85af2a9670c011ff085e22896709bd0f7d82fec2d76087b0bb38785c2c2e25a10ae98bc442ea61ffca799c3004467e78d30ef79d4cc15be0c1d0b86827342c4e17bb0efd90cce3b12158906049524c9a670b7106605d4ce1712165d2c199b0cc6b022b7f2a0985af4bc461d9b05cd879543fe60c0b0f1585b6c2b96172b0b4d82b6c3cf20ae3054e87f8c2fc609710f38834a43f863ea10fd15b0ce1a960b4b0ff98302c3b36159b0f1e82af2b0670b8904aa97f4c3fe6158b0ecd900ce157a0869065857f4e10020b890bf982eac2dd616a50bd4827c4157a1581058685e6c3eea160b0ef582132fba7080105c49054c3f120a3d23a982b7c2cba0abd0ecd82e6c2f36085b0ff98302c2c160b0b0bf982f2c175617eb068d829ac18561deb047582f34d1a678d30ef785a94154a1da904f885db42b020ce30fba827643f86164cbc69c28243ea62310b469c200417120b5504aa87ea4135e1def06b6996b4141a0bcf0ac087f0ce75947538ec694d4c96a60955219e52d4e3c6a3fc92ea954d4e17aa5d530ff98562c94315d53840082e24175616eb0bf58346c179a3ee10ef782a942d4a1fa10ed492a02c2a7162704e65054ed62648930b2a826f4467e6453056f859742d7a1d9b05cd87fcc18160d4b0b4d8d604153a0c7104b88762416de0bfb29f1951d2c8a75d9304de9084c6b0209290f289524c156215890ec587bec17f65475060585aec10f60acb0bb38785c2c2e1f2912d08574c12e20b5305b79f64e17261ffcaec9c77542e5e5e9305a2826bc2c621e550658877bc3b1675792df18302c18e20b6f0ed587f12bd274e9304949b84a9d2717890eea85f4ca9261589235187bec2bf616bb0edd85fec3c2e0bc70f1489684167a1db5042a876caa9270c010bc487fc418121e292f5183302912708010f1a835ac11d61ff305858312c1756085b065e85af4107a165d056f9d894afc56b13860082e243e2a0bd52a098597415be233f290985cbc7dc21def3709832542e520b6f05589938c2b160cc10ff985a8418960bab399e5b84e6b02438d06a587fcc2b161d9b066d832c4197a1fa30f3685f8aa42716951ac09084e1a96174b0ff98582c2b160a0b2ff15504e171216bd0ecd82e6c3fe60c0b06a585a6c6b020b29054e5004e3fc60a6d052657f8e10020ab10658820c46f6957e38ef785a94154a1fa10af856f8e137a1f5311b09a38ca15153e385c98764ce1c543e384169cf0c175a633d0bd19978c2e5d55e38b6285992cbc771e3051e832f43f3669e384859278e2f1642c2b8f1d158cc48609c3307187c54c4c60cbd0b5e820f42cba0adf2f9c971943bde64e305b7832546b020d4b05a587fcc1816175b052585eacc4fa0822b271c26f43ee254d50ec49a38e17261d933bd65c38efc42087b2c115838e10021e3506b582dac2ed608eb0ff98302c2c160b0b0bf98312c1a960bab05658572c2d360c2b046d8216c6b0216bd3b9e85974f6461580a2b1c595417aa77a33131832f42d7a083d3fc1859743fe60adf3e3197ce42fe60d4b0591877bc6b020bcf3bfe9748c3b16696d337e5898e3b3676bd0fcd5f18e18021dd5065e85af4107a7f832e3287fcc3b020ac13b128352c3bde35810f2a9748c125209af05e782d14fba977a38bc48775413866ca3065e85af4107a165d056f9d894b8ca1def0f2a826bc168a46a30ff897a8c3c5209291ac08352c2e961ff30b058562c2eb60a0b3bfe8208abd4717fb05039e5242d76087b0efa9a3528d471dd50ac487bec2bf616bb0edd8785cbfba0bc712d0821543b696ca384008766c1736179b0ff98302c2c1617f306a582b2c2b96169b0615877ac11b63581337e85604f646165d06ba8283410997b23ba9c8208c3e520c7104b89d5e42d321def0fac832e2ba4708010bf98352c2b0235810fac87ae410560c2b06058582c15960a1b0aed9d4e491521fe2af11c2e24a4465ec31ac085ca4d4461f9b3d11c242c2f160ab0b511c32f43c7a23a504cd5488e3c6a0d6b047587fcc1616099b042d91b0ae8470b8921619ed0c2f1672c30f1a5608ee8da1ffcb411c216cff860b0b0475878d2c0470b59303e5008e2f421580bfe1c766c2f361f9b0ff98582c121616db06158776c3d721fe3068282b8ae7877ac326a182f54bd8635812ee1c25441562158b0ec585e2c3fe60c0b048585fac15960a1b0fcd85f343e5216bd0b8e878b2bd870d4b05a587fcc18161d9b0acd91b0e3c7a0cbcbd61d0b0c1712178b2c619cb0e12160c693161c7e6c197942c3840082e2488da0cb1043485f44197a15810ecd9e30e3fe617f2ac61c2e242b16178b0ff98242c17561f9b0b5e832f42cba083d0bd482b7c2d4a5f390ef75ed0e17121f6b04758242c1616178b042d90d0e19620869065e5750e2b760cc0b6a1c2784cb914d4385c49d90c197a1d9b0fcd8216c3fe6090b05858352c2f1608eb1ac0878d42e520ab0b721c200418421698bb21d190c3fe6664384cd878f28c87158b0558825446b020b4b06058566c3c7962438eea82eb4c67a17a30b9792c0c179e1f4526419b1b4e6066c832541832f4d7064f8306a587fccff07158b0f6d9960c19614f839ac09140c12a21e35055887dac1216178ab5c1c23848b061ff306a58d6048a0609510f1a87dac1216178b0eed9d3f2cb071e6d0ff15160e1002158b06b587b6c3c6a1fe322818338c3cda0b4b04d7822c4181665ad0b6085eac3bde1581055287e842d494a838ecd8216c3fe60b0b06a5823ac8a061e34b641c28f4b1054c838403876ec2b7608e726d495b34ba815883b98191c0c14620cbd2841c20043b361f9b0ff98242c1396) (ReplayFast.packedGroup 6 0x74c92e7587bec13f6547504c185aec137670c904c385e1ca3e5445ba66585af2f0b7769b047097fac156e599b06bb83244116e4ccb3c6599aac19620ab1040987f8c10a216a329cd85aec2f4e6eab065e54e6e137a090705c38205c140a15d30ee98260c16a616590ffe9e66e3b267e20accdc5974d33716bd24cdc766c2f361f9b30cdc7fcc2c16090b062d877ac3bb624c0bb4dc26f4e9921efb04fd877ec17f644b32a3a85aec137617bb043d8261c148e17670bc385a1c2c4e16170ae99c26cb9d60c79244dc260cca91709b84de822dcba360a111f61835dc2fe60a0b068587fcc2c160b0b0f6d858ec12b6281b0bbb85c3416a61ecd0f4187ff2ba3709bd2ff59e32c156e66ab065882ac410261fe305e8821442d4609630402825e49f560844af0dc59cc3fb96e1ba2f5822dc11ca176504db876dca83674c9260d82a445d0217670fb385aec13761f470b639206a9837097b220d835eaa8371efb04fd9106e2d7609bb05638231c90371665066987c92a03708e105089d324f0060d76aff5c200417123f3521f5894e41876163b049d87fcc2c160b0b0ac58282c11962534a1f5c200417121edb05ed87fcc161617f306a58ead28bd756cd0bb387d9c2d7609bb0f7d87d1c2d8e74c90adc876e418ca0b253b75c76dc16ca09b6b375c20043db66f6b0ff982f842dc23890b975c7af43fc61643246582932f9d70be1109b573aee9923481053c533ae17a608130ff189dfc3b4670eb06b1834cc80163182b875c7af417a6097d2ea58316c11e6267eb7b5c200417121edb05ed87fcc161617f306a587e2cd0d54b6b84de83244e9921efb0efd85aec2f7617a70bb385a1c14f20c790acc87ff4158616c3042e525ae17a64ccb3a359e32c3fe666ab27958204c3fc609a30ed19442cba95466b8600826f42fa61f2305518c404100a0b210ee8509ae13461da3171c571aead1a0812b635c204cd2ca092cba35c2004171217f306a58fb0cf196686b855897eac1961706b840082e24b9c268b5055897eae88da095110e853eae1586474abbd5c26f42fa615fd0f918228c19460aa30f7b87c7c14be0c3f05be85ccc19be24eb060e85ba48e6217deb2d5c2ac418b61ff30ac5566ae3d7a099f18c08864c12f951ab8ed98598c100941ab851e828c41ad95eab869e878a2dd57083d0f3685e742e1a1776b355c7b6c2bb61ff30b0585fcc185609b930a587ae2c5571dd5055a87ad4d8da6ccb0502532ae18021dd5055a87ad4d8da17fb040385aec3b760b870add9fcaac1571e550f1a502ae15e651cabf95c33043da20a04b795c30742d994f2b8f5e87f2c3db6672b8f5c8790c3fc57b2b85e987f4c18665e2b040987b6c13b615db0ff98302c2c1617f306a5879ac2e360c5b042582b2c2d360c2b16bc826e43d72410b05ea9552abc571ebd05e987a8c10e6097d062d8296c2cb6095b0ff98302c2c160b0b066587f2c1ad6096b0ba58342c13721eb916bc9552c3c69782b8f5e82f4c10261fe32fe5856f4d6961633067998e2abf970bd33fde96f2c3f46693906b18336c80160d32ade5c7af412fa724b062d8204c3fe668caa1e5c2e6cdf7a1f9aaee5c5af456fe0b9b04098302c15b61fa2a2e5cba0411ce61b30edd8201cd8d971cb9c508ba02a397464b05c45872e198a627ca0e5c5934149a08610610856029d976d4304005db2e3baa1d950af287e6416497acbbc6582ac2b5970c590eea87cf43da20a6305fa828142b5a085520a05b32eae9617faa665c766c8196265caa65c7754155e0b450f175e32e2b1627211cba5a32e19b61fa2a465cba0c3bd570cb847285d943b5d60cb8b918274a81971ff30bf98fb0abe970c010ac4858843d11774b860e85732ae9716bb05c359d2e183a24eaa3a5c5c1c148e093904225ad2e3d7a0b030f51826e4d8161ff30fe55f52e2cba0adeaea5c7af4590a0bd2a6a5c7c24b87a0abcaaa5c200417120cbd063482b248b1a15810fe082f043e51614b840082ac419620bc120115b92e3c2e0c1727945d92e2b122ce10404833028c970c690f1e5e92e10021ebd0ef4899741979724b840087af43db615db0ff98582c18b60c2b04be877a41371644b85c487af4134608130f6d8276c2bb61ddb0ff98302c2c16090b0bf5829ac14360c2b0fb585f3413721e350f8187c64125a17290aca58e2e17121ebd27859322c2f7a265d248587b6c13b615db0eed87fcc1816160b048585c6c426a0a6b0b4d830ac3ed609b90f1a87c0c3e3217030aca82ca4b8016a8b8b2c82812951717890f4487bec13f616bb04dd85fec2c0e3528a645c20043d7a500b0ef4826e410560c2b06058582c15b60b8b0bb58576c3c6a0813308587e8a9e17080105c487af41a020bbd30f99242c13b615db0eed82f6c1816160b048582c2c2d160c2b0fb587e2c13721e35055885ca42ef20cd0a485c2f4ce2171fe32885c23cc1979610b867c82ac282171ebd04be87a8c11321f030f8c85c0c10261ddb048587dac3c6a099506b897002a4170bd30bb58576c3c6a087304095b02e3d7a0bd3062d830ec1a6669392e7685dac1606160b3805c30ac1371500b8f5e8dc8482e5400b8ff9830eaffe71ebd132e8d5049be6097d04d18204c3db609db0aed87fcc1816160b0bf58286c185617cd04dc87c0c2c594df385e98316c2cb61ff30b05835ac3db6163b349c8955c102551f384bc82012c3e70b9b0fcd916f4df795ef38600831c42c427af30b5085fcc2dd652f2bd79c300419820abb0b5d825ec152152f3840082c342b020a4d0fba857acd2da169cba79c26f43df644b3285485aec190609a70bd385d9cd2e61ffcb079c2e24137a43e30aef9f2cc138661b3174095b3415be0bcf0b2e9fecc3f1246730fef9c5cc3bde0a090fa985624a1521efb064185aec3ffa09a70bd39a5ce3d1a4973868e82172e2e709552fe987fcc82e71fcb06b58336c3db609b90f1a8204c3ef21fa2a339c28f4157a1d9b05cd85e6c3f36085b0ff98302c2c16090b058585fcc179617eb068d829ac15b60c2b0eed823ac179a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50e784138589c81cf16bb0bdd8785c142e4f6792d09bb1aeecf796732b394d9c96ce43672db3c237c192215cea5b3c5b5c19220b96a9b3c22dc19220d76a1b3d069cfacf4d670f678333cc0d94d678648936a4aacf161f119f5959e2f9e0c910b6f5e59e3baa09bd0be99cc9c2b6a1eb50f74827a4f4ce0d13055985acc3c6e0bf70ee98e5fcd8d97a678600826f4b98e5c670beb828fc2b9e096f3ec390a9ab8cf178904de98e9c185208370b6b87b5c172e0c5739d38205c142e16bb0bdd8269c2f4e0d670bb385a1c2c4e0d1d053c831e417325ba78ffe92f1c18721656b9d3c774cf3365826b1d3d069cd54e0c6f0bd785d3cd8da233f0bfd9e524a92616bb067d87bec110e0989053c85e6411e141a784de85f4c3e4608a3065182a8c13660b7d0b998277cfe8e1dceb553c3004137a7d8727938333c854f64a70b5d82aec2ece5827050b85eec9d0d64a786008221c102e0a790ee99609c3b320d2506738262410f60c090fdd833029e4f6c6d3ca485fec172616bb3c245ec9e2b121d890ff883024a965732784de85f4c924e0d130589878dc17ee176f04e98205c2c2e16bb043d82aec17f67686a493c30042f121dd52e6392b1c18520a29041b831042b9216d70f6b82e5c18ae78d30b2b91b1c3b1268270b5d8221c102e54273f1082fcc3b261dd2aa13c7754137a582704da90a1ab04f458704de5a09e137a170704d385e9c1ace17670f0b834744b426ec7050b85eec2d0e162725e3835f417323ff0a5e3c7af4137a17d30f9e87ff417060b5306469c924139a0b9d06018307413ae173d04f99026412b21fd90fcb858c419c631e122245bb1e2fa615d30ee98254ccd8f1d930ed951b1e3df67d870b5d8785c4b414ac7ba6387b3c199e15cf0ee79921c2e9d5cc78bc487f2410524086ba63c26f42fa667470f918228c19460aa30f59826cc16fa173304ef9fd1e19be24eb060e85f7c551e0bd11f4f59d1e137a17d327c39de1c18de17af39a3d86cc467e694721a3c7bec17f654750b5d821ec3c2e161712d09151e2ba6095305a98f0fad28f433306005251e3c2e0d17058b85aec3b76087b0f7d856ec140e6a46bb23d211cf88e66478b5d85fec2ece58873523c30042f1215890ec487dc42ee23382be23c30043df60887040b856243b121dd30fb88349419820d61043c5211e137a0abb0fdd85aec10f6081706739be1ed4f61dd2a7c3c25bcef0f1dd504de9a61c136a7d873b4382aec3f7616bb043d8205c19ce4586bec3c26f43df60bfb0b5d821ec2ece161722c3c574c3ba60b533ec95a61e180209bd2b439da1c3df61dfb3f43c5aec2f7617672743c5a1ce90d7687ae9e83002ad0f09bd055d87eec2d76087b0f7d8221c102e0ce70ec490a1e14f20b99069287ff416a609d2ba43c29e46cc20c78b243d86cc467e48872c43c2fec10f67a7aa443c56243b1217712a495821e8e0e097ca043c7bdc136e74c90f7d82fec2d76087b0bb39e9ea8e0f1ebd0bc18d93ab60f1ebd06018780c2df1730785d1831caa60f0c0104438321c2d7609bb055d9c9b418f608390550833028a0f16950f2882be2b20f17f10f145a41e3baa17d30ada85cd4d8da1ffb0503826ec10f60897058b99122ac0f16bb0bdd82aec2d0e2b6cad03c7af412fa1fa30bc185f8aa40f1ebd05e99901c2fc60ba30601834cc12fa17551b275901e3d7a0bd305f185e0c11c6097d06998280c3d2a0c72a003c7af417a609951fbf825f48ff617830bd985f8a8ff7080105c494fec1a521e711ce85cfeeae960a46a9fdc2004133a1f290be087bd2bbf716bd15bf8766c1736179b040987f8c3fe60c0b0b0585c6c18b60c3b057585a6c3bd6091d377dc20043d7a0bd3146090dec12fa0d6306998768c2f66089d054e820843de942fb840082e2418a20d290ac082e84161154fb85c482f4c11e608690f1e563ee10020b892ff585af43b360b9b0bcd87e6c3fe60c0b0b058242c1a96168b0f2585e2c15920ab10658876a419a21dc1058450dee3d7a0d03048182272daf717d305638785c66221664b2bdc30042f1217410fa082ec42f621fb1043885f243f9208290f7b82fdc2f020a41293d85af2ccf7164d06818204af4f709bd2a3a9a9ee3b260b932c115c9ee16ca773aa93dc20043baa1ebd0ecd82e6c2f361f9b18ce87fcc1816160b048582adc17960c5b061d8572c18561deb0bc58776c10261fe33add87a8c12fa17630f219cbac2d6e0d7705a285d7415626abb0591822dc2d720bc117c05d6ee3baa1ebd05e9834cc11c60d630b5b9c3ac168a0b030681859341aee175d0400832c4d5760b23045b85ae42eca17a10eec5aaee3baa44bb381d87654116e08e504db5f2ee4cba16bcae5dc2f4c18763dbf0baa834caa9772eff0eea592ee2f4a16d2a25dd7fac156e4ddb285d87d74b3360d76a85dc7754ae761eb50fa287a24116e17653b9dd12cc3b6d573b8400877543d7a5fdb2ccd85af41aee1d9b05cd85e6c3f361ff306058582c12160bcb0ae5830ac2f161ddb065882ac410261fe3042885a8ce07608b7047285d943b6e44b30f4485cd4f87616bb05c3828143c3216b90f2185e84160a1dd8be1dc2004137a0ac70bb38599418ca175304ac87ff42d72080305e085a62e0770c913a64973ac89661e993b7557f6e9fb66fdb8b2e835da9fb71dd53fad822dc2eca1db7225987d4c3d1215b50b9a8574cb55a1664a1edc2e2412a242c305645b76e3b821580a6edd666c1aee1f5d0eea9456c3cba755b3fad822dc92d678cb335582ac410261fe3042885a8c95b60b450b5b85d8c11c67b2b35a596f2a95b71dd53e6d87a242b6a17353c2d5f36e137a1efb04fd82feca8ea16bb04dd821ec2ece1e170bc38585c4b420a050ae98260c9ee17f5b8eea826f43e8a0c913a64973ac3df60bfb2a3a8260c2d76087b3da485d9c3c2e1617063c9756e3ffa25a105618574aeab71dd52665822dc3e8a4b6abcadc5ddc183a1dfb0b8685eecc2a5515b8eea826f488b608b70fa285af43f36090b0bc58776c15620813042885a8c1922) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178ab717ca60c1a954e2f865882ac4f87a42fab317c76a42fa26ddb0584568be175a633cb517cf8fcca794a2faa1787b3c179e08cf04e78765c3e6e17f7056787fb4959d542f8eea920bc129e169f059f82f94cb19482f840082e24103a77cf064082a043d220ad732d5994f2ef9f1dd505f29af3c1a6e17b70b7b99632d79f63cf0af487c3c189e658cb1e7ddb3cf59e0815044785fbc3e3e0a1f26d4994f42b760c5b0edd96f9c58c21ff3068b82ebc1ad625a1349c82d94b8321f6ebb67c5e7c3ebe35411568994f2f59f72cf0b478263c959f0bc332675cb3e9b520abb0b5d8205cd99e0cdf2ab35b33e178664cf040f8297c5e7d64cf85c48bcdcca7a0c5b052d8596c12b63f350ff98302c2c160b0b0ac58766c19b61edb0acd85d2c1a160ab1306098d3c10d2165d055e58d3e17120bd3056482544197a54fb0f1e9553e2fc61fd30fd15153e2f861dc30fe182b7c15ae1e8f04bb966aac29f09bd0be9877f417fa0c13068982c4c17ee1e4f0f2f8d974d89e6a4fbbc785b7c3f8617cf04e98205c2d760abb26d45b13e2dd2081d06a29de3cb33616dea227c26f42fa652b7047091e3cc31e1dfd05fe8344c16261e3705fb85b7cef1f09d315c68f504102d478f8bc485f4c13ba1ddd0eeb85f5c11ee0af704278317c3dbe08df16bc8ae343d7609bb345a91cc4194e0bd105ef830742e1a09ecb0c7d9a3c18de0c570bd78243c10de09b706b7981b2cd1f0c010bc49023c2d220b910fc8830a4152e08370b6b87b5c5af2473104eb830742e1a508f04538329c2d7609bb040b8245c9ecd508f84f6820f41979408f84de85f4c9e1e09fd32eb53c3e180209bd3687831d414ea1f57053b8307c2b3e1d9f16bc91cc4173e0c1d287382b32da1f42770bc4877542fa6500f048a85c5412ae17b7043b8247c2c3e2d7915c682aec3d761fbb0b5d826ec10f668b5239882ac47e6a0b8704138205c194e0ce705e88347c10a20c2f2c13830742e1a09b50566820142d461f2d0bf18258c2bd9500f860085e243baa17d32df3907dc2d620bb10bd887ec410e20c9706bb8b5e48e623f35236385ddc156e1e890b86876542b6a73a7040b8305c2d7609bb0bd38785c118e179d0f92824f4cd8d41f795c6825dc18021dd504de981b4467e786d05af8b5e48e623f350baf878bc81ee16bb0fa385f1c15ce081727b39ce9c122e0d1705f9826ec3b767e210fd385d1c3b4e0d1d29bb503de180209bd06a38269c2f4e17670f0b834749ece0c1704dd8231c3f8e16e729bbd35dc131a1e8d066087ff417ea5e76a6bbc30043baa09bd0eca9d9dcbcee1ffd05a98217418120a090644833043d8a76caaf3bc2e4c10b20a630ec15d9de180209bd0490833042fea0c610ac187a0c10ba17250fa987b1284ef0c010eea826f410320a190b0c87a5c1a6e173706478563c131e0bcd16bc83314197e091d239882ac47e6a090d0ec7821442cf20c0f060e85c34117e1d9504df85afc18fe167f04bf82dfcad6e16bb04d38785c1a3a4f670adf8305c142e09ff04dd85eec2dfe17870b13823fc180a0acd0f9687afaad6f1f47041385c94164a0acd0449831c412ea1e9ca95bc5e24966e15970b9b8323c109e0a4f06a78243c816e16bb0f7d8205c9ece0b17043d8281cd8da7b36a05bc5e242ff61e17363689684dd8e1617043d82fecf66f15890ec487fc449214b3784de85f4c826e1dfd068982c4c156616b30f1b82fdc2ede09d3040b8585c2d76087b055d85fec17f66c6d3523504def7ae5cc7251b9e8dcb46e17d304d987f5c106e79d6bd1bc5f5cdbad5a37b91b82a5c972d4a37862b9b75ae46f178936eb85a44185216d70f6b8b5e4f06e16bb281b830748e6209d6bc1bc209c8e6209d7241bc30742e1a09cca81bc26f42ece1e1712d09609c142e17bb0b1385734139a09f53bb85ef5e180209bd063a829d4183e159f062f8597c10de50e70f665b75eb98e69d70be987acccbaf09b30feb9e75e2dee77ab04ef5a75e137a17d33e6b87adc10ae0c6f04b785ebc14de2d79119f9eb5cd28e61b321a35eb5ed8da17fb3ca491cc42d7609f50b378209cee957cd78bc485f4cbeae09dd0eee8775c11ee1edf046f8b5e4d16a473105e882f7c183a170d1cce827b2beaf17890be992e5cb72e09570ee4832cc123e161f16bc9c15c137a41570b5d82aec134e17a706b385d9ced0e0d1d0efd85eec2c4e64570ffe827d42b9a4731060e8347a82af09bd0f7d8209c102e15893b4387aec17761fbb04dd85eec10f61fa705b382e9c19ce0d1d322b87ff413ea0b930f668767413a564578f9e82d4c191a0b9d04e6830742e7970578eea856d48e620d1f060e85c34139a08270b1395e5e2d7617bb0bb38285cb04d5b978eea9885c13794b978eea85edcb02e15b5279350e5e3baa7c970b5882a5c1a6e17b7053b823dc2dee15f70f9b825dc3d6e4f950bf287d74fe2d4197adf3909b2fd2f5c490ed957a5e18021dd504de9ca5ce74e25a105f98785cfc4216bb04439d21ae52f0c0104de8205cfd0e0a16be4bc77543fca6c97af8b85a44192e1e9704ab87d5c3bae1fd7051b82b5c3b2e0857304bc7d7419227f17b08b9605abe2f0c0104de92f9c10320c1906478213c149e0d4f0ffb8263c121e1f5d0648821e4110e40e70b435b45e180217890eea876442f220b97062b85e5c3e8a1e990eca96122a22f16e920d35845e3baa09bd0ada87ad4d8da17fb040385aec3b760887040b8239c14f20c790ae99226c3ba56217ac0b856d4d8da17fb04038281c2d761dbb043d8205c11ce6f86ac0bd251c4b4248473323826f43df6081735238774c100e0a0705c98764c3b76087b04739608ab7cf15bb1e089211a97cf175d3ef39d79c2b3e0c910b675f79e137a4de70efe9d79a9bcf45e73af3c5ba4eecd55e7b3a387da4eecd45e7860085e24137a0c75053a8335c3cee0c1f0acf8317c2cbe1e41057e85b3c10de1f5d0f668209c2c4e1e270b5d85eec10f617fb0b838785c3bf60a170f439b1b44b4215890ec48774c2ee20d250f1485fc47fe1) (ReplayFast.packedGroup 6 0x7bff050f9266c157af8010f6d8576c3fe6160b04cd8316c3bd61e3d0b2682934181a177504be7e0063fc6d00104f5877ac3fe6160b04cd82e2c3c7a1e6d249774006802650ef1460780062d36169cd000c5d9c3c2e2e8117d05fffe3baa1ed304e982fccfa7977ff8eea856d4d8da397f0f695effec0da45cb2dcb5affe2d760ac739ffc7d4c14121664b1ffc5e1c100943ff862d830ec50355dff9741830aadbff1ebd0bcd87e6c2c16090b0ef58776cccf559ff8ff9823cc718149ff8f5e82f4c14fa167d06098284c2c261e130489878cc1266163704fb877dc129e169f04af824fc167e1dbd0fde820cc14667ddf059c94efc9f7e175d39bf8d9741712477f05648352c16961ff306058766c2b366fbf26d782af2eeff17fb0f0b9fa5ce7d1477fadbf9befc2d795b7f8fcd9898cbd3e43cab9bfc2e243f127fbf1b2e971fc11ca176505b7877bc3ea60a09233f82e24ae7e0abd041e821a4147a492f0fef8562ce9e67bbf0ff99ec9c3d125ef3056f519fed8da1ffb040395cfc13761dbb055e87e9c3b4e083d31f4571fe9a7e7f3f0b058282cbe7e0adf17408239c19ce1dbb043d8201c3f766c6d15c6983caff7f1dd50ff29befe87be47bea7dfc2384da7e0a5d1b2e91efe8b967d4abddfcba042e1a1f67159f83172e77f61b3174054efe887e40bf06b2823942eca0b6f0ef7916fc11c2175d2fef516fefd7e0b890b5e8766c3f3662630ff98242c66fa43cabf5fc2e242eba5fdf2df3912cc571a0adf2b9f82af4107a0869051e924bc14121f530ac582e2c3f161ff30b0582c2c3bd60bdb052687f8c101a0963289797bcc3b2669070f44502feda7e5b3ebf9fdce7c17115f3f8615877ac13725d3f0f5c55cfe3f36205d04859278c87955b3f94c185fcc6d06160b0615826e43d725e2f30a5574fe83960800b69fd032c63054d3f840082e248dde743f0ff985fcc2db6723f0b05859ac2ed6179b0aed878d4157a1fe3051e85ea415c61f0904a58242c145609b9301187ae2e47f08010f25830ac11121f0904dc87ae43f824ebcba1fc2e242c961d9b13b6510fe14ba365d21ef877542fa64fdf04de85f4c2cba7347056f57f7e11ca5b9705b753f7e2b6a6c6d0bfd8281c2d76087b040b82c5c97bf1dd30ae98254c587e7948a1efd81b4fa957ddf8eea82f3c953e0be524ef9577e9b521fbb043d8339cad9a175d119f5277ec9be0a5d3b6f93b7cd8da7edf8403876ec11ce56cca76fd86ccad9976df8eea826f42fa661170b2e82b7cc366695f119f9a51c136a1efb05fd951d42d76087b0f0b8585c8a8d64dfb1cf9497c973e1dd50bae96e5c16de555f0ba287d14135e172f044a9b2cce4be3983354f82b7cf1a6233f34a3877bc3bf60b650f2a85eec2f8a0aa50b438786412b20878aaafce60cd53e695f056f5e57e3df638a128af5a57ec366233f34a39457e137a1efb0efd82feca8ea16bb0bdd821ec3c2e16870b0b8968414f20c79244d8574ae4bf298305d55497e973e4c5eb12fd6e5cc1e60b6f05b29e34c3bdd4c5f8eea85d74b72e60f305b7820d416ca6cb30ef7912cc2b121d890638820943c325b9f0b5d8221c102e0a79043c826d466c15b9f855d85fec933d4b9f8bae9845ae73f0b8b0bcd900cac73f0b232b6682b7c2ece08e7067385aec3b76087b0f7d8201c3f766c6d20cf5267ed48e5a9f30799ea7c16dd419fb74f85d74d48d5e9f8f289e88add3f0b6f1cc19aa7c2eba60f32d4f9ea7e16ca1deead4fdd92c18016a9fbe7582002953f53ef06b285f543eca0ce50ef782dbc3cba491f04709c27c1712556d056485d2c2c160a0b16c15c27e17121dd50fa9830445b060ce1056f85fcc10160b2306ae87fcc18165be731c48562c3b361edb0be582aacbd2e5da9055e8204c2bb21f4504d7821a42e0a172f05bc822c2923f5fef0fa99b87cfc3e681f056f5f87e16460d5d20cb5b87e3baa681f056f82c8c1aba5be731c49ddbcbd2e5da904da87d14135e58270b978205c87d63a810b5d87f8c2bbe0ce3281b830743fbd681fbbb69807c157a205d21e55807e171208692f17924babfdf0b893df7955b415920d4b0ff99fe0cd8657bef855e8766c3fe60d4b2ab68d602a7df556d0f2e8f60c171271ef05648352c2e961ff30b058562c2c960a0b0558966bc925d71ef85c49dbbc157a4d4b0fcd876a41216178b24975dbbe171217a90434986ba8ddf0b89063482ea49a956aefb2d787f8a95df0b23045b5cbbe16460b96a977d1dbc2f1162ef8acc8266474c17cef85e9996bc11e6099b26b7978ac3fe64f2aa277c2d8cbc564d6eac77c26f42fa60d1305898274aa1df21a132d7583be3b36091d0ff985c6abedf0c79061c820e44fbd776fb82487752aedf08172b038285a8edf17fb0563901f2b6df17890eea826f42fa60d13058987c4c3c6e0bf72f3782fba9adf0bd30699830ec2c761ff30b0587b6c2cb62a0927958204cd6965d4aa0b7c237c164615ceaf37c274c102e16bb0bfd82b1c3c520ad5173f5e9be12a20ab10f948762ce4df0c0b0565549be137a09fd0afe820dcf75d5c6f8600826f410320c1905879aea410f1446f8bc4877542ff60ac70f1482b5412c9506f844385a1c2d7617bb0f0b8285c4b4216d2bbd7c5c94cb5209d2b3d7ccf543cba73aebdd7c7bdca22d5baf8f5e85f8c2f060812b9d7c766c3f361ff3048585fcc2f162d832717536beff061e3cbad7c34bce3e216aeb2d7c2f4c11e61e3cbcd7c8cfc84d959af840087c2411120ba136ed546be180617e2b0d7d24bc3e12225d05c557abe3baa16e925178770c3f860adf056b8287c133e0cdf0faf87a3c12ee2a09062d8296c2cb61e5b04ad87fcc1816160b048582c2c2b160d6b054d8766c3db61eeb0acd85d2c12561feb04d58326c1a161fe539978239418de081d383593c3ae65f7d2f22a782e24103a4342be97c2e243f12752f0b94954baea5f652f0f1a554be103a0ab0b297c2f4ce25e0af3040e91cc43c79492f840e832c2e25f081d065e544be13a60c5d26788205afc5f40ab065e578be7da6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d6f05a585d2c1aaa0c0b0b058292c2f561eab30e56fd863baab361058785d94f196bb610b5d8269c2f4ea341068e821743b2617952854a5984ef5dbb6185c3b6d86bfd666ab05588303c102608510b518ee3366c352ef0f3285aec2d8e1ec70f7d8205c1376087b0ac48569c122e0c67068eb96849ecdf561860082e24137a1f890494b39041aca0835047285d942cbaf6c1733082304183216190acb85cdc191e0a4f06a78243c161e098f2977828243ea616bb0f3287bec102e16c70f63826ec10f6e880cb30c5d342b11e661860085e25a8c21f4105d885ec43f6208710be487f243dee0bf70bc082904136e0d777e3087a243df671cb23637f1863baa1735055a9b86c8975ec6184de85f4c2ece1e170ffe85e4c3b65d461860085e243baa09bd43d0829d43cea0cd7060f8597c1abe086f0577828243ea6085d0bd387e9c18ce16bb04dd821ec3df608170ffd8245c3d8e1e2936368968415aa1e890f69878942cc9e7a18fb38245c5d024f66c3d0c5e243baa09bd0be9a96841a260b130b8987c4c2d661e370bb782fbc2dbe5b6f3bff828256b4209bb0f5d87fec571a1e29352382b54d7fe1efadad0c27ec3f4e7b2772d0c5d3410b9a5a1df509c32c2f5e0d6f062b831bcc0da1f530504bc684e77e78d2f8d0c77542e6a6c6d0ffd8201c13761dbb0b6385d1cabc5bea18bc4877542fa6f2a1068a82c5416ae089f04778587ce7fe0a09056385b1c2d7609bb0f7d8205c3d761f6715c68ba05d9821588f950c7754137a8a2105c98764db6420837047e857bc19be1f530504a52842e6a6c6d0ffdbee0413761e255d90652862f121dd52ff582cbc3b2aaf210b5d85fec2e0e0ac704d385e9d9e82446f0f148347413f60ad5042e826ec2cca0a8d0bc3858943c720b4518806bc863baa1efb05c3b6d042b121e2506928ae3462021ebb059a826ed764316c70b3276c877a427bff0b77ba3043ea60a0951a085aec12f61efb04f3be3043baa09bd0ef1a13037a430c010bc4877543e7a1d910bc887e442cae16d70fa982825744216bb0f7d82e1c1a4e0a67040b87f75bc4215b50b9a82ad43d6a15d3174097fac3ece179704dd82fe42d8e16250b32778863baa1e890ac4831c4124a0d252ff59e9bc2f2e1ed705fc826d42ba608cd066685ab3744309bd04d385e9c2ece0d1d3bb88217314430c010bc4826f42fa61f3d6fe0876443f2208370ae48595c2dae1f5305049fffc102e0c170b5d826ec134e17a706b385d9ce7d20b270b338347410ba083d064685c34197a1ffd04eb85cf4606a2351059985e5c3dae1fdd0531827d42b59dfc184de85f4c3e7aeec10f918328c16fa08fd0b99857bc19be1f5305049dffd5b821e895860827ec17f616bb04dd821ec134e17a705938599c2c2e0d1d042e87f7413a637510f2682d34155a09ded6e0c30043baa1f712ff582cbc3b2ae9c10b5d82aec134e17a72977833041a3a1761042e7a7063baa1f3d05bd87bec170e0d2705338205cf64e1fdd0f698274c119a0ccd04da82ab48cd5eec18eea9effc2dde1f5360607db062f121dd50be9827742bba17d7057b8213c18be0a3f069f825bc13de08df0fa9828243f3a17a70fd385aec13761efb040b87aec3ece2b8d3b438ba05d98315b52c136b3062b0278c30f6d633062fd617ccfa60c7f2c18561ff30b058316c187615db129c613062b6a8b40fc60c56243d125f4b0f12a0d03d18317890eea85f4c15aa16d521ee6c3063bc61efb04f38205db68260cae060ddffca152cf410b5d8205c3da616b50504b95039e830c010bc487754157617fb056396a7c3c520ad50bf882594be96be40eda0c5e243d121d890bf88cc0457198b41b63693c9c3ff6172304dd87d0ca891a3418bc49ddfc2fa5834184de9cffc2d8e1ec704dd821ec2b4e1f67063382a441a3a1ffd0ac682173ca830c010eea942a4effe15892fa5b05042d7608170f6987cd4136a25a12a5d8345c12ca1dbb05309750b82830c01055d94bbd7c830a61066077906170e17870b5d826ecdc95ce41932e9e32c17a60cbd335587f8c102608f322779f3bb0c830bd30fe593cac1372aa4104799e92b54830bd32f15834cb148308010f5e857a43bd20be90ff48265c166e1f0f054782e3c2f1e0c4f0f2785ae43f96082b061587fcc1816160b06a5830ec3b56179b0aed87f8c17121dd50ff2bfe041592165d0f479effc3c1e08e5065ea81061712322306349482bff030bd30b2e87a3c197a7bff04798783c1a6608e504b896c63af0308010f5ea2e043bd20be92eff85ae3f70317fb040385aec3b761efb0add8ae3413118b81d9c083594f975b381d58085d75470193819aa09266c3ebda381be5d823942ecaed81062fa3a04b33608def6c0c3004137a1de360c0823041832161906478293c1a9e1f7d0b7e8243c161e8e810fa9828243cca0ac70b6385aec137609e7040b8245c2e464f66e0c0e7a05e6020c1f47409666c2c3d9e8184de877f51d02699b0b6f63a062f121dd50be9aca0413ba15dd0beb8213c147e0d3f3e5d85d9413de1f53050487e742f4ee7010fd36ca07c5020a9f0f1f977ebc5030c0104deb8204183216190acb8323c149e7cbb047285d94121e0b0f0fa9828243cca0ac70b6387b1c2d7609bb043d87bec102ee8818ffd8569c122e0c67363693d9c2b12174d24b9782062f121dd50be9a4c041a2a0b1505ab8227cf97617650477a3c063ea60a0939ff82b1c2d8ee7018b5d826ec3df608170f5d87d9c571a2e811f9f8562356031fb7067b995ecf975f301c98087fbc10be5dfac980e640417ae0c3f1aa08766c2f361f9b132e87fcc2c16090b047285d9418b60c2b0ef58776c3cde1eef0ff1af8043ebe164d748082933320391012efd7a40610021ebd19e08590c10c2097d0f8185ae322030b8905e98355c3e3e1e490b19a48037c03e60115c696e5c5d021767047385aec3b761efb04039b1b4b53de6018fdd97eb4b7cdc6018f5e9a4e41ad6176b0fb587fcc2c16090b062d9b02c18561ddb3395825f324031ebd3e5d82394175e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c70b8b82f1c3bf66c6d0b74a66c44b42c4b106a985d4c3b661ffd7630b52c3336316c52d4f830042f121dd50be9896858d62726d0f32941bc126a16d5056a82a2410121db30f14833042ce609a9042882b442da2082f0f0f85e8cb319c6b18bc487754137a17d306a985d4c15a61db30ffeab2c4126a1fa5056a85a243c5216a904b985a8c18c6086304178787c1aa2598cd658c5e243baa1db5063283154b20dd4b18bca82e642e4a1da50eda712c63baa17d328378764c3b6616d50eda8289414c9c8b18409a22c6b75e7248f858db1b53e61b0b18600826f42ff608070b5d876ec110e15bb047397dbc14f19f3184dea2cc4157615bb0fdd85aec3b76087b04438205c1a2e0ce7063c830e43ffa1f5d178866cc63d7a0c5b1dd08988412f98b318faebccc689665a9ed998c26f414f20c7915b682e6418723ca0c198c20043baa17450fa287cbc105e0ab12497829443fa21580da98c2d94c12e0baeca98c77543d7a17450fa287cbc105e17630ad1825f332635dfb06aea4e0352630b396498c2e2417a6d781052ea98c41992081506ab87edc2e1e088f0ff782c7c3e3e0a9f0619858cd8c020d65047282ebcf7fe165d050f698c63baa8a4141188237417ae0cf70fc785c7c10be0c3f0f1f8d5044cba1fe50472879bcf7fe165d0faf608c62f121dd50be9bd5856ba209dd0aee856cc2fae0af704278317c1a7e1e5d0ff282e25b7a2096f0472aaf844cba8be10564a4c442cba08df7fe8827bc12aa91e126b7858f51622782affe8c775414121f530fce85e9c3f4e0c670b5d826ec10f61efb0f5d82d1c3d8e2b8d0b629cffc2e6a1588ede8c2715eba20b890bb28997538228be1056482555262291e1040087af4b00609b90f5c823643eb25bcb05818226559820812fae8c5975ed81b5d1ec08b6c441aca0835047285d958f22468d7828b4744e19615ef05f7876dc2cae0aef3dffb6e43a3a30c010bc4b634412820b410ec882e442f2208370f1b8315c13ae82d10eea828243ea6165d3a7985b5c3d12f6912ff59bdac2f2e1fe30409876542d461da304d18aa143f2e0cd505a29cffc100a1e256f2060b463baa1735055a87ad4bfd66f6b0bcb87f8c102609630b518768c13460805154282e1c3f2e16bb052387e13b1a3835137edb9c4577221dd54ba8856d42e6a6c6d0bfd87fec2d7609bb04f38205c2d8edf5184de8778c14121f5304b29dffc2ba61f4305c985c8b2ea3a7510b2e85b7b4ea30a090fa9aec442cba0cdf3a7987a242b125f4b0bb8bbb0582820b930ec9878942d76e8c104bda0d0306a30c010bc4a15443e820bb10bd887ec410e21ef705fb85e041482fc610f4487bece39644b2c2a8c3004137ad4514128a194414ea1e750b2f8357c2f121dd5050487d4db0a217a70fd38319c2d7609bb043d87bec102e1ffb048b87b1c3d1225a10bb887b4c3c521e25056a9cffb0ca31f534928b864573220d1d04d382e9c2d7617bb0f7d82eec571a2360c928c26f42fa617135cc8820fb04a31dd50ada85cd4d8da17fb0ffd85aec137608170b6387e9d48a1d451843785dbc1adea190d228c3004137a9851053a879d5b0a30a0919686614614121f5339ffbee043c4a1ed2f828c5e243baa17d3068a82c5416ae0877060f8227c3d3e08ef0b2ea3c042c3daf918fa99cffc158e16c70b5d826ec102e1f6717408574b8f235feb4dc861e46e7fe3dff11b06ee462cba0c6eedc8c59742ddd9b9185c4a464415920d4b05a585d2c11961ff306058582c16160a8b0ac587f2c3db6098b0b2d824ec3fc6281b5ac8636463d7a25e305e96d6461002492f05588334414020bc1049882c142d71b991850485c3410ba17a70fd385aec13761efb0f5d8ae34f64d9191ea48aba43c32317df50c8deffc2cde1daf0fa985c3542220a0978d0a04435d23a691040996d343bb5f691856385b1c2d7609bb040bb9e834d2308010f5e82f4c197a1d9b05cd87e6c3fe60c0b048585c6c2d16169b0bed85e2c123a0ab1066885f043b821e9d0bd98240c1325ec918618ab246f69a492ee648c28c4925e158b13908886ba9230b890434924bc10021ebd05e98562c3b160b8b0fc587fcc1816160b058585c6c18b632230ae585a6c16760c2b05ed824743fc608131fbf8be042f66097d0f2185ae4dc861fc10f4e65c462cba161ef388c59742b3da71184de85f4c3e460aa317286ec462cba175eed88c2e244cba78cb45f090d0c15918b118aedb64442c161f19380564c463d7a0bd3268caf444ffe61fd365086f44610024f2b0ff985fcc2fd617cd065e8c88d40821da30b05971ac185609b90f5c82f0419b21580ec88c7af43db615db392587fcc2c160d63045d830ac2de609430f5c684463baa1fe5303660446137a61b3174088cfcd28e1efb0efd82feca8ea16bb0bdd821ec3c2e16270b0b896843d9a15d30f4193dc3b42309d70518924bbd4230c01158085e2394231f550b1e9912c12fa7a4b1ccc8316bc4230c01055d85e9c19820c09042e6f0462b120b713a9e6704617a6f4c1109a826e43fe60b190f6d93cac3fc608131d4082e8cba960cf328056e0463fe65cbaec08c3004137a08c1040c83064143216190acb85cdc191e0a4f06a78d974171283e10487823944cba78cb55f08303d17c20ac94bf085aed76c197e1852387754cd56492f0ff182f44186209630b0782d142f09abe1848cbd30413718be186a58232c3fe60b0b0f6d824ec3fc68641040960f86138a09094ef085974131d9de1d370828243fe20b0f0bb289974f19617890eea85f4d9dc21e290bfd8281c2d76087b0fa382c5d23c24d6f06b9876cc3b2617950b926478617127b2b046c93cac197a1eb90ff9830ac1a96160b502082b239dc31dd505ca85dc4164a0cc70edd87e1db6c1a6e18eeabf3842e6a0ab50f5a9b1b42ff61ffb0b5d826ecbfd60b870b638303ce7fe0bf90587821442eca7acafe70c775559c20b950bb89bcf41649ace1dfb082e242f1217d3042987d4c12a60b0f0bb29e32d76c216bb0bfd8785c3c521db30ad482ecc1592) (ReplayFast.packedGroup 6 0x8a3065182a8c2e66afc8efe4c7b6c2c76095b140d6bf2613be674b0bef63f26100208b1055887a84126197c9f1e482003cf930cc5275c69f270f9293c944e461f27279216bd15bf8766c173608130ff98302c1876169b6ee490decbb9593c9b07785af3c79308b15a78832c3879308010ac087b043b820ab0eee4c200417a616bd15bf8766c1736179b040987f8c3fe60c0b0b0587a8c2f660c5b057585a6c3bd66efb044e87b043de989c985e9a07242d7a2b7f05cd8204c181617b32a9e6072656fe1ebd040985af4173643cb06058340c1206e000fb64e0b242dee15f704bb832dc2cba16e97d6461b26503665aefd64fab243e6e16bd05089266bd5931dd50fa282f95501208e134cd6cb27241216bce964c582c1416ecf0f164ce60ccf5e2d832c7d60b262dd2ecc8fe64c7af484d60bd2ee64c7bed19e2795ef664c7755b19208e154989666c19be16df0f6782f949b521fbb043d8339cad9a4d66ec64fa3257fe21e2ef464c77557fe20cdf0b6fb60243d9ec9310ff2add24a9963ec30bf98282c1a161ff30b0582c2c3db6163b04adbdd270fe20812dba4c2e243baad20905afb41242b6a173504f49b1b43dd217fb0ffd8201c7d860ae10b5d826ec3b7617f304058282c3c160d0b067d87bec1a4e09e705f38205c2c8e16c70fd3856ec3b4e08e70ff98302c2c16090b0585834742b161fcb0f6d8262c2f56163b04d58256c10261fe3140da36442d4609630baf82abd04920989452498aac9956085147f8826341a6208b104e2b7d4410ba0845049887ea4198a16ef0429825643b5215a4c524c3004137a1f210660823c4131a085927b88217304930c0104de85f4c18120a092655ba8442dde1e190fcc8316416420ca10bb282ae43ffa794904ac82d4c2e8608450f6982e7415da16ed0fc9859cc2d59d049860087754137a17d330d9b9225c3121ff10604952cdbb1217fb04038301c140e16bb0edd85eec10f60cfb05c38771c17ce08170add8761c162e8ff10660896843e42fd89042a876cc12a615d30f698320c3f25fd898eeaa26242fa5dd89860085e243baa17d37004878a43f2a09d105b883304157615bb0b5d876ec120e0b870ee38561c1a2ed7f112d0a262617f20a050eda825e42cc65980f0c4c5e243baa15890f7d827ec2bf616bb04dd876ec2ff61e17068385e1c178e25a15a44876d42caabc890f148274416e217710637823947d8617f3050587fcc2c160cdb0f6d9482c10261fa30b518200cd515bc898bc48775416d21ed52fee82abc1766a5f11f616d2262f121dd55b8485f4bc91317890eea85f4c3b121efb04fd857ec2d7609bb0edd82aec2ff60d4704938785c2c0e1787046382c9c2cce17e705e3896854a12175f0fe6befc5a612a7095b84c24d410aa1f953f4b91a8b4e1317890eea876d556121e290f6a82abdd61316312f206ac2613a209a905ee832f4107a5fdce984c30042f121dd504de87fc418120a090f14833043d8a1f9504e8826a4b59676cb05ee87ff43f260b532854694262f121dd50be98fb0c2fe60a0b068587fcc2c160b0b0f6d858ec12b608130ff1a3644155ece090ff8878a43f2a09d104d4876d417ba5980e704c5e243baae6090edaae8243daa2d0ef304c5e243baa09350fca97aac8d45ba098bc4877542fa61db50f6a827543c524a8b05ee876cba413cc091f61648263d7a0bd30ecd87e6c3fe6090b062d830ec3bb60813213587f8b98130bd30bf98282c3fe6160b0ecdb90263db6163b065e8204c3fc61da31341760263baa0be50fa2aa02710124c833636620269906f009a76f9e57c2b121d897004c30042f121ff1060488cfca565bff18b2eb7fc62d7a1d9b24cd87fcc2fe66a9ec7f8c27443da208f0dbf8cadfc99d5d7f18600a2fc41379e7f18b2e8e60d79e1c7f1919f9a51b0fe38d910ff17efc63b361f9b0ff98242c18b60c3b0eed8a06b17e30a830f908596367e309c32f5774fc62d7617bb050ba800347e31e95398370fc63d7a0bd30ecd87e6c3fe6090b062d830ecb9761ddb06998310c11c651af04be797c614ba9930d2f8c2f4c2fe60a0b0ff98582c3db6163b70f87a7c6191e5c6ed4f8c2dac3ed60c0b048582cec3bb63f7f6458787c7ade20d32d0f8db8bc2d7a1d9b0bcd87e6c3fe6160b048585fcc3c96178b16c1bebc36de317550f8275bc62c8a08e30ff179bc610021ebd0bda87ed43f19faf1840082e249c5e492f0558998bc1591caf18bd185f8b15e30b3904a28a8259261d2f184a2a73c325e30b890694834b345e308072ea0876ec11ce27c0de78d3b2db9e31fed4e78c7f0d5261ecf18fe193b2cbe7dccf1b08b9a57b19e316bb0bb395b3369e316c10668753c617120c5b0b2d87fcc2c16158b06b585d2c925e1e350fd482b2351e3163d0564723c62dd2693964989032c1ad5d0f193e08b28484d9e0f1d858bc2c4143e1fed4dd88256410720c3905ec87cbc2c8a9771363685ba51f628770cbb8c3004137a1e17141f8345b0ee31dd504de85f4c4b42ffb168b8a75c414f20887054385aec3b76176705e387ff43b6a16d50bd2876cc2b26506eceb8c7754137a26a162b885e6528e21ffd05d285d9c3b6a16bb0ee3715c618021dd504de83304157616bb04838771c102e1e590eda8260cc975d171860087754126ab671066082aec710216bb13508241c3cb208034d9887fcc3b36bfb0db38c5e243baa09bd4138821942fe21e29062abc9c42f321ffd0bb385aec17ce08171d3f7c9c6137a0a790443b7ec4a0de16bb0f418af7b04e317d34a38829e4110e16bb06a382b1c2d8a166536bd82b4c3ce6b870ca38c3004137a17990f9087ff45c421688dc38c3004137a0a7904438321c2d0e16bb04dd85eec2ece16e70efd87ff43b0608a10b447fec66822f330dfd8c29742d79dfb18bc482194151217f143d894c1b1f6309bd2bb7accc4110e16bb0bb38785df7621ffcc3d8c7aa43c51fbb192d082e4c3ea616d2cdd8c7754137a17d3063c8221c190e0a870b4385aec13761dbb0bdd82aec1a8e0ac70bb38785c2c0e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b7053b823ddc8b2175d7b6479166633a16e90b5e7116616e60a432ea57e1663fe60c1adc2cc2004138216c1057c7a1661ad6176b30cd87dab10b308a7065385aec13761efb0ffd9b1b42b11c059ca7482af300b309bd0f7e82df5c051df998600826f4176a0c75053a859d43cea17fd0fab829dc151e165f06af821043c82177d057e83515d7331dd50ff285d753d321f69363685fec3ff6081d0b5d826ec104e16a70653b2665c3321d9f591491a352412d6e905cfa96642b3ee599859187b334b331de30f9e87634cdd61e1d0ff18258c197a083d0f767266613861ecd0acf92b3cca7a3211354f786678332bff10acf706663d9a0b233795b5ba52c520b9ecf4cc20743d7aa11904e19e34c15de16e96c4c82e7d6532082d319e9346418060be30ecd8977c3fe60c3d06aa8316c11766086d94cc767d7e3217890be987b34104e0c270b13be4a42d7609bb0bdd8785c816e0b270bf3877ec142e25a10ec48f7ac3ba616a90fc9829cc2b59d8998bc4bfc643b3e98a90acf87b34183a0c277c948ff4c13760ca90b5482c9c2d59ff19ef8cafc673152159eef8cc2e242f1217d30f668209c184e0a270b138789df25216bb04dd876ec2f76087b049485c1c130e17a70f0b902dc1a0e178705e3877ec142e1e8741748968410de1d891ef5876cc3ba60b65055482ecc14e6b9190b1787965a95208951ff882b242d9e5ce13a116e4663baa89190b2c82814771a0b4504bc624663baa1f45063c820143b6a1e85069c684677bd21d9f0b7485e2594321d9b0fcd8c675f7e21ff30485bc0a4173e17f30eed859741026159f0b518307517d2d6e95d9485aa416463fd2e50cc5f4d20320bb30b5e832f42cba083d0acfa3064173e0c1d0b668209c2d7617a70f0b9212417398c19cb14828f50832438d0494be4a43d9a0b236b74610663fc6d7294e74b33a43cda1ff36b7482a2c164697c90f66824a5f251901985e9a6fa41a660c3b0b1d87fcc2c16158b0f6d8596c3fc609630b5e832f42cba083d0acfbefa4173ed7290f369e403f7d30c1d0f768a6742d999be985e9acfa43fe61edb388562fa62d9a214305566cfa640d2159f51f48ef5c173da3e9860eaeca412523223065e6f7a62f121dd54904a1da56452468d05cfb02a5c1520cbd0b178567c107a8b296b7487d1416461ecd04138289c3c4ef9290b5d876ec10f616c90fca8571c114e17a70f0b82f1c3d0e0b9d12d0876d418f209530aea85614130a1deceb74c5b3d2dd33ec3649879ba63d7a0bd30699937cc18760a3b0ff98302c3db617ab0acd8204c3fc609a304be8790c148609a528e5832f305d3093d04a982e7379d343db0558773a62cbab2c8ce74c266c18b60c3b4364733a62b161ff304cd8316c443665aeca74c2e242c92d0e90ac587e2c3fe60b0b04cd8316c17b6221b3577723a61712f42905647c3a6102695310ff1743a610020b890f48826441161c0e985c482f4c3c2aa768dfb4c30043b123fd30f7d877ec2bea16bb0bddadda6157616270660822341399a769f0788233b8ed30bad255661da65af20d4b0ba58232c3fe6160b058587b6c2cb6093b74b46cda67d86a930e9b4c2e243c6a0c95054a82b2464460a68feb4c3004137a0819060c828642c320d37044785a3c3f1e094f64b4829743eba098f0ff6afea4146a2d79696485d2bd2d317ed49d48c5fb92d31dd50ff2877552cd21f69055a87ad4103aa9311f619b1b42fe62a8b0bfd87fcc181e16bb0f6d82e1c102616a30bfc659a7bf52b8696234877542dd2081d54988fb0c2fe60a0b06858aa2c3fe6160b05858303c3db6163b04ad87f8c102609630b51a3645f992160f0ac782d14170a0a470b5d833ec3df60b8758148762388d308e10b74820759261b8698b2a82f4c2dd2081d2665b24c47d8617f3050587fcc2c161edb0b1d9482c3fc6510b06996fea63fdae7f0efd4c28d42eca0b0f0eea82075926208e105088fb0c131e17f305058342c3fe6160b058587b6c2c76095b0ff18204d1b228791066a8583ba75308e130a764ea7f9920812f1d4c7fb42c22d2f0e1d4c26f42fa6c7f1408887bec17f65475064685aec10f61ffd0f0b8585c2b265f40f2d4ea6a42b6a6c6d0bfd8281c2d76087b040b82c5d1251a9a984de9cd1c2fa589a98eea876343f860acf0bf285ba53d520d457754828bc3e8a5d416a1467aa61a8a8aa8f754e2aa42eba233f0eea85974b72e61170fd7986ccf1a60cef595485d14195edaa98f2a9d6b411d60b0b042d85af3155308e10baeacfc365530c0104de9457de0121d890ac485fec3ff67949060485aec13760d7d06608221c3e0eb4a98f908ffc3a9530bd306a58232c3fe60b0b06b5824eceb5a0d550699662a62cba6a2ef454c7954eb59a8a98fa9828242b121f9d267887beba1530b890634832f3c153165d5bf8682a62d2a1f28e054c2e253e521f897f146fca6871ad728ef94ef0443b119f29a34685e8c7502b2c90f6d8276dea520cbceb94c204c2b4608130ff182e8c3ec60b632ea56eca62e1af9290b6666ca618020abb0bd38c1f419818b2991b0828243df64cf10bce64ca615961f28f194c33ec3df608f10ec460ca6123e468d068f6f4a63e160c8b0ff98582c18b60c3b0aed8a06bea531ff306058c88c2fd60a1b059d87a542f9a6a68fc94c5e24104e16270b5d85eec2ff61dfb19a5624a697be17d2f894c7af417a6097d2ea5967fc18b5a12984099b1ac6d7e1edaff14c2e245cf23a810bd182b243db608d10ff9a3304b8d5b629dc0887b6bac531e5d6614658a62fe60a0b068587fcc2c160b0b6fe46e8a62ece1e870600826f418f262ef053c628a61516158b4be46c8a62fe60a0b068587fcc2c160b0b0f6d858ec12b6dc298409bf3243fc5ec2986b58fa743ed5cc29d964b8b23185372ef0b6b7d0a610d297c8da14d320d2851d429b636a50a62ebaf008f214c2e2415920c314be4610a63ebabe00fc14c2e1c2f0e16bb04dd85d9c190e56cd053c620a616ca09eef814effc54f91b0298bfc8ee343b2a8ff0f014c26f42fa6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff30605835ac2b361e3506aa9472b280b0bd34402ba0143c6a0d550699b74e43b461693493c7a01617120d6b1a6882dab100b0bd304aa858f43c6a0d330ed1aa7c3400b085b116882c2c87d9fff985c482f4c2d7a2b7f59648766c17361f9b63dc87fcc1816090b0f4585fac18760a1b0bc5834cdc772d6790be6b9ee4e492bcf979fcc7e2567f3095147e474fe62d061e62c9fcc30043ece0ce704dd821ec3f4e1fbb3a9e85e733bf316e9040e9332c1979cdf984d383475c421f5f98f3882d454151d5f9862d8596c12b61ff30b0582c2c2b16174b06859c1ab33f3b2294b747a7e792623ec30bf98aa2c3fe68a28d8fcc7fec1376167ac8fcc562c3f161ff305858316c18760bdb6e1477be63baa15e535237bbe617a60cbd32d7823cc97e2159adb7cc26f42fa61f23402c79be666f6268712d371be610020b8905e9834cdcdd20c3b051d826843fe60c0b0ac08562c149616c10af8876a41161c2f98bb182b656c521fe2de7cc2e2417a60d4b061d822ec64460ac9459c834cb69f31fef63ec753e6abbe16e9040eab5e412ee877904e192e7c3baa175d7f5c88cfcf1a661b3595485bbc2e8a1f450557878bd81f31e553ad6835ac16d61f6b4fbcc7fcc1816090b062d830ec11760acb059d8776d5c728e3919119481b0ef31dd50baebdb25d852c37930d995b34467e78d37f5cacaa42dde75ad0ba287954155dc379b6369fb7cc22dfd79b0d995b34467eb2a8cebcc25759af1ed798ff6ab5e62cbacd79c56cb2b64ca79f579da54833036af309bd0f86822343ffa8579142885d9b0af30c0104de857d413ea22a0ccbcc2c8def71e979865e87e6cd3c622d0c4bcc2ac42b161d8b0ff98302d94f1e17984de8221c2d0e7b490f41b4fc37cf31edb04ed87fcc181632230565adee31cf38fc9045887f4478ddd679be8490a232cf31fd30b49bc9e49b8a88b0c33cc2f4c1aa22bd1065eba1e41a66fc79503c729e62fd60a1b13d07c9e784f21ebcd93cc5fac1436c478c93cc2654769e5fc8d13cfc0e4bfd5c2798f018280d08f1fc7985e987f4c11c617e30f6d8276c3fe60c0b0bf58c88c15960a1b0be6a4bc54151c4798be6b9ee308f30d510f4a857e547e2334f0f957a1e618760a3b0ff98302c2b161edb0acd822c4a9f617e2d03cc2f4c11e6163d0bf187b6c17b61ff3058587a2c3f168fc8c7dcc5aec78f9f7b98baeb46e36f730c9504a8825c43e51e7b98f5e8300c51adc7b98f5e8768c56fe16bd2dd7b1da43b360b9b0ff98302c2fd60c5b050d85f3471ade3b9e1f88238d95e1c3b9f5848f77b0773080105c48b9e5ae525feb0f6d8276c17b61ff3060582c2c3c560c5b0b9587e2d93720a5104e0822c42c620a310f3c9141c1591c9b9968588fecd801f1b9f8148adfdae51d1b9864887754c22eccf130d9826d58751feb9b08b99d1b7d7308270f1385aec10f60abb0bb387a1ca6d9f6b98bad87b6c1a7696b98bf196ebc4ff5a6b985c48766c3f36085b0ff98242c16161e8b06a585e2c11d675ad04aa8795415921e5147e468ae617a61e3d32d79553bf9730b890f5e85fcc1a96171b0564825c5f1724ae105f185e0c18e672490b9da68e42c161e9afc5cc2004106223fb0ac087ca4159616cb06058582c3b161e9b7f1c97003c173b639044a832f417120a3d061eaece42d268e3905d1834ec2e764dc50ff98582cb75e0d4b0b8d87a6ce4929a3905646ece617a69c390699ab8e418761ff3066562ce63eaa4706f99cc325412e29a39619c87ca42d26ed38e19cc226c2cb69a392d036f4e616ca09a4ee9cc2e24bd860ac8f69cd700418a21ef4e69cc2004171216bd0ecd82e6c3f361ff306058242c2fe60d4b0b8d85a2c15960aeb0b4d82b6c1676178b4f1c82b252f9217d10ac0b0f245ac2fe398400857042f820ab0cf1ce68e4800e5a06d71cc25c43ca2a0a8c71cc5a4d47e1f6398b5ead8e63b360b9b0fcd87fcc1816090b0bf98352c1596178b751c668e612e2f238f51ceb0e4886223fb205a628e63cbaa1f0f91cc7af42c060a032e00648e6104e1e270b5d821ec1576ba28fe1cc7a54132ac8e9065e670e617123ad305e96b0e617121d9b0fcd87fcc12160d4b0bc582b2414624430e21cc352c2e9608cb0ff98582c16161edb0b2d824edb85188398b5089a83e073080123468ea042f460d51509487b6c2b821ff3062d8b42bbfb308015bec87fcc2b160b2b0458ae16463a1b7d9862d830ec5a1625391e90ae1638fb30b8905e982054182a0a150f0a8355c176e170f044785fbc3e3e0c9f054f820757db29dd904e182c8c143e165d456c677678bb20a1f0b2ea2b64ca7a0c5b04ad87fcc1616158b0685a9b638bb31dd560ec87ad42e8a1f450f97820bc2dd2ded90f1aad4c43ede0d5d119f912cc84dac7f0e0ecc3574467e426d66786fb662fca1dd4ef6cc35ac16d61f6b0ff98302c12160c5b0b958776de1d25b071dd069b662dd26a9f419885d74ef9e233f60749845cc366b2a8e56cc5ba47c7d8ad985c4b4364186a0a356e6c87d241192c0590fcd8242c2f16d0e8ee6cc2e25bfe216b105a485d24152e0d370bdb829dc11eea4d8f26cfe0a41409a4d98baebdb2509b3319d0b5e7e366180209bd063a85ff43cee1fef0f2082bf50cb1f0d986ab82f5de051d0d985c482f4d76b20cdd0aeb87ddc117a1d9b0bcd87e6c3fe6160b048585fcc18b61deb0eed835143d7a1fe3354f82934dbfe2f40ddacc2e243d7a0bd3772c82054182a0a150f2b8355c176e1fb7044787fbc163e1f1f054f879242c66c9590f2285ba43c6a0d6b0fb5823ac3fe6090b05858316c3bb6085b040987f8c157a15a304be82d8ccc85c9598eea820bc1a8a1fe570acb23c4119de1598eea87d1499066c6d5a1485ba411c2e8590f1a7b9661a8ae658d72cc7fcc181617eb050d85f342c59d6598f5eb116417a5e659ee2cb49634cb3fbf13994895fb0cb30c0104de829d42cea1e75066b8317c2cbe0d5f042085df5d731d2598b7485af5b9d21f9b18ce8242c2f16d0e9781477166171216b106a482a5c1a6e) (ReplayFast.packedGroup 6 0x17d30b1482d5c10ee0c1f044f87a7c13921f3360b2b4c94199dc1658eea82ce42fcae5250b0f82c8c1922b9c50faeae99456feb2c9048fbc0a5e3723d656332c347c906ebeb904576e9963baa09bd0f9ea9b14123e7c9704e2bd8e41a3e0c1d6032b8996184e16270f13826ec2f76087b057d82c9c2cce15e70bf38285c3d0e1fdd7c32856d43d6a1dd3053c8260c3f25f865860087754137a1de35fb4823c42bea28330f90876b414f209b50fa2b4fe43ba5c065860ea2f1300cbd9c5068f7fe9618021dd504de8230410320c19050c8565c2e6e0c8f04278293c1a9e1f810fbeb9a952d4a0b3972928263d738a0be5059187d7410f2638904438321c2d0e1e870b5d826ec2f76087b0bfd8785c15f617870fe385f9c3bf60a170f139b1b44b4215890ec48774da34a4f670ece87e4c139ae59905d9a99643fea0c1d0ec7746962f1217d327b387674121e1f93047882735cb320a730654a9b143fea3b8d060e8303dad4be0b90ec765a97a64a1ff6f352c23850d4ad5250ffb61a97ca4a0c9104c76ea961aee0cdf0b6faaa93d54b1d8d456c6aa9611bea724e552c28fc82deddc50ae76ca963baa1fe57792afc942f9ee5250b6f87d74164609d33bff8205c2c2e16bb043d82aec2ff60bfb6f7c96a7c2ede0bef7f928adfc2d7a1d9b05cd87e6c3fe60c0b048585fcc1a960c5b056585e2d4d8aea39535cb34e3fe4be3250b5e6fc961672d324ef92c76343f868ad8f792c2385ce4a0b396978b24c42dbe09c30fae9a93bce4be52532b369c972a4aab2564928267dfa4a1dd50ff287d74c0d9ab25f29283515164bbd257e9287b3da64bcfc56192b5e03c64b319d4904bc0a3864bf7c51d45bc0a3fa4b365d53e26f49611c2d5250f67b3495cbe2a110e692c270c3baa1f5d0ff2931d3aa4bcfc56498654961a8aa524f292c76359af1a5258eea85f95d24a0b235892909b41aba233ef492f53e4133ec925f8929232dcde1f12584e1a26a3624b1d8d69e27449610021ebd04c0857a43bd20be904cb824dc166e1f0f054785e3c189e1e4f06a2ad897144a0a5d551285fdd744a08e16498a844567e1ba258eea87f942cbaa7c50f476a897a44a165d741262897504a17f77112b48963baa17e52aef788963baa17e506a2a90943d6a09b50fa285d14101e0a0f0bae986ccad9a76473c698783db5520d0ed212c5d7586f294290bae986cdfaf256cd58587a097a78a1e8ed412c2514103affc506b285d9411ca0d0f0f07a10a43d1e80258508b73c3ff8be7c51b2e87f0c3d1eefc58faeabf174222a7c4e7e2cf8fc54118fc5fee282003ef8b99f96afc8a823af8b47314b14acda3cf8b5dff055c69f163eba45cb72d487753f78b2a8b1f61a7043b78b1f6f421482ebbd78b1f5d052baf80410ad8bc58ae68273413eab578e9e2c7754167217e50591b771532f183c58bd1968bbfb8b16c1057a878b3bb8b17890be9823743dba09dd0aee877743bae08f70bc782c7c3f3e093f05e4835756389b9c586a2a28e3b38b0d4570e26671617120d4b0bf58346c15920bcd20d56c716121216e906a2a8713c38bd6792164687163baa081d636287ad43e8a1745069785abdad8aec2933a3aa2a5d15209eeeb62d9d1d5152c0f904f769b16105afff8e362fbd143dbe9cc505ef83074180248370b868209c3c4e16bb043d82aec3ef608a70bb3a6ca43d0e09ed0ec094db416619cc585d6b4315e37296295e94a23143db609db05ed87fcc18160b0b06a58316c15961f8b21c6b8214aa2235233c80623163fc6d72906719d6bba18b6c97705c834bd45e273f138f882f442d5e53c1067190f83de8b082d7ffcadd151e8b4d196b3c91a336e8b0bdf0b86b491523f2a279621cac8a52412bce90697832f524721ecd04baa34152a8a1da361a2b82155a0a17d562a270d1617120ac91911831a42c7a1ff362a2831ad5a0ac6f90aca827bc138affd0caa2c204c3db6ae5904ed71516100209bd40a2825441162a1290f508268c2b02f129056082e0d27f29b290ffe85aec3d0641ccc0a2c200417120bd3191182b243fe6163d0bd4821a43f561edb0699822c43fc60813051d858ec2ca209a306058582c2b02d659154285eac3d5615a158c2749163baafa054682aba155a0a17d54fc2ae1143fe61f0b0ac58332dc88afb85444282ad4ce8ea8a9441479116100209512ee1a111611621ea11e376e11617121e8b06a585fac2f9abf850fc4825445ea20a1b0f0d8302c1216088b0ec587b2d1cf1bf8585c4bee1415919f858ed1bdae43fe617eb0be6858b414361e1b06058242c3eb609db0f9da5ae3f70b080105c487af417a6e185065e858f4644617a90434834cc3fe60a3b0b1d878ec2b161fab060d8302c2c16090b045890b0c155617ab050587aac1a56081b06a8859442f9a16790ac0b9ee42c5a15a1392482f8c2d0a1f8358c2c5abdcf9265ad4414786163b360b9b0ff98302c2fd6bcf9050d85f35dd0be7b939246ba163e2a0bd56982b8215110a9a85065eba5e43b361ff30bf9af3e4a1061f3110df66a1610020b890f5e82f4c2c7a32230bd4821a41a661ff3051d858ec3c76158b06358306c1816160b0485822c4858617ab05058206c1aa216510be6856542b02e7b904e285684e492ffd10fc18fe7c13dd888585e988b45ba720cbd0479a0213c10b1dd5064a85a5546098085840082e2464460ac90ff985d2c3e960c1b0f6d8582c121617e305058206c2d4617a304d185f341a5e72490f1682e0c10a216510ac085a844d42e4d8e982c77543d2a0a955182c34bc12de4f870f4c856d414f208872bcb85a1b5a0b8e054482878d31a0b0b8906b582dac11d6e8050ff98302c16161f890bf58286c10b617cd065e858b43b463222c482e841445a2a00505aa827bccb5a16aed082c2f4c197ad0a90579834cdba721e3d0ed18266df0b25fc8c702c2f4c18760a3b0ff98302c1ad61d9b0acd9f8bc3c69fa058f5e826f412ea16030f669c924104e1e2705c185aec10f617674d9487a1c3ffa1799053c7f017400a0cbd4a02830ec1476))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd504e282d942cae78d30fa99d5e42b6a08f10ae988f7c15f5dab5c578aa4c43b86d915062d8296c2cb61e5b58ea8256b256b09bd0be9aacd43bfa0bfd068982c4c156616b305fba32d46cbad4b4c65ac2975ca4a1f5d0b6f752d61802af350be7b5f15b9e28af15af2aa4c4107e16df062d8fcd43bbe09c33527830743fe60a8b0ac5963bc15620817050b833442d7617bb0560adda35e6b0c010bc4a67942dbe0b232c77b4ea4102e16170b5d821ec157617fb05fd878a4effedf28d59ac5e242fa6a3d574f2a18d42c520d15058a821dc113e1dd56cb2829743fcabe350667b73c515e2b5e554988770c18b60a5b0b2d8796c12b609c30ff98302c2c16090b05858562c15361d9b0f6d87bac2e96092b0ff5826ac19360d0b441abad537c6b0b390b2e877542c3e0b23510ab9d541922e635047782d95d4a9e6358eeaabe442b6a8790c31ae68d414baba35f2928357575499a35c51a8359533caa21573aa628d733caa21573eabc0d4147e15cf4578aa4c43b860c5b052d8596c3cb6095b04e187fcc1816160b048582c2c2b160a9b0ecd87b6c3dd6174b049587fac13560c9b0685ad155106b08e522277c0d61802178943eaa3f54176217b10fd8822dc1aee8af154988fcd413860ab727edad1531fabea157bf2a2bc552621dc34cea79f561672e3d57deaa1f563deeb214fdeac30042f1293d505d885ec43f6208710bc0829041aeecc9505bb64f5732f2f3e4f1eac2bdd4fc9a3d58600826f410320c19050c85cdc191e084f0527bfe9414ba1dd50b2ea8854131e1fe50ac7b5b5515e2a9310ee1a935533ab0c5b052d8596c3cb6095b04e1ac75611ca1ff306058582c12160b0b0ac582a6c3b361edb0f7585d2c12561feb04d58326c1a16444eeb6ac5e242fa61ff705918324410f20887064385a1c3d0e63890b5d826ec2f76087b04a985fec3c2e40b70bc3877ec142e1e270f14876cc4b42090f0ee9920dc7bd60a730ec78ee359922e0b90607693563baa8af1132eaa4c42f860c5b0b2db53c47e6a1ff30b0587c54181e0a8b0ac58336c3db68a290ba582ac5f8721fa305e8830c410a217e30b078258c168a178539fd82fe3ceab09bd0be9ba795d6aa1f230f59826cc3deee214f5aac5e243baa17d35a2a858a41a2a1715043b8587c123ed965052e87f959caad7c5457889975526217c3068f8316c2cb6d4f11f9a8270c3fe6160b061782a2c2b160cdb0f6da28a42e96fc390fd182f44186217e304578258c168a1f8505238591c2d7609bb041387aec571ac064e72ac7754199e0b230648a3154925e158b0bc587fcc12160d4b04e587dade4aaea558bd799d1c2b6a1eb535537c95738aa08af32d6afae411dec06504aa8347c3c6a0a3d054a8d7fb38ab0b8905aab4da42f52ec90c62ac28c41862c664da2ac5d742f121dd50be9bee543bba0af7046f87b7c3fcaa7e56be2a2bc44cbaa9310be182f7c18b6165b04adb53c47e6a09c3060e87fcc2c160b0b05458562c19b61edb451485d2c1a16170d7e1c91e3c3f460bd17c8a7ee5610020c0105c485e243baaea1505d885ec43f6208710bc0829041aee0b770ff2b3255af8a8af1132eaa4c43b8617c30bbb8316c14b6165b0f2d8256da9e23f35060e87fcc1816160b048582c2c137e0a8b0ac58336d14521eeb0ba587fac19360d0b0b86bf0e43f461da90be8b0f241a1a0bcd048e856043e7e173f0b5f856fdfc720bbf04ff85efc2dfe1fbf067f821fc2efe0a7f0f3f825fc1afe0b7f055f87dfc11fe0aff0f5f87bfc3e5a15ff0edf877fc3ffe17ff05ff732563baa08b7257794d9cb98e74c90efd9e57c2f760cb50fa28589c89760ab7705c920dc2eedc895860085e243baa0d4105a087644172217910fc8830a4145208370f1b85b5c3daed9150ff287d7518520b970eea826f496ce7b4355f2878d43e2aed1521cb82a54112afbe50bcb832c5b4221f453078830c42e1a0c1d16ee920dc3f2e08270f7185aec57bded158eeab3244bfd609d70bcb920dc3e8a60f1061396f441376166331ff7e4565bba09630bf1764563baa0bd30be9b5f1515e2265d04eb8316c2cb6d4f11f9a85c34183a1ff30b0587c542f2e508f05458562c2e96163b04538329df872e429069985aec13761f9706b982e1c122e0b4528d57a8563baab2155392829743fcaf414d90ac26f42fa61f23710ac2df53829a215daf29bdac8586fbe548fcba39527c99c15866fb80a59922d7c504e19445be82b08010600bdf95af8a8af154988316c7e6a09c30ff982a2c2b161fcb451482ac417a20cd1056082f041972095947f2acfc42ebe233f066082634181228910fb0ac7e4d8d98fe5a63aa9f13efcbafc579f26df962fcad7e5ccbcb53e32fcb0c5f04afbfb934fcb08df2db3b2a930fcb4b67368b7ef962b16178b0ff98242c644662c2d5f2c2e243f520c6956487cf963baa1ecf0bf2ae79327cb1da32dd790b0ce492158b0ec587fcc1816b278cef2c7af47e6a17a306a896ebcdd028978daf2c2ce5ef89d5e5d2f2820742dd2a724d2f2c5974133e0c9158927e7962cbadf24dcf2c337da9f21ececcf2c5975ca49e9e58600826f4176a0c75053a859d419ae0a770f3b8307c18be16e97f72ea39414bae2e5059cb4b942b3ef7c50ecfb5f14173e0c1d59728270c54125ce105668316c104e1ff30b5d8562c3b3608a7065882f44a11db2e5c972aa4c3a5cbd2f14972c2385bf31e2e58b67859742b3e0c916fcc7f39610020bd30558832c488da42c321ed82d2c2e960c0b0b0585eac2b360a0b0f1e856041aaa177305d085e841349e8e5eb3c9346351cbf8d95f92b94952aca0c910acf74396137a17d3068982c4d6549c0e5860085e2416821d9105c887e44145208370f1b87b242dae8c295ce287d750ecab2c9426cbc3630ecba6c54db287b5b76cb1dd50fa28b7fb36cb17d30f9e9dd9c56fef63904eb83074906e170d16ee8209c184e162704b185aec137617bb0bf182c9c2cce0a170b51a8004bc3609accab2f9494172e17cf0b678773c116e15cf4592765962f12) (ReplayFast.packedGroup 6 0x8f36b2c8790c2f520c69563ab1be3985b0b8905e9b70a41a661edb0b1e87fcc15921e8b59fc610b617a60c5b0b2d87fcc2c16e408f416f80a5a05a83b961dc89a1be05b92097df8b80a3a05be02904efa0ee449d6c3b919bd8969bff9b96295914adbe3bf9ba6cd4be685ac411eef7cd5566a7333ef9b1dd50508a4d3412ed97cd8eeab9b3414223ec30bf98282c1a161ff30b0582c2c1ad61edb0b1d8256ddb9a1fb70efb835dc2ebab5e56be287f94a03674c93cad82ddbdb9b8dcd049fbf49415bd8dcd8bc485f4c54121fe304098258c2d46eecd0f6e827742bba1ddd058f8237c2ebab5e56be287b7c17be0c1d0b8687bb517d208a70afa85aed27f208271740b0193dd9bf6cd050f9a4e41acaa7c4fb66c77542eba253949a6a0b23cd9b92cd4e6669b36180209bd063a829d42cea0a770f3b87fbd2fc9aacd85c4a4b342d620b49047b827dd051992cdb54f8342c1616095b7e6660b37b99274c8fe66f393493fe178d1cc167337699aa4cd0efb8257c15beb12505e76d3362d620a7704bbac4943e6da4cd8600826f5919a0c75053a859d43cee1fef062fbfb93919b17890eeaaed3410521fb706bb822dc95de17e50fae9d324810e44b36e649c9ec3b6e1f450ba282adc2d6e08950f2a878d41ad60b6b0fb5a7de5d851bb4dcda682c7d03199b4d8eeabcd342fcad3c5046fb5f93e69b1dd50ae787b3d269b1fe553e278d3617121f77067b8217c187e1e3f0524825246a821d9b0ff985fcc1a966a9f1f618c605a78a09ced2a6c2e25ec9a15d705eb87ddc19ee0b8f0fc785c7c2f3e085f061f858fc3c7e0a4904a48d5043b361ff306a58316d15e209cf6726a76346301ce4db29e85975d549f64d840082e25209a0c81054085a443e920c970f4b8255c3eae1dd70feb830dc146e16010580b43a42b161d8b05c587e2c3fe60c0b0b0582c2c179616eb062d8572c18561deb05edb613415ae1dd54c26835743b2e17e569e2b43c4f35dd84db29e8a503309b391d150489904f1960ad706b2823942ecaebc4c826c77543d7a0bd376c6829f42cfa0c1305098584c3c2609130499858dc13ee1df704a785a7c12be093f059f876f43f7a08330519927fc1386b38d0fe182b7c3fcaefc4d9c6c2f3c3baa17e50484b76343b1a175d59f89845cc4bddd8d856fa76361922d3c4f6c6c20043d7a998d04c0857a43bd20be904cb824dc166e1f0f054785e3c189e1e4f5b1266637ad1a081506ab82edc3f6e088f0bf787fbc163e1f1f054fbfa35031bb4f904677fa37b9e28af1050f8316c3fe60d6b349c835942eca08e56de275a361002bc8d0f4085ac4152e0d370bdb829dc11ee16f70afba0a343baa1fe57146829743ebadf2504bb78a37f3ca09772436a9f13051b1dd55bf287cdb791bdbb565da8d974180217896e06825041a820b410ec885e443f220c290514820dc3c6e0b810f64857253f6a0b9744da82f4d33ca16d7461492d9d81caa70d37b5afed5d1ca9de543f2a3ad590eadd390fe9b8615f7ca0cbd7e72820f4ec4a1656d386c77543daea60d04ebb2c343e8a17972ff5b82e497cdcb0d84debb434bfd6eb0943f285e5c3f2e09c55f06ae434f692bd0d8b5d831e42ece3820f686d2f9dc17209c50bcbaf834f6920c795c8685aec2ece1e17488689685dc19b90d8eea82e1c17ce08177194856d4156a1dd304028598c3f25910d84de8269c2f4e0d670bb383474b74dbe0d8acc8298df0523b8cf706c26f42c4e1e270bdd821ec142e1e870ae9aed949ee1a60d8be985c34906e0c1d04138309c2c4e16bb04dd85eec134e17a70f0b82c9c142e0d1d4174876cd40020a730b39826b3b81b8c0d052ebfe95d3cad9655d1a630361802178904de85f4ddfea1dfd05fe8344c16260ab30b5982fdd3f6a17cf0484b4394effe165d0b6f9959c164609d3040b8585c2d76087b055d85fec17f65ab2f7fac5e242fa6b4f50b14824541a2a0b150b8a821dc191e0c1f044f827243e669fb506678775533cad9650b0f82c8cfacee6350477a67d4ded6bfb54032ba3942e1a9de5061787d152472e59904baba5e50bea0b65643abf395f80a0a957df2617d63baa17af33a3856d4d54d99f58eea8247d1dea5feb061787d14c1e2923960328347dd612c1f5845798434c0220887064682d4c2d76e5990afab37e31deb0b890eea9579c138aecf5068fb82e4185e1f4526419cfc417a2492f0ac58762c17161f8b0ff98302c2c160b0b06a585c6c15960aeb0b4d82b6c17b6f33905647b3d63baa09bd0f9e920dc183ae264da7ac30041712178904de85f4dc6ea0819060c828642e6e084f052787e05ff4a9fb50b2e87fdc131e0b230648ba7c410f20887064385a1cc71216bb04dd85eec12a617fb0f0b902dc15f617870efd8285cd8da1db312d08243c3b120bb30ee9823c414e6092906548ee341592d4a9060778dd7d3cae8754fda877558aea1ef7045ba67941aeefbd506489bdad7f6a74c97472b73253bca1f45055b715d63baa09bd0be9a61d43e4608a3065182a8c16fa17330ee7a679573ca0b234a3a9bdad7f6ae8e54ef282cbc3e8a080105c482f4c12120c915362b31d41592dd3906a582d2c2e961fd30ff98302c2c16fbe570c287eac2f560a0b0f55832c488da0cbd0ac0820f415e617730bd082e84ec4a15ef04d2ab1d77a72e7c8e63ad770d90ea1f1506b787a64fee19475a9378277dc0525feb1275befc587720c91737c661d733caf7e4f43ae7ed533cae3d4e43ac2544192a0ab10ac58762c3fe60c0b0bf582b2c143617cd102f6fed723f2c4395e7467ed715e2b5e55498b5f1418b60a5b1f9a85f0c3fe60c0b0ecd8336c3db6159b515c832f3b76b0b890ad487e25db6acbb585da8235c2cee168f040f87e7c14be1e5f5392829743baa165d04cf87f955f89edb5860085e243baa92b504a08350416821d9105c885e443f220c290514820dc3c6e0b810f64a26d43fcad1b4c4dac2975ca4a1f5d0b6b746d733caa2150b6b87b5d912adeb504e1aa4c51851deb5ed5a92d9d1d6a77672ff59b45b1d6b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17fb0f0b82bec3bf60a17059189684d8da1d893763823c415523deb2c246a3763baa081d52a6bfe9411c20a5d5aae87ad4136a17450b07a85b41646087931c48221c190e16870f4385aec137617bb043d87dec114e1de70f0b87f1c3bf60a170f13856243bc6a16d74f89bb1c12a6159d0ece87fc43caa090f0af182735cb320b313ad687fd42e5a1ded7614820b5ad49b55dd0b682ee4110e0c870b4387a1c2d7609bb0bdd821ec2ff61e17057d87f1c3bf60a170f1382c8c4b424f893636876242b126ec70ece8243c11e209cd72cc824a43fea082d060e8763dc172bf28f32ec263c3fda99e4e32ee85b54f89865dd12eaa975daf216d70b6f8237d73c9aa5d8b0fa71743fda9d78f92ec251524bab45d056b6497704bab45d04bb689762b3e1fed74f260977b8bae3a90b0fab173b8bbac5d4e2ec587c3fdab59cd62ec2075004a16d70b6fb517368bb1fed7cf27517742da885cca2ec5e2542da0b397bce87f24192e0b370b3b833dc103aad9d0522a2177bf9a998cf82ec26f542da08270b138789c2d7617bb043d85d9c3c2e0a170f438968418f2bb6532a48574bef3bab9d040a8255c2f6e1f0f040f85c7d3739879d8400858c5937216c1045866e76103a09095ace6ae7742dab12550b683514103aa54d6eceba5b5badafd9d59b6b7f33fb3b0ad70b2ead5b3bb3b15d705c785e7dc699ad9d8bc4a85b4105282cd045b6d6762f121dd50be9858a4122a0d15058a85c5416ae0877060f87a7c13921f330ff2af5b414baec9d04e183515393a0ccf6498859743baaa16d0b0f8ba047d8617670fb385fcc14160d0b154585aec13761ff30b0582c2c185e0b870b238562c3db6163b04ad8204c3fc6f7490b518258c115e0b45040287e1410a20bd104586727616469710f64ec2e243baaa16d4b0e820b41a8ad9650b2e8587d41dabe1d0617ad794199e1f45491ca66351e3a83295914a48258872468d700eb98d42e1a08ef0f6682d9412eafc05065e82a54192aa8f1637c63c77d1ca80650f5ea85b5c03ae6350b86823bc3d9a0b6504babf014152a0c9570c2bef94197a083d1911af9e43fe61f0b060dbd4741806f91d3924822bc1706610d30088221c3bea8fb8fa8ec2f4c2c5a17e30be6823cc10360d330485878ebf23b0b890f5e8300ce4920b83488e828b42f9a08b1040d830c46051911dd0b6878b51f8a08510f08a20e4b091be1dc1e285e8d5c3ab5e506676b8761672a27905e9b80750cf208954b3c65876123efa1d0b0f835142cbad964fd0ee85b43b1acaed0667832441a8a998d6cb2b0075703a821d700e82715c172ecf5068f6087610021dd50f5ea85b4185e1f45491c9320d80ca0d1f39f882f4514521ff30b75a671410861da106866e07742dae01d04e2bb3d41a3ebf290617bac25877292393078b07d3c03b1dd550b6ba953803b0b890fc4b57b43fe617f306a58316c1876a3ed53f6879444a722d0b04ed9c9bdebf1a7ed8eeaa85b4185e1f45491ca17d4906e0c95068f90ffc4436bd2904ed9e40418160acb2a8868fb617a6a16d2f8b82714192aecf5068fad8e5c1720cbd061e834cc2d26fcb8eaf6c7c2c2b160ccb0ecd87b6dfdda1ebd50b697c5c197a09c504b8832555c72ecf50f948347c3e620c3d2970915c42f0679d0ff76c2004102616a36776879442d2a8444e776c775542da0c2f0fa2a48e50bea483704b8832541a3e1f29758482144115e080517ee9843395db0b890eeaa85b4167209455076b03b43f12d7c54cc68347c7d865ce1603285fcc10160a0b06858aa2c184e1ff306058582c16160c2f04dd8562c3db6098b0b1d8256c2f0e08137ba485a8c115e8fc905a2821441009a0ed8470a663381db1dd550b6b5f15331a0d1f1f619738580ca17f305058aa2dd3f208270ff98582c185e0bd10b5d82a2c2b161edb0ba58291c3fc6e42904b18e0b4115db36dd0b682ed411ae16770b478207c3cbea5e54eb66f5b61a8ad964eeb6c5a5da2499d6dd0b68235c18ee16770fcf8797d4e49b56d8f5ea85b562da0bb50f3e85d5c11ae0c770b3b87e7c3cbed5e4f4b6c795c3f6e1fef058f835158fb1b16d8400b85b41902cd78f0b6f44959af1a16d84de85f4c3dfa09fd0afe87c8c11460ca3055187acc13661fd7041b85bdc3dee0c4f0f8f8297c187e0b3f05be823f42e6608b3040e835142dd299e5066f87755c8dad62904e1af234b9c22d8304708773ca4de17f304058282c2fca1ff306058582dd1cabfacf236c77543fca1f5d5e4682385d0da3ec32e70bff33d0db1dcf0591af4b4a4dee8e50befbb6b418b60a5b0b2d87fcc1816160b5fd6c562c18361edb04c582aac1976174b049587fac2c7617cd7e9682e243baa1ebd05e982f8c2f461da304d182cbc2cf20d33392487d1418861f835b7887abc749e15ef06aa85bcc2c7ab3f905647b6b63d7a89ad0ecd82e6c3f361ff306058242c2fd60a1b0bc58776c2f9afd2d0bd18768c1346097d0621b6cb3135bdaad0bf98282c3fe6160b0f858562c18361edb0ba587fac2c7617cd040082e243d7a0bd347e2832f5cf721e1104be87a84b75e08b10ed1825446845daad840085e243baaa6c5065e85c34107a76250af7a42b5095a08b1042885b041aa21581059785a843e8a2cff3636897543fe21e290fcaa9c44b0920b8704cca3ee3095b0801060082f443d421ded0ac08329d10b20ac104dd830243d760cc0c856c20043d7a158b0ec5b2cb43fe60c0b0ed18268c175617eb191182b2c1436097d0be6825451f8a0c430fc18560440be09a11fcf76cb617121e8b5e7c972ede7f1cb2d8ac58762c3f161ff3060582c2c2fd60a1b05ed85f35fa5b5baf77426f4b63baaffcd7816ba0b588724d1948fca89e42fbe0b2f0fa2a10b410020cbd0b86820f4ec4a15ef7316a551412eafe3972cc85604104e0c270b1385a843d4216bb04dd85eec59fe08b1055d89bf418f60afb0bc3877ec10a2282d128a82a83cc5b0b890f5e82f4c3b4609a304beb0be5985a0c3b051d858ec3fe60c0b0b0587eac3db617ab0f5587f8dddf2) (ReplayFast.packedGroup 5 0x2dd2081d0484a59f4102a09570bdb87c3c191e081f0b8f85a7d6b39967dfd3e87e3c129e0d450b74b2773f4fb0c010bc4a6cf412820b410b4887644172217910fc8828a4152e099706ab8235c17ae16370f1b82e043d9215c906a285ba4103aa54d0470b91f46cbadb3cf23ec76343baaa16d0ff287d75b77a0b392e708fb0d33f2d7c561ee85fcc14160d0b154587b5c13ae08e50ff98582c161617975d9e8315c3db6163b04ad8ba043b2a08137ba485d9c2d461f970b5d82d14170e0804eddec2e5d81ca72ef68de87b5d1e8a09d70b86a8ef544f2b5bd0bcb68ef617a6b5bd0bcb85e8d0cf21fd30f4abc9e53f0a7249058e93714b75db5bd8eea826f542da1f45782e87b35c2f2bb65063c87fd42f8e1fc70b5d826ec2ece1e17060b9756ba37b082d5d9e8275d42da973d4b14a12f5fe7adcc9715eb9af42f2e6d17555eaf834138a17670b5dae433cd7bd7295f948b9e5697a1edb0f28879c43fe6220964dc6aaf6137aa16d758485e5c3f2ebe0d27b89f623c57b09bd50b68762418e2b4bd758485e5cda2e1f975f0682714f692bd0d71946d2f7ae52bf2904ed85a543ca20c0b4994612f742da0835475aa1f95ae52bf29173c87b6c17b61e510ff982c2dbfb21e2b062d87e2d0f3a1e78ff9ec775542da1eb561dc85d14f1a6bf29761487e5c2cae1695305565cf63baaa16d3cb3b82e5da1a1f450bcb6ecf742daa60ced9efc9750cb99b3dc99e87d5c151e1fef042f8257c1a8a081d74f264cf63d7a0bd350b6ad4f414fa167d0609878cc186e0d450b74820754a9a08e16fe66d4f61212f93d064b82cdc2cee0cf705fbb6f73f27b1dd504de85f4c3fcaf83d068982c4c15660a370afb8793c153e1e5f0f1f833f41a8a1dd50b74820754a9ad0e5047082974effee23d1f619738587ba17f305058342c2eca08e50ff98582c16160bef102887b6c2c76095b7ba4856bc19aa6fc8f11ec30042f9e865d0591963bc102e0a170b0b85aec2f76087b055d85fec2e0e168705fd85624b53e1d890604bd5e3f07b0d45741e85ba4103add6cf41ee1f75207adfdd0b74820754a9a08e16ece640f7d7ba16e9040ea9534142208e1632e8267bbfbb081d05c4b1f743e9216e952a6823858cbaf25d056b8765d67bae524e3eec5ba5c7b987dd846e8775c3f3edbdd86a285ba527b9ebddd0b685d5c18ee17ef0bcfb4f7367bb0a5d4a2e74f77abca0acec9eec2075c7bb998d0470b517387bb081d6be2ad795331a5ce11f61bef142fe6080b050587fcc1816160b05458562c3db6159b0ba587f8d33bac8e94efc6677617121f8932d7a77e393bb0c0104de823042bd20819060c828643d2e1597069b85cdc111e168f04278353c3f0216410fbe85bf5b5ba1ff77eb48a82412b60b0b0685820747d86a54ced6ec2ce5ccba1d8d5f6c8775551ba0c0f0fa285e2542da081d52a6bfe9411c20a5d05dc8221c190e16870b5d826ec2f76))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 76 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 76 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 76 ||| pos 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b76 : f 76 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 86, 92, 97, 106, 113, 120, 128, 144, 153, 212, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 76 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 153 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h85, h86, h92, h97, h106, h113, h120, h128, h144, h153, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R2.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b72 b76 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x5dc09dd076e056ec39b809ba08dc0b5dc06b83aba0d5c195d8257036e40b703373c137003720a5c025d805f0117430b83cfb839f001743d703f3b07ce075c81ae06ae7c073815721d9c02b9872e032e41b3809738167062e433381173005c0f9c83ce01ce786ce02ce40670153b0e9c069c814e00a770c9c0e4e824e004e61e381f1d078e0d8efc1a381c7206381a3980470787414701c3b808e01874387018730d0e021c820e000e787f6010741fb0303b040e03ec800702f6707f601ec81fb06fb60bec1dd906ec02ecf86760276403b03db302f6076c867b01b6704f60d6c82b600b661cd80cd9026c0c6cf046c006c87d601bb60f580759033e0dace1a7c0a7d05ac013ec38f818fa047df80d6061f43ab010fb003e0fde83ef01ef70dde06ac82bb0156602ec19590e760676f04ac00ac87960396600ec06590d2c052ce02581c59062c022cc36d806da1858056df042c0cb6801607e660f980bbd01de04b6e0798016d0dcc0f36c1cd8173203981d99e1a6c1dbd053606ccc04d80b3219980999c03301d3206981a99836f016f415300533f0e4c064c866f012661898089905d604dee1dac0dad02d6004cc3358135a01ac1eade1aac0aad015600dec19583e320f181ebdc0e3036320b1800ad87cb00c641e58165be1d18032d0e96068cc0a30125a012c1e2dc1c583232062c0919868b004643c301c33c38580c32002c1a19828603f34043038338306077341b9808330ce60c0c82067f00e6000c87fa03fa607e80acd075e0e66e0be803e9035e03a6c3578069a01e80abde1ee80ee903740d74c15d005d21ce8194dc19d009d2094c18e980af023a4029801d3e1e4c1f69072607b4c0ed036d21968064dc12d002d21e680e69819a029a404d038d3c3978349a0a4c024d8313031a4089808d3861a021a400d03f5307d403d486ea02ea7e03a8184d0ed40426c00983f1a0f8c0da9c0f180b5219a80b8d826a006a407183b1bc3d501d5206a8198d82aa00aa413183953832a012a43150115300c6034682a303ca7c0e50051a0c8c0b2980ca062343a501a538223002340a50325304940094878a038a7868a032f4161814530e8601148343070a7061402148143060a604bc08290fe4fc1f900f921bc80bc980f20772432181b938172024343390139300e40f6483b20383781b206b2415900c1b01640e6486830283701060e0683030132608c800c9000605a4f80d20752417e81a930efa06fa867d03bd702a404a48052079261af40e49057a0324f0d24052480bd073d60cf404f50c7a07bae07741b7505ba01bac3ae8317a0575f0cba04ba805d079d60e7406750d3a053ae02741c75063a0744c08e810ea00741fb5e06881a8905440144c3910191204880089c3e10117a07b40bb5802f03c240e103613e0b0803090e840684c0a10076a1f3c0db5c33683212090801098782038240c103413c1410136a01b41eb583ad06ad40410156b80ad070243968196b025a0c5a82027f800203fc40fe017e3045a005a87cd03cd7039a0e9a80fc077c605f005350c9a0cf8f049a04f8878d038d6023401f10f780778e06f01af105780178c39e019e204f00035f0fea0c78823c003c61f700f7103b80db8e0b7003710eb806b8c0ae032e209700171e1e700f3d07380338c03a83daa0ed41a71c14e004e21c700c71811c01b5415a805abf0e6a066a861c001c61fb008d50dd801d8e0db005b10faa07aac0ea80e7a1eb00eb1e06b01ab1055801aac3aa81aaa02b01cb1c1960316208b000b187cc03cc432a802abe1e540e550e2a0398c366018aa0b300331c36783a6218540855834c014c41f283263c1728167a03941d9580cf036543a781263804c066543c601c6304ca0d18828c7e02301c310f4a0618c08601d2a06941a95c3128306208300f15800c01c5436283fa3c1628062a0514191583f4024540fa037a382f4004541428042b069e020a877406057c1ba0102a00141fe5867401f9413a003a380f9077943da01da303680d6882b400b4783790179433c803cb0f720d7282b9073970e68066881340634608d00ce50fa807a8fc0ea031ca08e400e586d402d4406a03aa383540154432a012a30db205b287940394781940294404a038a306280228861400d970eb202b286590214600501f9107c803c8f8059079941cc81b2303320d328064029970748013286a402a460c6402910e48029ef0fd2064883e901e961ba404910c480c9ee03a40f1103880d88c0b48334a0d11fc0a200d4a01101e1186a902a941c200c2386840284404203823060802088204032978129000443fc01e4b07f0039281f806f870d920ef083490149619240de102f00492f80490678403c03dc30f12071281b802b870e700d128338013860a241c25049e0470f00700fb083d801d8618240b610de201b0e1d600d6102b00cb0c12c002c203c419c5f807103b143cc0158b009e02628398019870d30053080980718618c40c61023007a2f03a20c3082d100d160d44086100300fd0e0fa007a101d00ed0c1b400b4219a01e3df00a20f22806807a860ea006a10d500550e02a00645071e0e22c1940094208a000a1e1f201845079006c2c0b080e421b200b21c0640330a0d20063d814806484130bf0d1e04908048078861c200c2102100c10e08200a3d0742011ec38780d0a0dc005c1e1c8419c106420242c038035820c3c1885c0580110a043c1cc1860f0130431801183e00c01f4107a003a0c3680160a1d040541c3280128201401e418390014140c80020bc3c0804821a041c4183100110430801083801007e040408180b07c0041e81e07c37001702003c1d8183600160417f03303826007f743bf003030f40074083f7017e781a006a04150005030e400cfc83be02be7017c03ee873e0120618800cf9027c0440f8020063e43e0036f306bc0380815e06c070cbc058080c0025e61d000d0100bc0280f0c8004808040078060e00060105000100e1bb81c0106000200c3b7010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb58694874d435a918b58b008226a216b0a4107c047cd6178608230d9ac2f7410860f528e9ac7f541e1d1535876883d6c226b0e7305f9478d613e20b93058582b6c21120d888a1ac100417420e6107c047f5611da17d58aea86f5608020a6106d083e022bab0ab30ceac3acc23ab0c1b062e47b561f6616d5870d8317235ab09f104ce85094109a11950bb28306c1d660b0b06c4821241c3a0c2705138389c124e0f3b065d83aec13760b3b05bd83c1c198e09fb043d8341c3a89159586c4824c41de111958fd2839bc29ca1765060d8386c12360eb307d9831cc1566090b06f985b943dca09af080a83c3c2c2b0401047683bc415e20b3106d883e02202b0a83078783314183e0969071c8356433cb0907065d827ea3dcb1cc50db245b961fca0f7907778354413a114e586a286594135e1b650bb2c62c41e1d1b65860d83acc163613510e34465961fca09c5078782c7c316208ed05d88386c30cb0af10832c3ecc12151fa58f7885c24135e11a5062e82db4150618a488d2c10041836091b0759831cc15660df30cc4462961f3a091d058e826fc196a0bcd077a87444198d1925860d8246c1d660c73058d82b6c16b611d08a12c351c168e0f47046383cec19760ebb05dd82cec16f60f070663827ec10f60b070ea247316158a0f0e8a62c2bcc17e60eb3073982c6c15b60f5b0a58475162a720e6f0f7885c24135e1b050ec28511439120f0e8a22c27441ba20c51044882a442e0209510e9c47616230a09d1062884ce2230b09f306f983ecc18e6090b048d83c3c13e208ed05788332410b91b0587f283514182a0e15078783d14198a0b1f060f82a0c317208f9077785de41aa209d1057983bcc13e60bf30759836cc1f660e73055983b2c15b60ccb05cd83d6c22f211d08bbcc722413a20dd10728822441522170088bcc100414020df1052e83d241aa20f89095c8210417820b1907c08396411220ba907ec8290c11460e03073e826e225730c3507b483ac41b8118b985008356412b20f69058c8210226730b510e9cc5cc4137d15398d7482ea41e1e0a0106f883f94353209af067c825a41ad2093908488307c108208a5044a83e24198a0bc107a484d641d660af304e88314410f20eef07a8842c4137d13598200827c415660b0b06e583e041b120e310788837441de609f306f9836cc1f660c7307e58242c1e560ff907b883c54110a0ef88d4cc2b142e321351042c8392c1d660b0b0db445c66080209f1058d8226c15360eb307d9839cc15e60e4b0445829cc13a20dd104cc855a412421be986c483c441f011de984d0834a435920e6f0e7483acc25d11ae98e9883f9225d31f090787473a616160b1b0d14826bc26a20f0f0db4c2b14295213a904e8455a61be20fe507a4835441f120eef07bc8424238d30a5d070d8246c1f660c7304a582d6c3a5113a984f8862c41c360fb304768242c1de20af10498823241b1114a9852e827cc17e60fb307398252c1eb61d2987cc821641d460aa306be832f417b91a29850083f941dc209e1067c83c3c10820b3b079d8381c1a8e0c270d4482674109a1091070e46b2608020a0104f8826743de2170904d783b8413c20f0f042082cec1e760d47061387c241d660ab3058586a24109a18b1048d8387418e6084906f983624331309d106e8829442d13089107c046a261622128986e8872261be6148986398246c31611089878e83d4a3e130c1b0c5845c26080209f109a8850241d660ab3058582b6c23a20f5b07398702617e613708a04c297415e60e4b072d837441d460aa3052183b6417ba0d7d05cc47bc6080209f1058d8226c15360eb307d9839cc15e6088b053984dc613a20dd1044882a4428a1117182008297415660b1b056d847441ab60fb304a5821641f320fa9043483e0410320bdc8cd8c306c12360eb3063982c6c15b60b5b0a58c4d4423a118b184768317221630eb5041647cc61b4a0f528b98c32d410591b3184248362226630c350420474c61a720e95071c464c61ad20d588898c2f741ea6089b0d18c3ecc13b5123184f8828a41c520d888c18c2c2c11160a8b075983ecc1ce60e5b044d82f6c23a30a5d05c983a8c15460a4304a18534617ba09c307a9443461d66092a8fa8c3e74163a0d888da8c2fd41d991351852e82ff43421155186d9839aa32a30c1b050d879461d660db307d5839ac1fea0f0c8a28c362414a20f808828c604416351f9184f88306c14360eb306d982c2c1f560e6b06c483fd41d220d0c8948c306c2022091a8a48c3f9410ca0b488848c6c441fc91f1186398246a2e230fb3070d46c4614ca09388988c27d43a230f3b0623454461d5a0e488c88c2a6c22230e730539478461d760b670d304684608060bdc8908c3acc1cb51c118430835841f01181187598306a20230eb3063982c6c16b6112089f0c23a41ed215e1861e867861132084088f0c3cac1d460c7305ad46b8616760abb079d83aec10ce0b670fb0c6984132517618d308364a36c30a5d076582c6c17ba087d08b0c39f419711e61863082d841f011a6187f283e4c196608b304e9461861cb60ea28830c28041cba0d6905b484e8610821da1861e856861b760bbb0653446861bca0f888f50c2f742d430eb3058d46a861df609588950c3cec1df51ca186f883f9416f60f0707c4837941b711b2185e182a8c19720e5b075983b2a224313c1052e4788611320c3c8b10c397419060b03061e4708630420aa28a10c396c15451821852e82dd41aea0ed50de0c25f417b913c1855183a8c1b860c4305ee44706123209588f60c27c4172609ed07ce44b0614ba0aa3075187d04117a11408fa0c3db416e91741852e82f741afa0b9907cc823141cd1114185ee825f41eda0d748d20c27c417260d5305a983622308309f1051f8367c1b111781872e83c0c12060c3c8ec0c38b41a860ea28cc0c220c1a060c3c8f40c397416760dbb079d82eec1df60ca706ac8220c187917018200827c410be0bdf05df83e041b120bb30b00c3ecc11151a018200827c415660b0b07c082b7c1b11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d0efa8328c1c7a0b428a3dc308c15720ecd05be83c841e691bbb85b48356227771a2d0551476ee1a3a0f528addc208c1eca0eb888ddc280416f60f7b079d83aec1df60abb0f75462ee14ba084309ad83a8a2e771231042e46cee18861a3a899dc396c16b60eb3063982c2c12361231062e468ee1ffa0ea2891dc2c542462103b0551460ee14e20e44881dc484416151fdb8c08821722fb70a5d058a848c419460aa30445838f41f66089b05ee46b6e1cba1061061e8356425420d26886dc306c1cb60f9d07268328a26b7093d04194756e17260d4b076582b6c16b20f530411832e224b7082307a94716e1fea0eb307d54616e14ba0c1b050d83acc1b660b1b073582f7418860f0c88cdc356412b20d19083046a6e15760dbb075d82eec3435189b84e383f1c195a0e6c8b8dc3c342aa20a1a898dc2cec15760dbb079d83aec177608670d0dc2d9c194e141a8e0dc67541635141b872e83e4c35c21a6105898244c1b261deb861e82b8c13a519eb8ab5871aa23d709bb053347bae326208408b75c3cec1d760efb055d83c9c1ab210eb8420833a41879176b8693830f236d70fe5047c833e41f5d156b85c98306c12360eb3063982b6c16b610fc8e35c1004361a095107ce825343a560adb04ed82f6c1d660fb3073982bcc14d60bb3054583e04331a0d0d06a0837423e570a5d05b582c6c245a0ccc8e95c27c417260f9d062e83474163a094d07a98390c19460e5b04ad83acc1b660b0b0735820ec1b12090d05d287b2e155a08328b65c54441a191acb852e837f41ffa0bdd058d8226c1d660fb3060d8396c13b6114b045186cca2297198305c94792e3de6158b0bb24692e080209510cc683e0412c20dd08825c3bac20b91f8b8200837441c920d71072082b822b17040104f88297417260c1b050d8246c1d660db3063982acc16160fab05b582c6c15b6098b06f982d6c17ea0ca3071e82f7414fa0ccd068e82c7412a2198d07a9836241f020dd10cf9c3f4c1c820e488f79c3f9414ba0c2306e1823341dde08f907ce8306c1d660b1b05ee83ff41f8a093f04a882d44385a0ee10986449ce14ba0fab05b582c6c17ea0bdd053e83b3237670b9307ce82c741c9a0f0d0535839ac1ad60eb306d9831cc16160adb06cd828ec2e67112d07a946cce14ba0ffd05ee82c6c1d660a6b062e831d438651a338759829ac38670f9d072682432306709f105c982c2c15b60f5307ce82c741c9a0d890486829241ad608330969c31cc14751cd3840a8392229a70fe5070c82b9412b2160d05dc46d4e13e20b93058582dac16360adb0cc98328c12b60db304c5839ac2d060f5307ce83174111a0b1d06c482e942a211993852e82e4c1c7a0e4305ee83d4c14fa0d1d06e64624e3386093f0a8983b441be60c73048d8550a2a2717a309098550a22270fab05b582c6c34270bf50d164484e080209f1052e82e4c18360a1b070d8246c1d660db307d9831cc15660b0b07d582dac16360adb041d82e6c1be60b5b05fa82744345a0a4106e183f0c11460f81070183d4c1442093d056682c741b120a49041945e8e080209f1052e82e4c21060c9107488306c14360e1b048d83acc1b660fb3063982acc16160f8b05b582b6c10760b9b06f983e041b1209d1041082884163a0dc9056683734102a0e3307068370c3b1a0f528ce1c100414ba0dfd07fe82f7416360a9b0759839cc15e60a7307688274414821d4387d083e022a870b93043a845f4197e1083076882bcc1de60bf30759836cc1ce60b1b056d839ac1eb61a830cc1c328c1c860f530b41c34741f391a83852e8370c11460bdd069e82232210709f1074884ff41b8608a308818540e1d660b0b0fa84440e14d60f9d0b01c27c414ba0b1d07268362411160fb3044d85ff617ba1bfd869e8243227fb09f105c983e741a3a0b1d06c482c2c15160eb307398396c17b610fd865187df61c860f528bbec2b6c13b60eb307d982bcc17661fbc88bec28342f7a0b1b054d83acc1ce60af3053983c3c3f7b1bd504e845ef608020a5d0836868741d660b7305798232c195609eb072d83f6c13a218bd852086d7418460dc307e18228c17ba0d3d049e82cf41f3a0b1d0f6e827c417260d8905c88322c15160c73073983d2c17b60f5907a9847761b4a0dd88f6ec27c417260c490524831b4106608ad07a9868c415d5175d852486e3236bb0a5d0651838f417ba0fd5053e874743b3a0f6b06d983c2c1db60f9d082ec27c417260d1d058e822b43e391d9d84f882e4c1d9a0dcd05fa83474163a0c6b0456831cc19160ddb0f8ec36241ea60c4905e9831b23a3b0ceb0575836cc1f660f6b043586d42343b0401052e82c2c1d560fab05b5823ac15b60bf5097683b34345a0a7d079a828841eb6113504e844bb613e20a5d05c98370c1f8608a305ee83d4c1a7a093d07ce82c74115a0d8905d28312410660c3b07d982fac18d9106d85c983b4415e60ef304f982fcc1d660db307d9839cc16160fab05b582b6c10760b9b07ad82fd4345a0dc307e183d4c225a0b1d07ce444b613e20d8905d286e32345b1a0d052e448b614fa0bdc8e16c1004140209f106f883f9415660b0b07c083624188208490d4644736080209f1052e82e4c15660b0b07d582dac15b60f8105fa877d414420acd04ad83b341a3a0b1d06d98370c1ea60d89041d82f74174a084306b1820ca371b0a5d0451876361066093d070146636080209f104a882d4437d11a8d8420822ec15760cbb075d8221c1ef611a1097a46c36119a0f9c8986c31441ea20eef048c83ee412b2160d895083c1a341b0ecd0651829f41c7a0bdc8c06c2bcc17e60eb3073982b6c1eb61df5852e82e4c15460ea306e183f0c36691af58a6283b4225eb0c5107a8821e41ddd18f58ef4872d4162213b5078746dd62d6a0a0089bac50d43aeb0ab305d9829cc1d660fb307398396c13b60a9b08e8451d608020ab3056d83e0423a20fc10a9a44ed612521fd50944456d618e6091b062e446d6154a0e488f5ac23b42ba916b5859d86ad61b6a0840895ac70440801) (ReplayFast.packedGroup 6 0xca3071e82d0c1fa60dd307ce8317416da268105ee83ef4201e0c3d041a8cc4411160fb305d983e0418823491079d8311c10ce0af50d4d86ad269230a0107c982cec12ce084104e9869841b6a0913057a8264c23d60a469988c27c41b122a010fc582ecc10e60f1107d9831cc1faa09db08254b84626a2175f058d8226c15360eb307d9839cc15e6088b053985e7a70230fc306e18228c47c213510baf82c6c1d660af3060d86c3413a123e1852e82e4c78c20bdd069e824f45dc20f53056d83acc4cc12ee184f8899841d660b0b047582b6c6ec20a1b048d836cc18e6083b06f98bd8416a2157b06c44bd8624260ed09bb0c27c4361a1f4707ce82c74115a0d8905d2862ec10760c3b06d983ecc1de60beb07688d98618920c6c9330c306c361a14de9530c274c34c20e1304c94f18617260b1b044d83acc1f660b7305798306c13360fdb04ed83d4c361a040104f8827441da20a410bae82e424b430a9904f8837c41fca0a5d072e82e4c4402268115c083acc15660b0b07d582dac15b60bf51e1083d4c1a3a1f2b04e6828f41c7a0b510c3f8328c1b120d190424825641f120efb05fd837941e7609bb099d83c1c12ce0a6705b6831e434c20f7d04c94f08614ba0e5d05c983e4c10a60dd311e082574147a1dff0c3f823f4124609590ddf8274a478304010500827c41be20fe5052e839741f260f2304ce82f7424e60fbd05a88254430fe0d8907c08230c16d208490620835643d020f89042083bec13f60dfb05fd8379412320f3b065d83aec137618a70e50831ec128e0ba704b382d1c144e0b8707638299c1a460d3302068698413260c9304de838741f1a0c4d0796820e41eea085505e483a8257030a5d07c98306c10b60e5b0651838f416860bdd06e9831741f7a0b6d0887861fa4d0309f1052e82e4c16360f1b044d82a6c1d660db307d9839cc12e60af307458306c1336085b072d83dac1116086b05398328c17ea0e3d05a183f4c1c060f9d062e829f4163a0ecd06c48a80612a2198d0fc54880617260ec307e18370c3bfe0b1b044d83acc1f66099b04ed8380c2d4e0f528effc27c41be20fe5052e82e4c17ba0a3d0c3f8346412b218a7077d8374c1e760f53078382b6c17b60c790759839cc1bca14df054583e2416a21b308c3fc3974187a1adb0e0b8349a377f0efb079d8259a3b7f09590b06836e2337f183f0c6f82dbc18461a1f0b9f84d44217d14bf87fe837f417b910bf87a88670c2dbd173f878d8226c1b660fb304e5826ac1ed60b4b043582d6417ea0f510ce1845ea307f0aef06118687c2bbe0eaf050184e5c26a115df854c83d4433861edf8e5b85b7e29be0eb3056d87d1c222514df872d86d9a31bf10d70c2b87fbc26bd175f89a8864442869135f8dcf838bc26a20b1b044d82a6c1d660fb3073982bcc11160a730918850d42f3f121704e846e7e18461a1f094f83acc1a960ecb075583eac16d61c96894fc100415e60cab04f58306c1cb60f5104e883b4414821b5d054d872dc1ce60a730a1a4687e14ba0a15091882c2c1e1613ef064547fbe1532188f069484bba27df0eb306d9831cc1cb609cb07a585f6c16b211608977c55bc1836091b0759831cc15660b0b06f983d44331a152e8ab7c10041402095107a882bb4225e0eb3055982c2c16360f810cc683104361a14af0b6782da4106a0d590f4083fec10820bbb06da87b3a295f0a5d07de82f741c7a0ca307ad839cc17e6152f86e886f5415ed112f85008266c10b60e5b0cc78328c1b860e03051e85b3c162613b70d708698412ce0f3b077d85ada3d9f0e47057a45b3e14020fe5072e830f435b60d27079383cec1d760efb07038311c1f4e0867050382d9c1ab20959046c8698412d20aa106c982bd41dea098d06c682f8c1cca09388cc7c29741cba0f93071e8380c16860fbd06e98543a311f1cb70ffb8396c1d660b0b056d848c43e8d150f8807830f4221f0b6906ac83bec17f60f3b04dd8259c14ce10568807c6ddc1f251ff7852e82e4c1a521b67075982b6c22260fc306e183d4c17ba0dd3051e839741f260aed0f3b830f436ef0d27079383cec1d76086705b38415a3cef0b1309db8698412ce0f3b077d83e9c10ce0d590749825a417c513b785008264c35c20a6704dd82fec2d6f0d5904ac835a433c11cb78200827c417260b1b078d8226c15360eb306d983ecc1ce60b7305798306c13360fdb07b58222c10d609db0539848c417ea09d107688290417220f810524828841f3a0ecd068e8370c371a0f52886bc29741ffa0dfd05ee82c6c11360a9b075983ecc1ce60af30445829cc24621a4b0ce14615e372e08ee882bc698413a6091304c946e5e212e1397878d8226c1b660fb304e5826ac1ed60b4b04358725e16b20bf507a8845ea212f0f510b7347c5e1cba0b7b07bd846ec1e760ebb077d83c9c1ab2095905b487882242f198d06e84705e1e7609190d504605e18460aa3072d83acc1a960ecb075583eac16d60b5905fa845ea2dcf0fe504fe84d44195e0fc506948449c30ce0eb30db3c2dcc15e608cb0655827ac18360fdb0d334599e37760c3c8d33c100414ba09d10c5e83b4230cf0a5d05c982b6c22260ec3061183f0c1b8608ef07a982f742d4f0dd3051e8629c12320d190d6d4629e1fca0f9304ac83bec1e760f0704b3831e417ca09d28893c396c1d660adb0fa34689e14ba10db0651824341b860d3d05ee47f1e15e60a6b060d83b441d2213fd06e18228c2c051ec788cd82b441df60f3b04bd4731e1e7609bb04b38299c3ec11f478200827c417260e5b04ad8356c16b60f5b0759836cc1f660c73073982acc16160fab05b583dcc10760d7305cd8246c17e60bf504e883b4437aa0a4105c882b8417e20a2107ce83b341a3a0dc30b994741e080209f1052e834a413a20ed1052087dec31f61df5075182a8c15b609db06e183acc1f660bdd05b9827ac15d60f3d045e82e44189208ad0636463ee1cb60eb308e647dee13e21121094883a442a060e5a8abdc2e941065197b84d68392222f704010a3d829722cf7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26c518bc89ba24d8b0ffd1d62c4a444dd12ac588e08466a658b0b77109c8dbe4111e28c49a62c25941e2924c58a1a82742718b08b108da4a31608020b93194287b041f3a0c5d068e82c74408a0403112283c5c1e6e0c9f05808320461320a6b06b583acc18e60adb0d008362c147635a907a94891626a23339058d8cfa41d66092b1b8c8335c5d912045852e8a614750a3719069583cac1b660c73073582d6c194628e906e1834f46f112985852e82d7419ba30990701839ac1b660d9a9d42c335c13ce26e89942c297417260c1b050d8386c12360d1b0759836cc1f660c7307398102c16160f8b06258372c10560cdb056d839ac10760d7306f982d6c115633e9184c8328c6e323179061183f0c1b860403069e824341bea0d4d072683d4c3176081505d283a947bf204011af8827441e020ae09efcc100413e20e010480830641b120af906e483f8c150a08709b7cc385475f126f98aa88256a75f30df707fb827c414ba0b931ebc83a241aae33e90535839ac1ad633390759836cc18e6093d056d8256c14763b389ebcc223c6af12d798748839226af3287918bc87b0419ae26e898bcc29741836091b0759831cc16360b5b149c4a9e617260e5b04ad83acc1b660adb041d820cc1ea528798200827c414ba0403069e824f46d720fd106188322418da09eb06f582fac1d660db307d982b6c1436095b04b58f3a26d733cb90486839ac1b660a1b0f608b52279730b9306fa8436c5d920eb3050d8246c15b60db30639820ec16b63b3984198ace67d920ca2999cc297414d60e6b0759836cc1636095b149cc2f741b860ca2909cc100413e20a5d05c983a8c1cb6095b06ad82d6c1eb60eb306d983ecc18e60e73055982c2c105608eb058d8336c15b60ff304c5839ac1bd60e9b051583cac12360bf30f6083e7418ba0d1d058e8cfa460323b19184c8c664182a0e15172c83894126e0c5f050483e0417ba08ad04ea83f8c121a094d1aac831b41d7a0bf905584d566080208e304e883084286a082105c283b125cb30a5d162c8223413aa0ead05ee8392414ee1a40962cc100413e20a5d05c98966477320fd10618829dc18da3fc907a94ee6613e20a5d05c98ada41b120da307d18d9824b330a5d04ea8e26417b931999b8c887a4080209f1052e82e4c71320f53137482f741fa20c3104ea8358c18d93899853b83a443481309982008297414aa095504864dc6613e2251905c94ec66080209f105c98240416022e19148c89466184a0a25078a4a46613e20d8906c88375411192e198200827c41c2a2c1906c4836441c920ac104464b06614ba0c5f05ee82f541922088c980cc297411ba0cdd13f4837dc4f9127e985c98294c19ae2b6899f4c100413e20fe1070883c326bd30e5d069383a9c187a09b5077e487a673520ed09f74c100c1b66095b075149ba618ba2b691764862c416ed22e985a88274279d30b9307ce834741ea60e431474c70cc194530e984e383f1c195a096c97b4c224c6d12276987f2823e46c912b698200829746e522ba910b48c4a41e5208a906808220447512169870a8eea41f3a0d1d05c98c1a41d660adb07a98390c1d46095b06d98262c107625a89834c3a2c14d60e5b055183a441c9a16ca9dd4c7d4413e12ba985858e4a4535123a984f8836645c523aa89ad4c2e944b53202904194e6a6129a0f0c94d4c2e4c16160a8b0759839cc1cb60bdb10e44eaa62d060b9307a982b6c1d66097305798396c15460f9d046683db431620ae104e84dca617260e4b04a583acc1f660adb06ad82a8c1d460fc30fbe4e4a61d660e430c304c4a613e2168313e48b8a61c860ea307ce8396c12b60b1d0759836cc16160e6b041d83624174a2fc90419480a61d22197a9fe4c358c17b92fc9855683a44111927c985c98f7241ea61121090882b6a7b930b93058d8226c1d660fb3072d8276c43930aa31f64c3f0c1ea52ec984f882e4c35962d4909a882ff41636089b075983ecc14d60fdb04ed8e1c41f8608a3062e83d4c1f3a10db0e198580c1e1a0a490f654b52614ba3d8907e18370c11463789069e824f4346624709b24c386412b12649872e83bec6d120f3b058985daa7893040107f2835141b8a0d2f04b282ec41b0a0dc90490830626f130a5d05ee8380c16360eb304cd48e261d3a0f889ec4c3e741a3a38711d444962615c6091304e94a6261a4e100f079d832cc10ce09929b44c3bec398e0bfa9d44cca241d662f089944c2e4c1cb60ca3072183d4c1db60f9d06d983dac6f62094d0fe34bc2613e20b0b056d83e743a560b1d0da983a441b112d098200827c414ba0c1b050d8246c2ad60eb306d9831cc1a3a0ab3058582dac16360adb049d8262c1be60b5b0651838f433260bdd04a882d44331a0c7d07c0836241ba2093307208734a6be3040104f88297417260fc306e18228c62e20c1b050d8246c1d660db3063982acc16160f8b058d82b6c1cd6083b06f982d6c17ba0f530d4183244331a0e910c5d83e0413a20d890b018205410420dc898b8c297444e20bdd069e824f448e20eb305358396c344d2271858d83acc361a1fc707ce491c630661bb29c38c2c6c11360eb307d98396c13b6114a9bd8c67ac277527b18506866fc21ae0d2906f883e4c4a622c3105f683fb4103a0c1d071f8b8441d5e0aed05008ecc430fe08c3041a82da41ab21e8104fd83fec19760bbb05a38391c189a0af5042886ad276630d190589826d412b20e6d077d83cec1f8d253186f883e4c1a4a0b2507928b8441e5e2a310c3f834643b7d2a31846182da41ab219e5051c4b0c64b4238309a18c2c4c1879243184da830f2706338111708832bc3dbe040104f882e4c16a209511a688306c1436091b0759836cc18e60ab3058582c6c15b6098b062d837cc16b60f8106c4866341ba20ca30cf9859ea69a3040104f88e9441d660ab3058582c6c15b60f8106c48663411ee0b930530838c41ba20ef305f9836cc1ce6098b062d83d6c1946167b07e98392274a304010500829741cba0b9304b982bcc1d160cab04f58216c1cb6) (ReplayFast.packedGroup 6 0xf809faec23b415ad2f5d84f8858542b29275d861e8ed761dc6100e95aec306c1c36091b075983ecc18e60b1b06d582d6c3841315d8200827c43de2385d08e882b6c13b60bdb075983ecc1ce60af305d982a2c26e1385d8200827c41cb60f5b0759839cc15660b0b0e044ee7612c21d4295cec2e4c1d460aa30d9d8390c633a09c31ccec3d4c4c5a11d498cec297417260bdd1a3682c6c14661fda9d4ec100413e20e5b07ad83acc1ce60ab3058582fcc5e39289d86218390c29a1209d875189be416192f1d86e88f47413a1271d8200827c42ebe24c506e88f476714a0e910a284d4761cba0f93041e83a0c13060d8305c1831dc10be0bdf05df8234c127e18f50596834a45c2209be920ec2c6c703b0eb305794a0761cb60d5b075983ecc1566094b042c8f6b41f312bed865a82cb419e923ed852e8392c1cb635ed87cc835f4154539ed852e82e4c10860fd305ee82c6c1e36089b054d83acc1b660fb3073983a2c1c96092b07158222c14e6085907cc848c440da0f1493b6c286c7c9a091a95b6c317426760a1b0751836cc18b60b4292b6cdab413e1396d860d8b9b436c9316d857985a8429513e6d8f6a836aa5cdb0eb30559850d24cdb0b2d0c7a4e9b614ba0cbd042182164665a0eb307254d1b614ba113105c94e1b61f66089a9436c2bc4551a085c9036c100413e20f9d04e483624638a0f81066083d041c913dad82008374413a20f411f664e6b611da09e694d6c100413e20fd1041883dc419ad36ad84e4822724d5b0401052e83ca436ca0f9c9156c2bec1c0e09e9059c4d2b614020e5d059d8271c1f8e0d270420832b4187a0bb51d96c2c4c1ad92b2d85c883742665b0a5d05c982c6c15b60f531b8c8ed9416560cbd07d98252c10b12e2d852e87a847459262d875982b6a745b0e4b04958216c1cb60859078a83a8c15b20b429c16c288c1545282d86d98286c18b9202d858583c2c1d660db3060d8206c113a085c99e6c2bcc1836085d0764827426b9b09e3061e4973608020dd104e8825442d1121cd9652830f27d9b092107c04bb3612360f9c9b66c100413e238a504e883b2414a20f9d07c08306c1d660ab29c66c27441d920f9c9866c10041d820e689fa6c36cc1036089c9ba6c2bcc1cb609d1046682a8a669b0401060d8246c1d660c7307c5837cc1b920ed10410842d27c9b0db306398316c16b60b4307514a9361a420f809926c34a44899224d875982c2a789b3bc50bc04b1361bd60fac9a26c52fc14b9244d8200827c45a4a25651946826041b020fd10418822241912368d070a823b414ba0c5d050d8c5e4414a129106d9824f4107608329b46c23b44d1b0cf11d46c3174551b171104854ca36080209f113068102414120e091e8682e044dd20a1b1052836cc174a098b1d86c24c45af12b0d847883bc41e8a0c709e86ca83414ba26e917628c5e4414a1291069e824f408060ba51b5c498366caa320d1506cc7943161320d84f882974172627f506f68273c3d821291050d8c5e41b660d3d0735824324feb040104f8829745eea0f29045482f9c109e0f5d056e89ba418360e1b048d83acc1f660c7305858252c17360df305ad836241d4620f507018238445d130f587a28ac5241eb0ac507b0826625eeb09f105c98d354104a0c25051283894124a0917058b82cdc149e0a9f05cf8217c14be0953113a82cbc158a3b650b5088d9244eb0a991ada83d141e2a2365079583acc18e60c4b04158336c16b60ca306118370c1fc60e85054283ec4183135b5870f886d45d6a29b5858d8c6d61d661f0890dac27f4252218b0975acead41ade0c231c5a4ead61fca0ae5047c838646a6a0d9f06768c2d4716b0ca3145ac522416b530b5852e8370c17ba0ffd0d9d82b5425220d5b042e83ecc169a0dab073a4d4d614020df107f2829741cba18b1050d8246c1a3631790948836cc18e60e73051e82cf419960b5b04558376419463719043783b0c198a0def04b483e9414b20efb06fd83cec1d760b3b07838261c1a4e096705c38ca9418f20c3d0d30821541e260fc904a2832843d8d34d585c98ed545d8a26e918bc84a44414a040304298d7c42ad53b558200827c41fc20e1110aa862c25aab0b9305b582b6c1ea60fc3068e8273242ab0a5d18bc8257430b53655820083f941a8a2855054083a0468aa0fc5060b4d15667d20e6b1f748cce250ab0fe5108a89c5446ca0eb3058583e2c1896082b058d8336c632a3e9504278387c76ca09c505974c6561fca0dc5068f4fa5613e20fe506c482c744dd2091b063982d6c1d460ca3061183f0c1b86209506e283e3a412b0fe509a88104c1f8a3c48938ac3f941b8a091e958ac100413e20a5d045482aa4109e09cf06c48259417620c84908ac100413e20fe507e282f144fca0b8104278273c171e2365137483acc1a3620a50585839cc1d4a0d8904558d3124fcb2ee502008327c16020c8118f28c2641f3a0a6b058e8a7961d661a0098f2c286c1b660e6b184c4bb9614ba2365075982acc16363765055782cbc125e26e917628829462f21291075282d8c1a7a36b89bb2c4ad466ca3b659b8c84d4423c133658db28d59246cb092b060d8dc646acb1ec113744959614ba0b93076e827741b460fa306ab829dc1aba08dd1232833b444cb18b1066a8286c5f4a0dac9232c9e9470cb08ed0498862c41f5a0a1b17d2c36cc1bd537a59d5283e024f4b18b1060d8386c12360eb307d9831cc15660b0b048582e6c16b61a4107518380c158a12b50b0a4ea961fd20fb104c24ca96140209e1077082102594b0f93073383d9c54c138a5864883742514b0bbb065385e02414b272505c94fc9616d60adb1f64833324e4b0c1b048d83acc18e60adb05ad8ace25a4b32c5044782ddc19ae09e706fb8343c1fee2ec49712c39741f263bc513e28a0941e7609670d308274c1226368909db8599a504b0e5d077d8219c1ab20e9305b48d0c24f8b1981072e4ef161f260d27079383cec1d76086705b3869847d8a09d294e2c7c441f3931c587f482fa419c93ec5848982a4a5d8b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd51ba6822727c57040107f2829741e520ca9040b8375c129e0dcf07e7830bc151e0f8f05c782d3c11da0aed05418224c263636891952862e419f20e8f054882764505a0cca9ce5c100414ba308b0794822a41952082f044083d7415ba34cb07b08266459ba094a9a65c852c11da133b162582e4c18ba0c1b070d83acc1f6608eb056d82e6c115a0f53070183a8c17a638649ca5c386c1f660b9b07014852e1726085304768f12a6c970823065c83b2c1d66324b84cd8396c79153c4b92258b12e11c239b311294912e5b160c5d050d8246c1a360db30639839cc13160ccb062d82d6c115635bd16454b62e13e20a49062e84cec18360e1b048d83acc1f660c73047982e6c1be60ed11dd98f22e1c060aa29645c2e4c1e2a0e3306518ec341685308b8c588306c56160eb3055986f524e170b930519822725617040104f88306c1c36091b075983ecc18e60ab30485837cc1ba23a730788831241f020e2107b84c82e54e60c5c9105c9dcc263632a506968305c3d6a2ff304768a1ca40170cd705628a6b25fe7040104f88e3cc18360e1b048d83acc1f660c73055982c2c1636090b06f98362426a20d2d1d398374411920a5107c082d0449e608f70476823c249e7131b19524e3ce5ae627730696862c241e70401057883bc41c4220dc93b9c4c6c654a08f695b9c38f4194533739d3982bc420ca09f296b9c27c426a20b1b044d83acc1f660af304458362413e20d2d1c664e9ce1a5a09d09539c306c12360eb3063982acc1be630729239c56d41be538738cea82c2a50e71c891839c27441ba23a8d1f1e4bece11920a51106e823c277670fc304118234267670401052e829541caa3e6d04ba496ce149a324c9cd9c27c418360e1b048d83acc1f660c7302058242c1be60dd106248ac327967040104f88297463a60f2906548213c1a0208810c588306c14360e1b048d83acc1b660fb306398102c1616082b07558336c15b6093b07b98332c12160dab06f9827441ba2243305f8824c45619243384f882e4c1b1230f5076482b2416a208c905098a1b4116a0e1504ba8335417223ebd06ec83d4c1146093298e9c706c689921d3852e82e4c1dba09dd06d183e8c1aa60b53053b8314c1ca622651c328675415660b0b052d8690418ba0a1b048d846941b660c73062d837cc16b60b4304e88328c34960d5105114854e536a344c9f29c2b7c147e1ec108288d13274a70ca3042982d0a64a70d791e6e4894e19da0c5c9e29cf28c13420b0f064783bdc14020df1194982f8412220d1105c483b9c12ae0e9706cb848c45c220f970596832d475260cc7056383cec1976086706b38ebf275270fcd048e83e7265270e5d07c98d24c1fba34c29a49c28041cba2d1305aa83d54112e08b704cf8357c1ebe123117088337c165a31fd047a4b44e140234e304f38335c141e0ad705fb8383c246231c317088243c196a27e3079d8259c75fa0a6704dd839ec148e08f504e0820d41bc208a11a5649f8e14020fe5072e829ec188e0867047a8ebf455fa09c1041a8359c16ce0cb306f0832ec1d76100f04508209c1b8e0c3d06568ecb269c70a0107f2839741d5209a906d483f9c13ae0bd707278333c1e9e0bf5091882be412fe08ad1708837443de20b35076782c4416b2098f0596832d41cfe0fa507bf835fc19fe0aff077f827fc7d460f3b04e38259c195a3afd047f8319c14ce0fff065d826ec17fe09070523837fc1a7208f5054682dfa7d470a87062382c141a0a08f504b1828c411aa0c6c9e51c3ddc191e3ec3056b83bdc161e272307c983b4c1cae09571c6149c8e19ae0df1151182f8417120e9706cb848c47c460f3b13e182cb45c220f969f11c311c5c220f971311c2cb4196a0ef49511c280413ce0a0f05fb8383c2462131b18e189f0c1e760c4704fa83bd4186a1ab493e1c39741a4e09670d308bdf414ce09bb0523827d41dea083512184c70e165a2e1104874fb0e14020e5d05aa83d54133e0d5f06ef83f7c1fde31fd057a4d30e1da60e571c61c21dc6a3a0cbe9861c3f941eee0c8f07878103c161e0a0f047b82b5c17ee0de7070783bdc1f8a2ebd10a18c50e73fa32a490a1c28041be20fe5072e83e4c2636240305ca83a5411f22afd04338319c14ce0f3b065d826ec1af60b7b06438271c1f8e0d2705d38259c1f760e87055382fec148e0cad1281839646e060c3d041a8278c13ea0af5058282ef415420df9042282e341e8608410449825b425722f0391c48274a6e070df1072e82c4c11320afd078c839b41ada082904b84940e14020e5d07c983c8c18b20f69047482104187a0fb5058983bd41cda35e9059682ccc16452403850083f941cba33fd157e8698419660967080783cec1df6307c99fec28041cba08671a3e8299a6bfb0d29117e497f61b7a0c3c9cfec2aec3c22217c98fec311c148e0f3b04dd8259c14ce3afd8d308ddf255fb0d931dae8bdf245fb0e5d07c983a0c13060d8305c183b4c11a60cbf11be826ba5efb227d072e4ddf61f26099306c98244c1dc609d291bec24fc31ea0b2d04df8792c3125397d84c98244c62fb0b130ef5485f61cba0b3b06dd83cec1776086706538ab741b25227d84c98364c162635cc9a3ec3cec13760d2705fd8c1f61ab213e104ac4fef61636089b075983ecc1836088b0b9d4cef614ba0e3d059e837625b7b094304194d6f6134a0a9104ec4e6f61e7609bb059d82fec31713ebd84a1847725d7b0aed05074daf618ba133b060d8286c1c360ea3055183acc1b660fb3047582c6c15b60aab06f5836ac115a273d820082974172618211f6e82f7413860f53072182f4c1b5a0fad056083f527c7b040104f883c4418920f810710823c2647b09f105c9828cc1d92089c9a1ec100413e2315d062e8306c14360e1b048d83acc1b660fb3063982c2c1ee6090b06f9836241ba209d1046482e44168208f09f6ec2974117a0f3d06d649b7616ea08bd07514ab761dc609e310e648b7612162f5c9e6ec6d9418b92cdd87d98386c316124dd85c982b6c3ab60f6507a9483761682) (ReplayFast.packedGroup 6 0x9c707e383a1c14020df107f28626c195a091d054e835b41f3a0f890738866c410ca0841067b82ba41e0925378500837c41eda0a0f1e63832d476ce3c47043383cec138e0fc70c4d832b4153a0d6d07c4839c41d620840981bcc57413e228d706c482c2c1e16088b054583acc1b660fb3073982dcc15e60e4b072d833cc11360bdb0551877d455ad26d7852e87cd417252ad782008e9cc1ba20b91070083d0411a20f3905cc4a35e4f2e3d5707518a71416b52f578738832641289275784c38361c1e760cbb04338e69a7aaf0401052e82e4c1f3a0c1b050d8246c1d660db30639823ac1ee60deb046d837cc115a0dd105c88230416820c6d05e983cf419c5205785a88e9cc15e616a10c0649e5e13e20ec911cb8e9ca672f0f6d050748e5e08020a5d05c982bcc1de609f305f983acc1b660fb30739823ac16361e350425837ac1076094b07ad822b415460ea30c5d85d0417a60bdd06be82e64619a0cc106364ac5e13e21b6518b68e05c719a0d889a8bc3f0c1545251785a88e9ca722f08ed04874a45e17262e2708b8821641d660869072d88fb415460ea30ec08250c68da0e3317164905e62fa09929c0bc2c2c15160eb307398396c17b60aa313e383a8a77cf08ed07bb4af9e13e20bf104248d09c1a8a0ac5046282d141eda0b0f07bb82b5c45cd2ee7872e83e4c1a4e0967061e8378c13a522e78207837c417ee0c8f07878379c1dee09f705078224c76ce376787c4829c452cd3b6785bd83dec11f60f3b075d82eec10ce0f2707b38c69a52cf0df107c98869c13c60ee3129383cec10ce39a7065d8209c574e178107938229c1d7609bb07bd82d9c178e0f8904e9832b41d3a096c95d3cebf46e360b6704da83aec1ada0dc706564e69e164e0d6718d3c5e0475f921a786f88f11c10ce0c67079d832ec16f609c707e38349c61d23c27129382a9c1f120cad06b685e04123a0a9d06e986dd41f3a090f105283ba4146a0f8305de4949e1cba09c707e38349c195a243106b64b89e1c96094b075983ecc16360adb06ad84742784f0df11c4383e4a684f1b6518b682e4c1f3a281d055183a8c146629db19ed49f1e17260e4b11f6821645b8e0a3313564b71e172639ed07a94971e11da0b769ce3c2fc4540d29c78200829747a8e0f2904548e11c173126c785c98294c12a60df705628d31a798f0dbb14528e7f2698f0a5d1b8c824ac16560f2b075983ecc18e60b1b19968252c16b635ed05ee48d1e1bd6086c9ea3cd91c6d7a0df705628dc6412560b2b075983ecc156625069b23c343c3d820ac50db24a91e1a4e09670bc085d82788f0fe5054983a4c19663c4c9c23c7b5412952847852e8386c12360fb30639836ac16b626dc9dc3c3acc1466142099c3c297417260edd04ee8268c1b460fa306a982d4c1eae0a7704bb828bc1cbe0c3f063f829fc1aba08dd06298394c410e32069c43c2dec12ce2f0318744821e740e26071a8386754156616d507d98252c10b20f9912398f6b26a0f2e6d08ea4941e0802090b04a583bc415e2085907cc833045499260785628223a740f08ed04474a81e1092335a9903c36bc580e088e9e03cee7408012c07945d83514182a0f45066283c7c143e08ed12bd8268473f609f11c328362411160fb305d986f526bf70aed1cfe8900a73f709f107f28224c11c21bd506d0834fc156609b3054182bb41d660db31cfe8da2415e60c1b072d8292c1396240313b4821741d460a19067c827bc1d9208b904b7833641da1257b975d8224c6cf63e7b1add834fa7cf70a8305768c50a6cf70fe51add834fc15060aed1cfe8da2445b6240313b482e5419f209ef17be825bc10ce385d0ec083cec15460abf061189f0c165a0dbe9addc89946376085d08d289db2637709f10764891cc74e52ebb84f88f2ec70ca0d89058583acc6e9a202c9e5dc217418360eb305858e194348128bb9c32823b42faa3f3b84f88e4ec1b120b0b044583acc1f660af3050582ecc6a770dd110798e9ca727709f11d1d8217450da091b0464831cc1be63a729d1dc27c419920ec919b9488ee18360e1b075983ecc15660b0b116e4a0ee3cc20400981dc327413a5203b8562836627fb7270b05514bf6e1fca0fc5054749f6e16d20d690af04af6e4dd208ce99edc2e4c4e160a3307f58d36c73da0eb311f64a76e1b8639ed1a6d4876e183608ad0759823aa6db727c30e8883bd275b70959078c82c6421d522db94c483f9279b708671cde8299a69b70b9307a982b6c13b60eb307d98396c1136135111f683a8c74da346c99adce72c1a8a0c15070a82b141e8a0cc5158d8f46c74b6365b05a78d06a6cb70a8305478d06a74b7321b06f883f941cba0f931acd8318c14c60e6306698235c1aee0b3f044f82bb41d260867079d82dec130e0f890772860ea6b3708ed020082974763609a11a0d822a419520dcf07e783d7415ba0a8f07c782d3c15da08931b4489da46c960d8e984dc39741fba083d04ab8e06a6e370e5d04f189d727637361b062e4ac6e46360b291a0d48c6e54363d1b8676823845c35351b877d82fec1e7609bb04b38299c34c20c92970dc62c46c3704011ff58220473652a1b910d8c86e189e341a910dc297447d60add1a0dc62c411da3fea9c0dc31dc6bf9281b852e8328c10fa0ea29ff5c306c12360eb3063982acc1be61bd5183948fae14ba0b931cf58368c1f4638649cf5c297417263f2b07ae893ac18360a1b048d83acc1b660c73056d820ec16b618bb07a9493ae18ba0b71153583e745cd60aa3072d8256c1ab60f5b0759836cc1f660e73055982c2c1fd6098b06b982fcc113a2a011d394b9ae14ba0e3d049e8e9ae54f20ca29535c2974172629ab0451824f46f560eb305798266c1fb63a7307ce86e34515537ab85c983fac15b60f5307ce820cc113a083b0d86836cc1de63a7294d5cc57465560eb307f582c6c1f3a089d0c0686c343a0d32ab85c982bcc1cb63a7307518210c1f3a28ab87a9823347e9a0eda9f95c29747c560bdd1bc482c6c1e360a9b0759836cc1ce60c1b040d829cc1f3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed106e883f0411a14d41a72081002ea83654137209a102ca836e41062e84cec18360a1b075183acc1b660adb06f5959047dba2b6cb720c876c18b94e4187688c97c13a15641820082e4c18ba133b060d8286c1c360ea3055183acc1b660fb3042182f4c16360aab06f5836ac4e7a0dad072083f52d0830b9337c08317426760a1b0751836cc17a62c4cb7c0c4cec14ba0ea3062e8286c4eda0db3045e83cf4468d4b81852e8317414360db30555837ac175a0fad055e83f52eb03040104f892a041fa20831055b83db41a526180b8c0c2a8c3bea270ab0c0dfa0419ad4181b58083172fd0308e104788282c12160d0b075983ecc18e60b1b06ad82eac25814a81b64090a0481026b010c5850a06141e0f6d248090202d9031231091d82c2c11160a8b075983ecc1ce60e5b044d82f6c1d4667012040c34a4aa020a0f047693c062baa341b0dea8d0f2ce030a5d144e82e4af6037101075156c061ea21816b580c297417260c1b048d83acc18e60b1b056d82d6c1d46289d0551554061eda6501862e8306c56ba0eb305598f01a9203133b15ce5c4064dae0aa2a880ce1b426a16101879d826ec14ce2a46af00c37a41df96e0186d28b6f29c030ab3058d84d44e8016601852e82e4c1836091b0759831cc16360adb126e82d6c1ea60e7d04118adcc17b97401895a89c3aa8030f6918db5900613360e5b070183a8ab0030a5d05c98d7fc1dba0e5304b78b7fc1616088b075983ecc15e60bb30dea897344f3e202c96ffca9fc316135ff9dbf8a7fc18de257e94ffcabfc62ba18310dea8e5fc1566094307598618255ff0f6f167f8250c516a0ea2967fc62c417260c1b048d83acc18e60adb05ad8eafc1ea5377f84af8238473bd3b7f852e895fc16ba0cdd1abf823846765357f9ca5862c24aff38731d3f4e5fe13e20b93153f8217440fe0f530bbe83b244dbd3a7f862e8a9fe18360e1b048d83acc1f660c7305598242c1be61bd514ef481fe5f7e09f09fdfc5f547ebd2fbf878e89b7a6f7f0401052e82e041e520ca905548205c185e088107ae82b74747e3ebf1b5f486fe1eca0cb89f5fc380c11c2235e9b5fca8fc7fbe32be9d5fc39e410460aa2995fc2e4c169e3d5f1a9f83d4c1ba633df07478bf6c15da131b19528f4fc6bf6096305c7833141d4a04049e9fcbf6c15da2e249a9fc208c1b1e2fdb057684c6c654a0b7912ef8c3d45ed20f8e9d1fc27f4407d2a3f87f282e4c14f208f9067c82a8c1d460d8f07478250c24b5203f91ef8ff7e16f208e11d3982a8c1aea0f4d045a4cf7e12f23ebc91efc2a0c169d3ddf865a82cb46db535df85768882a4bbf39c704f84e77e6766095e94efc100413e230731d39837445f660d88936fca81c1b113adf84f882de472762a0706c48c6d4161534df862e8306c736629e4946fc24c4175930df911d862c241bf0d4306514fd7e16f23b9e97afc35e426a2270e93afc2dd41aea0ac1059083e0246bf0b791e594f57e16f20aa296afc27c418920f0c92afc306c44760eb3055984ad242bf0b0b044583acc1f660a0b05d984ad41de1325f852082e4244bf040104f8829741d020fe1020882f74483a0ed0902fc297415be1ec1082882f724f3f33cd04f84ee7e64163f3a95cfc34b4473d339f895a8941a473f0d291b8c89c3c5cda092a92cfc58842b4232a494cfc39744c9e292f06cf824b46c3e0de9058c83c641c320d6f073c8947c1bee0929146783bec17f60f3b04dd8349c14ce0c3d051e8a13c1d66092b1b8c83314423e0dee928fc28041cba09670b7582d9a423f1a6104f18224c1925361f87f2839741f260959077d827ec1bf60bfb079d832ec1d7609bb059d8101c190e098704a38349c12ce0ce707dd8241c1d0e084705a38369c170e0ec705338b5bc1a520b791a7786984505e0d1307898274c187a2ee716174d3be1bde0df7067682384198a3719049582cac1e560eb307d9831cc1566090b06f98d4ea5adf0fe5061483e54152a099506fb82de419da08e11a37837bc13f20cc506228dc641362186505954d1be635e09690449837c41cba0f9304c9825146a360bc904f183b8c1f120c3d04e98252414da0f33061c8248c11b131af8500837c41cba0f93079182674112609930522825146a360e0505e48278c120a0ee307c4830f413a60ac306a4825241ce20a6d0799821041c460dc1020683cb4109a0e349497c37dc12520b791afd837bc198a37191d17c24ac1d660ab3047686f54751d2c2f8632823a4160a0f85042a4a0be1fca0f931a8d83b8c13a609e5042a8281414892bcf8500839741bd20b19078c8386410820c3d06b7828f419d20a35142783acc12560e5b1b8c833141bde09e305de83e0c1d46281b1bc44a33e1ab2276904ac8be3c17520d6f06f482c641e320def073c84184198a37190437824ac1a560eb306d98a13c19960a4306ec4993e14020e5d05bd83dec1e760ebb077d82aec1e4e3adb06ac4a13e14ba0b1b0db086c8417b92f8f872e8356412b218b9047483c643b41238f86e88e9cc11220e5107c04963e1e8a0df69cc7c3f9414ba08f9067c835bc10de0bc3052182f72751f0cc507988dc641de2106505954b23e798e32a50c5c8f36c1df63689079d8344c1e262ee7152349c3e13e229c705b68b43c1312084f13634b43e4b8e364715f38c43c11da0b0e9887c28041fca3be7158b835141c2a0ac5046282d14606e0a0d1d6283c3c15ae0c8f020782fdc1bce09f7077b8243c112639b704f183b8c1eda0a0f1e63832d476ce275712db8219459ee0f3b04338e3dc734e0eb1065d82104104e0e711f3b4b3de1f260967181d8626a71ef0a0107918267419f60e0706138269c10ce0a1d06618e69c19760827193b852447cee0e71042083e4462ba0cf69f3bcae9c1ada178106568229c13760bc6993bc28041be20fe507ca82a541b2a0949157e85e0462ba0f27067b83aec16720939050382ba41c0a08d9042083264148925b79bb3837c2736f25371f5b8ce5a636f09450738821027d6f3cc7065a8ed9c788e0867063383cec1976) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x187f077d82fecd6e309bd308052dc61cb6095b0759836cc3c6a098b2558575c6e06226e8b6b8cd7c45a114d7185c98264432a20f9d203883d4cfce27bb0b4b8d85c414b9497187d5839acc4e15171a8888c572c2e30b3d049e9a1c2fce30b9304298208c19460e5b04ad83acc1b660fab0f1a8262c1cd60ff516af91082c4e30ff53158509c613e20a5d043e839f450360e5b075983b2c1fd6256d214882272d0e3099106d283f64dc0212d30565501c615b60edb0759836cc15e60e5b040d83b44647a0ca2bdd8c2e4c14660f1d06518396c1eb60eb30739823cc17e64340b6d8c2e4c83024531329899cc426760c5d060d8286c1c36091b0759836cc1f660c730559823ac15b60deb06b9837cc1ea6753104568baf4f9614ab1855283a4411620e48b158c29741c7a1bfcbe58c3f9415ee277330c8823e46bf60ef72c5883f0c5a1158b182008243c196a0af5046a87e44175a36cd078e8239419620ae107e08cd32ce630a5d072184cec18ba281b16928306c14360eb306d983eac16360e6b07fa85ff2ea63660104118837aca634ec10c58514c6080209f107e8820c418620901066b82bb41fca0a5d0c5889a3414360e1507a2833141b660e37051b8212c19960deb164783eb419f2093d061b829a41a86099107ec550c6080209f1281883f441862090125c09c0c611da0cd6a818dbd44b78254d135e09334416da277334e8967441c1e0cf7098d977441df60bfb079d826ec12ce0a670d309d882bba30e5d06ac82564558a6dc105b485b3c19fa22daace8d6c0436d569d18200827c43062582118ae8396c12b60f5b0759836cc1ce60d4b058d8332c17e65cd10448825041da20f5105a883d646b7a0d88ae68c51d4331a18faa668d3d0426765820aa68d63449e820b6d13b99c342b1a3315d04d08baf4e1a30e0f0487986444c4540d185c9822744e163a52b7a8d8a441c1e0fe5175e8c30c4ee6619113118243ceb224651047c833e415ee0cf7061183d44194a5e51056d83b6c13b60ddb0759836cc1f660c73072d83dac11360c6b0d09579461f3a0b93068e83d4c12860f631d3551946a0a20b0b044582a2c1d660fb3073982dcc15e608cb0655827ac1cb60fdb044d82f6cd0a20cf730488699ad0a30b9307ce83474c721505187ce827c417260b1d068e83624154a08b13ec882a441c920e8b05c583acc1ce60adb071d98e461ea60f6337005f64619ee1f1713d883144311d7591860d8286c12360eb306d9831cc15660b0b04c5837cc9521619187f2839741f260c47052396c441e7609bb05ca8349c12ce0a671cbe8364a95237f1117b086634718962918476895fa85230ec904dc5f24611560e73068d862c2992309f112ef86f544a2e0d88a248c311c1c8e0f3b05dd82cecfb817091ad888988aa1234aa107ce5824618a21f1713d85fc4613e20c1b048d83acc18e60b0b06f98362416a22f60ad88c3974188e0a47072383cec13760bbb06bd8271c1f8e0d2704b38299c1ff60cad0d308364c1ab209591b81897f2a22304011d62876041a86099133e08396c1a820eb3058d851d28c2309f105c982094184a0a25049282c5c126e084f05278327c10be0c5f052f834b4b9c2701104fe82a0c1b3e0f6d3bb05c046afc20d9f07b69dd841bfa344d054d839cc14e67f60abf0c3f9410ea66e105ca8325411f20cf906b7821bc1a5254e1078a8963c1c3e0a01057684c6c112632a51b448264c45b608670633837dc1e760cbb06628261c154e0def15e7950041cb166e1857684c6c654a35fb2650837bc1c3e258f06fb824a4745e0f14ae70c3f141fc96ce18c58826441a861950aa70c24ac1a560f2b0759836cc18e60b1b066582d6ca54233bd0db05fd861a523c071e59837da9ec30d290e0d5dd8613e24d61048a8345486c20a8907449d684e6c3091b0639837cc8541436184f89940411120c893ac05358613e20b933530827b410ae0db706ce8306c1c36091b075983ecc18e60ab3058d836ac16b60b79052e82a8c780e0d75142386f02d4c309f105c990184184a0a25048b824dc16f20df7049483c5412560b2b075983ecc1566090b06d58a0ec1de263a105785018616f26ba137d057e861a5275a0b7d0c34a418ba79a1048d8649418e60df3215093d02d74309f107849d602e7430db306f582eb2c743275f020050e86080209f107e8820c419e20cd6bad0dfa8410b955a1854182bd2cb430c9d0489839b2f3430f6d20c0566861416090b075983ecc16360adb06ad90702fd4309f1068490a8415e60bf30759839cc1fd60b1b07ad860347fb54aa184f89bd041b1152a187518e63c154542a18200827c41fc2041107685328613e20b930492824dcf14144a18cea86802f143299f059756286286a270eb450c4d44158a3253054d84444256940a1b8c082172fe4309f104e48239416ca0ac9042e8306c12360eb3063982dac14b60b5b05668e0b2c6433f2505c950c861fee09292c9082de48a4279210701994861ec2393aa290cb3741735792185628380ab24318b1060d8286c1d660db30d00837ac51bd7e21843a834a41eda377f07fb5d8861f2636893fe0899228c430b93099d83a8c1546094307e18e672a443094306d282f6284430a0106938329c1e760bbb0623836ec26620cf4a210c26941c917821879d83e1ab0430ea3052183a8c1546094307e18370c68d97fc192c48364abf830a5d05c982f7468da3b87058d59f061d46209d0e2d8396ab78308ed2f605af0615660bb3053983acc1f660e7335a05f7061a4e0ffb36e0c28041cba095913ed83562cb830ab305d9829cc1d660fb307398396c13b60a9b20e0c3a8cce020aa2af60d06049e016ec1ab6093d029d830c1b11268a9faad830401052e83ca411520c4f06e783f3c16ee203b054790b0618ba0c1b050d8386c12360eb306d983ecc18e60b0b041583aac15b60ccb07e5836ac17360df305ad8defade830ec926a053d06aa027540bba0c39741f26098306c182e0c11a65340b5a0c396c13b60a9b0efa54d06197e266d04df50d060802) (ReplayFast.packedGroup 6 0xb6705e383acc1f660e730487832b457da1a61072d8276c15360b2d065a830d4ec120aa307519ec04cb420ec307c182bdc13a60f7906688399421620c8d0746830cc1dc622aca36cc245c126e0c9f2a8c5ab66158a0b45046283fdc13ce0cd706fb83f94bab209fd0bc089c3c164e0cbb06c39b5648e12143505b682acc17660a7335e083acc1f660e73072d8276c153609f707078243cf6020b2d057b82b9411260cb517ab90882bab35a5936acdd5648e124f40baacc100c26a20e99170882c6c1e36089b054d8fef41d660db307d9839cc15e6085b072d89e7c1036088b053989c7481a15a5985b683bdcc4b213510c5a9d162c4b3270f2384850d41c1e6bc11eef8243ae8b31351058d82a6c1d660e730579829cc4e3a2a22b82cd01640801505982009ee6480b30b8105f383b5c109e0d2905bb82b1411da479987b08eb7af73369192f8c824a4db320917049b8327c6e3210d1270057666d1425bc0b6ccc1004c3320d8122cc9c0c48741459985058242c1d660fb3058d82b6c1ab614b0b0ccc100413e27699074083f8408221af4bb4cd1a64ad335bc104769a2828d330401052e829541caa095506aa82c0419020b5d066e95264134a08ed329091282a9330b93047690c84f92228b5078a83a8c15467f2107198250cc4320f52af8cd74641fee4319066b8279c2462731909a882a6c1ce60a73318c5cc663aea1435148b58c66286a1ef0a18cc222ca2021830ae8cc245c126e0c9f0694954666e32092b075982c6c26a22b9eb48cc3454158a0ff7066b8279c1bee4e1909a883a643de14e198eba96282ec33092b059583acc1f660b1b09a89b422d43309f5077a820d4c21152198b5084d42c43309f1056d82f6c1d660e7304f582a2c51be0d88b20cc27c4172609ed042b836dc139e0adf07df82abc1af277e9244457fa6f1120b9d082884d42efd30ac5068755fa613e20fe505c982a641f8a0a833944936a4141a5ce904f68215c1b6e09cf056f83efc1a5a0b792f548367418360e1b048d83acc1f660c7305598242c1be60d2928e49aba4add31bd51d398374441e60aed3f445aba608020fe5067c823e414de0cef0dea88e3ab9d3040104f883f9417260d2d3cb4829e419f208f929b483f8408220a1105448355c142e0e17069490a8415e60ef30759836cc1d960adb0665856eca4420f52a9b4d18441a524d692344823b49f925d28a6b4c297413ba0a770447823b4b0017969bf34834a416f242a106f9831cc123639ad062e5f9a614ba0b792308834a4a4d20d5d046e8ce1c1c060b9b07d98386c740e0c5ca934c100414ba0aed27d49e82414aa0d55079b82c0419020b5d066e97aa48642468930c88d7ec4c460bef046f83cc48c426840a7d4c100414ba0b81076b83d7415ba5ea92344914841c063847376091884e1220acf046f9c4229b530fe52f14829e419f208f92294834b41a520a5d05c99baa48c2270a93c5497aa611da51c8b754c100413e20b9307f08104414220a8906ab8265c142e0e1707688350c15e60ef30759836cc1d960adb0665856ec3e620bd8bc54c29741726461131949c2a61dba09dd06d183e8c14ee0d5d046e8314c1ca60abf1903825bc1a866949070182644c8021e5106cd58ca6b51251c92694974a6f4120f371aff534a608020b8104679a524d9c1452984f882e4c1bda08bf0537838b41a520d4304c885c6c3d815e29bf64830b416f20aed39e49472412524829042b836dc139e0adf3f4487b0418360e1b075983ecc1566090b047684c6c4806081f079886f541de14829a8149cd8431615029a308823b4263624033be49e8249f930ed721605df2608020a5d052a8355417de18b107989ce84143573c9852e82e4c1dba09dd06d183e8c1aa60b5306ab829dc1aba08dd06298394c111e09291abf8b01aa39309e70687837dc8d117ec984f895b241312091705bc93422ad9376892424834a48292514905bc903249292454912d98390c99927a092c6483fda9993040104f8810441c2242a11c0e8b552b1930401052e9e8241caa095518da9ec2281930401052e82e4c17020be7076b83d7415ba0acf04678af6c4b660c1b070d8246c1c860eb307d9831cc15b60b9b05ad83d4c1c063516a2a4c2d7c132e09b728185a5261a8625b2a4a4c237c172e7a08a8a4c28b41c5a0f3ea0a4c297417260edd04ee8368c1f460d57053b8357411ba0c530729836fc157e0a2d044782de4640e25b304518380c64960b9b075983ecc15660b0b04f993242909309f105c9827b41bda09cf07df83afc117e0a2d0576834a41f3a0c1b050d8246c1d660db3063982dac1cd60b5b24c4829bc892209f5077a823541a6a090d06668310c1b86205ea4c4c25e41a861d81140d98ac440bd7e8987a2833141a3e2c8f040f5da2615da0cb52d8883bd28d130ff705bb9c422b5130c6f050b83a3ce211728987768315c176e0dcf05cf83b7c161e092906969522616f26290b244d8ac46f114489874890d02f1130929368485c44173948898694834b472da0f9cb044c2c6c11360a9b075983ecc1ce60af30445829cc4e394709b2e096282f6130b93056d876ecc6414b09857982fcc1d660e73058d82b6c1eb641c0b684c2ecc673d4d09854f91842ea130d29069696424156e62910507564261eda6909bbb093d8468997109843a834b4f4116109872e82ad41d6a0c3d3b0484c441a4d7609850083974186a083509d05e82615060d292a1882834db620b6d12799f7c4e06208ed07f282e4c5a4a090f065a98644263655a139789efc411f20cf9057b833dc1322517126b89a5c432a208531bc4909c41f397bf1920195bc41ab20ef7067b82ea49ae20f6334385f7c61a860c4307219f3c46f120fbd047683f9419ee6191098d833e4ade20af506da841844a3e0d590d3082fec23d67620ab78dcbc41ab26dc106b482da41a4e7821049a5cbc61cba0efb05fd9adc44c917cf187f283974d6025d711c8b9c0c4b7820cf7065a9864426360cf9057a83e7448065fc1077b83ef496e20aa305e182bdc558a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x933078e912241b117015940d99222a02b576527f29bf94c6ca08e133b25bf961ec20cd6a7f2ddd9415320f610670850d415660bb3053983acc1f660e730725824ac10b60e5b04ed82a6c15ae0b933cf282d4cf37179e589a882a8c1d460ec3058797b941b3e371906a2901e2bdcb0fe5072e83e4c5d7a45392c9c84744141e407906a282f1419ee090f077b8383ca4720cb513118311c1e7609c707e38349c1d4e096706569968413a60dd305a1828f418d20c3d06cc82c4cbc017765a3b298d92aecb08b72cb259d9619ae47659e03829cc1ce60a9b22d28ce1c14ea15d4b1b2dd594f2ca0977061f834fcebf20daebab2c2f44116e0ab73afc83f5af2cb69652cb2c2a7cfa096965a8b282cdcc5220ad6a8b2d0594173e7c24a0b2c3f94b7720fc52bf4838fcb109766584f8836dc1f6e09df05df821fc1c120b090f608306c1d660ab305858f01c286a18412bf482abaa8cb09f107f297a941dda0857052b836dc1f6e09cf05e783e7c15be09df05df83efc10fe0e09058487b0418360e1b048d83acc1f660c73055982c2c1636090b06f98bd7c155e0fc52cd28343a8b4b344d07b696412b34b6ae928d28d134e34b0ced2c8254696308257e912cf823b4add15ea5820095c9415020e8105f082b9c1fce0d17044b8315c1cae0d5705ab90a8415e609f305f983acc1f660e73058d836ac1eb65f25054b83f94de4a0aed060b83f14afd2259f127957c96689a12c0b792c4d4462da0ac504f355c9614ba0b93271283b7413ba0b53053b8357411ba33873a928223c4bbe0ac504768fceaea4b088f37128380c13360b9b07cd83acc1f660c73055982c2c13e60d0b04768a77adc4b0ced10e95389608026a2505c082ca41dae0dd704279a7e2d44b4425049b82cdc193e0b9f2e129f0969a120b2eae12cbd7c16360eb304958dc64158a0df6a212c100413e25bc506c082f441dce09d7069b822dc176e0877073b824041fe20fe53de29e2141fad7bc5a43c8802ab78b72c521629f7141fca0fc52a449471411ed7dc5ae829a314da0a750539829ca24a38a59c5063b95112b38b49c52a4483c3a938b5605047699212a38b2f5f229c89c3cb2720b1b078d87bc408060eb306d98306c10b60e5b040d903441f3972c584f882fc4f18a42c5862a8325c196e0d4f074f83b7c17be083f358295812f18b5d0524629a316a9120c8ea462dd414e60a6d0537a282db4d7f20aed2a825bd168e8a0d4531c292c14ed0a6b84a3a2d2c14ed0a5c452b2283abc5ebe270f05fe82c6c1e36089b064d827f4b9f20eb306d983ecc18e608ed0579827ac183609ab044582d2c10d60bcb07759ce14118a3c52ab22dd114d48a083713878fd74b9f16a45a1c29301411da648517af89c3c17fa4444ae22c2a64e51254453a22c31dcbd095445aa4482b5cc9094445858d83c6c11360c9b04fe823141d660db307d9831cc15e609eb060d826ac11160b4b043582f2c1dd63c52b5c2dcc14da0a7385b94482b5c8709638584768e4ea870b0fe52f429581416da08ed214283f1411ee2f5f0db282c6c11361ef1075983ecc16e60af3044594242bd0b0e5d07c983a0cd5097685a29c8ea746d9a6885258490c1481096a85849f9dd0440ae593904fe8d7f2850b6485054c86d944e1e09fd05078e3cc80f16485ba849c42411ed788587e296216e2127508b442c2bcc1be60eb30639878d45d99408587218a06c6d9a3789057983bcc1d660db324b851c16d60a0d2d069495812d60b08ed07fb52c161eda6bf8b982c3154116e0d293e8250c16dae226e8be82d5224081d5d05aa448379ada0b548905fb53416081e6904ba82d52241eed5505875b91412ca0b21532c8251416127e0b3f37025641610ea7760b482c323c15ae0f0f058796fe2c20b0baf04d7820dc1d5e5c04b702c38fcac094e05843a8280ceec15605820082974b7f25c05052a8355416020c810457835e41fee0ac5319c57016d7f20b792602d0014d00a0caf2e7c8a71c8a72137527a05a0161fca407906a282f141b8a56f8a002c2684f7f20caf3bfc96f0411ed77f984fe823dc6bbe0d45186f5efe6b9f2270eadfcc2de497f16bf9843a9a42297f30fe507e29b7e4150675f9195282bb426356df9ba849f88412bd75f9843a95fa2abf3040105c082ca41dae0dd734fcc313c129e0dcf07e7987e64b8e6ef9054790b0416ed6ef9869682ddc158a4798ab7cd33e41a1e08f70447837dc19ae0ff704f3835e41a5a4539367c973e638361350b67cdcc649e814cf984f882e4cc1f2577904f68215c1b6e0adf07df82abc1af25fe8b07cc245c126e0c9f062f82cbc1af276191b8c55de613e20a5d05c9905e41dba0ba304318355c14ee0daf078f8287c1af20d2d12ef995e4ca420d88b2bcc10041e16088b10af836cc1f660d31061582ecc6f49417982009a9e41d020c1706bc834b4e6c2085d3f5082ff40806225eb53cc2de408020d2d3a3c83cdc16020c810457994841ec234deba3cc100413e23fbf048083fc41fae43a1243cd1664e5720a0b290c9668280f3641931dc822bc151e0c1707eb82cbcf7720929047b5eee61a5a5bb9b9dc823dc11da3fbeb9dcc2454c52208f6b1dcc297417260d7930dc83b7413ba0b5306ab829dc1a5a79b9a8dc8981c111e08ed12af862c2a37309290447586e61a5a5059382c834a4080209f1356c91b64b1720d810784824041fe254b9395cc335c1ec2200b07058242c1b660fb307b9827cc565954b9a25c862c419ad44b9860d94864d60158b9820095ce41d0242a10579837cc1d660c73058d8246c26a239ad2fd055ce608020a5d219c829541aaa0b01064083fdc11da6339b2909648286735699175e964e48a720cf704878383ca4724938a29cd1c24c1121350ac9ccb844d78258a0a49cc39741f260b2d065a9a864188e0a47079d826ec138e0fc706938259c14ce0cad0d308a91ccb422416a91cc3f941f2609fd07818240c2f02270f23848349c164e0f270453850d41c1e0f3b065d83aec13760ab305d9829ccd7820c47047382b1c104e) (ReplayFast.packedGroup 4 0xc5506a783a7cd60a6954b16ac23b4ea0a40d505f082b9c112e0c5705ab82a5c16f24495386a8305cc8aa75f8b86ac2a64892a645534025035613e27e55054c835e4e60a69553aaa8242419ae0ac521d08282c12160eb307d983fac16360adb070d8356c26a240a0baaad1254bb320de7064782b5c161e4c04b4aad1254192e0f37065b83b7c107e5604bf2ad1254f4aa0c55064b832dc1dbe083f2dfc822baf4ab0b7939829e154a4aa0ee72e82549561fca4495222a9515417a20bb7073b83f14f4115455b14893412c8ab09a12a32511561fae6104bc2ac3a5c156e5504b42ac21d48b2a0f6d2bca93e54cb2a08f7045782a3cca094f9585948353cd7f1579586bc94e5416520fe704eb8293c1a9e5d9907bb54e56fc424495270282f9c1dae0dd704278253cab2b0dcf30fc5965615324994a2cac273c15be3e5338d28343a932b7a952e4a82974892a5295062a837741e2e0c97079b832dc1dbe083f23825ea56122e0b37054f82e7c16f24610a94ac1004f92a0a8134845f256abf26908ae4ac33b413ce0b7707fb837dc16f27508a24ac39741f26098305c182b4c1cae087707e78217c17be0bbf053f834b416f20d29258283f941e1e5bc104fe96f142ebe1bd504d0826bc61360ab304d982ecc1f8a0eb306d983ecc860a0af305358396c19e609cb069d8222c1696086b04ed83fd4e02a09f107f282974172608a306a18390c18860e6f05ac83d4c6f120cf9073e831f4437e0eef0a6982c7c1aca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d35ac9a8225c129e0a9f04ef834b4e6095935852e82e4c892a4635076e8277413460d5306ab82de41a520d2d2a3282684a029463585bc834b41a5243d53a1a81004892a0b8105f383b5c1bae084f04e795652e86b546504d0920d41e2e0f37064f82b7c85894835b5ea900d4cfaa6ed52a32500d6892a0b5704f382a5ca8ca75f907b08305acfab7bd5052f90752f7ab6dd5073b98f52d7ab0bd1057382cdc1f6e7ed4b1eac34a4fba943d584969a152fbab6a2504d090752dbab449506969cc14d44a56d504d08323c9fc959d5859483f9c13ae0a4f06a7834b4ea0941d5a24a97b52fdab56d5056b57b56a02a6a24b76ac215c139e0adf3b3255b56f5aa6ad5368298b52f5ab6855074f9b412d5ab) (ReplayFast.packedGroup 1 0x34a41a5a473504128345c1a6e0c4f074f83e7cda094735b59a82f3c1a5259d4b59ad34d417c20ee7040b82c5c192e0a570694834b4ba09)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 76 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 76 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 76 ||| pos 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b76 : f 76 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 86, 92, 97, 106, 113, 120, 128, 144, 152, 212, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 76 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 152 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h85, h86, h92, h97, h106, h113, h120, h128, h144, h152, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R2.H2 := by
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
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b72 b76 b106 b107 b124


namespace Packed34Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe07fe81ff437f817fb01fe0efe837f40bf833fb832e027f403fa0f38053987bf03bf40df835fbc3fb015fa02fd0e7e067ec09f831fa19590f2c012ce045808fd007e86e60766601981dad06d6004cf872b012b41e3207180b1982cb07464065a1d2c0d19c0a58125a1a2d008c0f0cc3858005a0a181c19e19cc181900e6800601fa60acc0ebd0e6682fa0133701f40ef4837a40bd00e9b06a600f487ba03ba7e06e81ae902a682ba00ba61ce8194d0674813a063a7047400a6803a43c983ed3072607b481da06da7865a0193412d201681e69839a019a414d202681c69c3498149a024d06260634c08d030d208680069f0fd407d481ea437503efb05d401d4861343b50109b87e303e341b52078c05a9866a02e3413500353c07183b1a1ea903540554c0550131a1ca906540254e18a808a900c681a303ca607281b2901460646fe0b2803290c46874a034a6088c05290c94824a078a707140314868a41618061b05140e86808a03437870a030a408521828082987f203f240f921bc80bc9c07903b92190d06e407bec0b90121a19c809c9f00e40f6483b241c180d930d640564818340590399381320632401920b480349875202fd41a900a93c129002920e4903240d24c14901f12077d0cba00bae1a740a75013a831d01a260a881c8906440244fc01103e120f0903840d84c161006121d0906840284e0db405b50c848242004261e080e0903040d04f05040dbe808243810096b0c5a0404800241fe00fe382fc02df43a6a03f01df1817c014d4326833e3e093409f1009a868d00df602341ef1077881bc06bc705780178873c419e009e30c7803b886dc00dc7815c065c412e201701e71839c019c403a83dab869c029c404e21c700c71801c03ec407601b63fc0b603eaa0f550cd80ebec3d601d6206b1055801aae1d540d550158872c012c618b008b100580f98f0f2a0e2a86cc418a8166301980c2a821541a600a638765036543a7a09300131878c038c434600463e1c301e950618810c03a5606941a95064a8225060c704180d8a87f440a28322b07e803e882f4008578774060541ba20814001587f9067441da21ad019e5c03c835ca1cd104680fa8c1ea00ea21b500351f8754035440aa219500951805401d9416ca1e500651c14a004a21c5106280228c30a000a21f900f91e1b9006650d3282990099606901a910632835f0324707d2024880e941e203623058804d2806901447c0d4812221aa505520708c0c2034220a1101080408e0f24072503f086c9077860524012500f00f70f0f12057087384344819c3027005128238003870fb007b082d84378806c30eb006b0815806587f04b001e2807141d88158b009e0662813141cc00cc386980298404c21c6018c5823107e841f403743c174007421da106d002d0c328803421ea107500d50e0aa002a1032280910328604a008a100500f90f83c8016143642032019218248004843c420e200621c3440030a0a2102be0f42c3840184218200e85e1fc00fc103e086f002f0603c01dc102e0865f02a170f60076081b043580187b0c420260863000307e0f4007410da0825f074160d4005410ca08250005070f200282819040208048307020d02871003107811006104108200401f8183e001e04370203801d81c00081b020ff902c005fcc03003d020e800681f0d40054080a04390033f3017c02408620419f009f38220002043e0200f80f01835e01c040af03603c32f01602030104bc0e80c1a000a0207b81901c140004021bb90e000600c08003b7208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66b05b5813ac0bd60feb02358176c0b8e04a7038d816dc0c360f9707f38156c1fda0bf102f8869c40e8204b1034883da40cc204c302ee81a0c0ae612848daac1af41ef9135585ab819ac3f911555823e8126232ab0401092a82f0a3cab040b02d1816ca34ab05bd037e449560de60ba502ee8164c1ec2062c8fcac60a40c151795830083e3c0c9e0577037b8133c09ee19e48f4ac2f0c08661e15028544a560c6613148e4ac2d5c0dae066b02f58176c1fce111102e144c560aa6050a8e8ac1b9c16ae04c3032e8102a3c2b0ba30355458560d8a05a48d0ac3d2c16f60bfb021b81b14085604f302d245f96098a0745030287b023bcb1871030b4579629ca1d648cf2c72440a8111e582a0819e4094516e58da08131235cb050d07b2813941fbd14e587a581b9c1fce066b02f5810dc0dae18988eb2c100427120fb1026181574394a0437029b812dc0cd604eb07f582e6c084e0f6b031d811042092071d02e083fc23d4b0bc302538185c205204dc8e52c15a41e9604c302e181a0c0b06055d021581ccc08160b5707ab819ac16d605db0313816dc1fd2051d07da87f16177a06aa8be2c5e840e391bc585e18114c0aa60723030b81c5c0cd604eb037382d5c0a6e10c507f987212218b10d907a547d1608020ff1024c810a4098206908aa2c2f0c0b8e04a7030b83fb40e46051302ee471161e9604c302c181974093a0427031381c9c0cd60b6b02f58176c086e0b9707db84a162452042a8e42c2f0c0aa60723030b819ac084e05c305d6864123a0b066b0213864160986065d028e478160ad20f4b02ed810dc085604c302c1819741fd2051d038c81c9c0d5615f982f583eda33f3061307d5447e60e1a04988f7cc15a41e9605db02538185c086e1c79020583d5c16d6073b031386d64085604c302e181a740b060fe907da85e8238f30bc307a58168c0e66072302158144c0d060bdc8edcc171c094e061707f6860a23d73040102b482f0c1e9606e702f382f9c1fce066b05b5813ac0bd6046b02ed8171c094e0617021b816dc1f2e065b036b83fb417e2182903a0815cc1ee60ff302208134c0856066105d181b740b060fe9038c81aaa31b3041102204436608160733021586d660d0604c289acc2f0c0ae60ff3039183e8c0d391e5982b482f0c0b06065d07f483f6c09d607170fccc1c8c2f330fa3028e46e660ad20f4b026181a0c0b060fe902ed818ec0cd60feb05ab812dc3133040b084cc1ccc08551f1983a084da40de6057307b983fcc0e460fa305d18118c098605830d74815a41e960fe90258810ec0c7605eb07f583dec096e05c5021582ed40c491ae982b483d2c0a32071907be81aac0d7a042b0c8883e9a26d30bc302058168c0e4605cd0289854a42b5206a705b582f6c0c6e04c302b483d2c0d060583035e85ca22b53056907a58177417ba0fed03418160c1f8e06bd02f5810ec0e6e172987f4810ac0a32072b07be454a6174e0fa705b5813ac0d4e0bc70870448a60ad20fe907da8492230531d8905e1440a60a2607228fe4c10040ad20bc307a5811ac0bb605c70253810dc08820fed0b44819840dba0f5702ee81a0c0b060b6b02b9810ac1fd205b7039183ed42c930433034581aaa24930bc307f981aac174604d28824c10040ad20fb10338878c227130f5d0261476260bba040b02898168c0e451e8985cd817c22d130bc307a58182c0a16057307b984bc221130b690286810e40d3206688984c11ac1ed60beb0335813ac1fd60b57029b8125c27c11c098200811ac086e044109f082e8429e11bf1825a8126227e30583034183fa40856063b07f5812da2de30b73027984bc60e4604330215453c60be205d707f58156a3ee3056907a58176c086e175107f4455c608020fe10288811023ce3194102a0459c628e21a7182008184417c204408a38c11ac30e3066b03738170a3f630fd9021c81062376304eb05f38170a3b630601033b811bc16de054102de817240d5a06fc8e58c1b9c0cd606170fb0850c23e6304eb036d45cc60dce0fe70998c19ac0bd60617021b81b5c27c11e3187f481b4408811a31830083e440b2205408a18c2f0c17ce0fe70275817ac0af606d70968477461786045b02ad813ac1fd6057b02eb84b46088a064502858182c0d260b63039145d461706042a8da8c156c30a113518200815a40c2e0717024b819ac09d60feb05cd83f6c17d6185185f883fc40ba20fd10d3046e460dce0fe70335817ac0c2e0437036b87d8427c11a9183018170a25230fcd02a0472460b7204c48a48c19ac17360ff08848c2f0c1e960b73027984c460e46042b038b8644609d605368888c15a409b206d907f4468460bb60fdb031d819ac09d60feb05ab81c5c096e13e185e183d2c0a16060b0299812cc2dc307230339810aa25c3040302e1473860b3204188a70c130c0b060fe88870c3fb40bb91f6185e18194c35411b6185b58189a26c306e702f3819ac16d605c703138107409391a6187f482ec408811c61824181bf228c306e70b1083f9a20c305eb07f347e8609d60be68bd0c3ef409311ba1823481b840d1e0577028746686092e0feb05f547a8617120f890c8046a8616a607228950c2da408d2066907a48162408311f21833582d5a2e430bc90281811a226430fc305f98128c17a604ef02bb83fba2c43066b02f58185c0dae11408a10c11e41f7210218251812140a8117c183238142c0bd606d68ee0c16340bd606468ce0c58040ddd11c185ab8142a3d83060107e1816e4177205410251863061fee040f02f747d060e46174183358185a36830577026744d0616d60f568ea0c13bc0aee068e8ca0c2d24083111418dc082f0a3c8304850251459061f8605d303698128a3883060b0a20c2f0c08da0fad05a685e06092607228dc0c182c0a160573031981c8a3303040503a2446060ad20f4b03818130a35030bc3039181a4c1f0a0445036a812e23e03056907a582f2c1f960fe88e80c10f40d66050a8c80c1504083204f70b00c1bdc0c9d1a018200815a408d605db022083efc1fd1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f90206475ee3b56049c8abdc518424c5197b8cc085f9222f706df080584eac17fe18ba893dc55c417e11c7b838486fc228f70b690286866ec083205c9020281ab41ee20fd90dd0466ee16d2050d0c0685f94083206cf07ec8132427b918bb820083d2c2336118102618170c0d0605830fad82d4c3db6071f022f812fc0d020f810c498109c0e4e066b02f5810dc340206bb07db8490c08551edb8fb08642c0c2e1963033582e1c36260b5f0dde47d6e1786185b0acd86c4c1f0e064705b5817ac0c4e06d7020587a8c0ae60fa30cee4616e1786042302918624c09a6062705b582e5a2b370b5f02cf8498a23370bc307a581b9c0bce0be707f38105c0cd60b6b0275817ac1fd60f5b02ed816ec08f60407024383f5c086e062702db8186c0cb606d702a38658c3126040b0d89860ac0de60f7302b982d4c1f46051d05f682d740cba042b0f4a81c341f6a06b50b35810043dda0bf102c081a422cd7040102b4814040e020bf907f481b9416b2064b05ca815222757068d0ad5476ae36c20f568ad5c16fc08fe056905e183d2c2c560be9034f8658c084e062703938642c0cd60b6b02f582e8c086e0f5707db8742a2c570bff0a65860ac23020b5f0931460ae178606e707f3819ac0bd60617036b8502a2b970f4b05ab83d5c0cd60b6b021b816dc0d56042a8a65c10040ad20bc305a983e8c17461b8b0204818240bd20f7d02338199c0ace066b05b5813ac086e05e707ab8149c27451b8b8f45814740c4e0b6b02f38460434791e8b87a582fb43a2a1bbd03358179c1fce043705b5817ac0b6e06d70e85c1aac2a1717bd02054642e178604270313819ac16d6061707ab8502e0e46057302054402e0802056905e183d2c0a160b5707ab8135c0dae05d7033582dac09d605eb07f5811ac0bb6048702d38185c1fae043705ad81cec0c4e0667034b81a1c0c8e0fe702ad84604098605c303418160c32c618e30e898624c30a6048d034685f4c0a6a0f9f035f813a408820723035e83d340c96051d02ae868cc1efa0f6307f281a223467040105c582fc408c2157107d08115417a917d385e185b4c0d3a0f4d07de81c8c0932055f0f8045b4e0802056905e183d2c24a61d530204818240abe0f7d0bbe810aa3aa7056905e183d2c32460fe903858122c2e99125385e183d34392607228c29c6c4c34c6040102b482f0c1e961c9302158498c0e460409030483d340d160f7c8e49c157c08621f008c49c10041786064d02a68147236270569090983d2a3a27040102b483d2c0e0206810bf18504c24270435031a816322827056907f4814c4099a069c8bf1c10040ad2068d0b7183fa40a620499029081a722dc70bc3035f81c8c0d9a0bd1034e4638e17860623029184d8c0b7e1d7c89b1c3d2c0b960b5f0c914658e0802056902a883d4409391a638a21817c224c705c30c9181b7c3779186385f98150c095e0faf025e81bb227470f4b026181a0c085607330f51c6414081516a3823782dbc0b7a05fc8e51c18040a821db10356815dc095e04ec8d91c1aac177a051c8e91c14341eca15dc8c91c1004178613030ca187f0c20060639029c8120417021e428fe1c1a342a8604c3034183d2c2186066b021b810ac0e66050b07ab82dac0e7605b70e214430e0a76042705ab8182c0862065d0be24550e29c205688ca1c176c280618428f21c15a4170a1bfd0ac14490e1f6a1c438fbe81aaa2887055d024e4610e1e9605db031d819ac1fd60b57025b87ef22b071b5907a5810ac086e066b020d82e6c16ae060b026183d7408061a91034882fc226070f4b033d815ec0cd604eb021b8135c0c16050b07b9842622807066b039984702200705690dac875f437fb073302858130c16ae0f5702c1819ac16d605db0313816dc1fd20fb50dbe81aaa3efb04310aaa45df60d1607228dbec2ef40862069c8ebec3d2c2cfa042b08a087c84086d167d87a58185c0e2e066b027582d5c0a6e1fbd830585ef61ee6042a8ddec15a41e961bc50d1e87d840ca60617038b819ac09d60427035b814dc345a0f7307f98170c085604c30e8a864143cb2049d038c87f12347b0bc30e6e83dcc0ae60ff30cee83e8c17461d050b1644f7617ee0b8f0234457761ff207448ceec2f0c0e4604d3030b819ac0b2d12dd83218106239bb04c30341868b436b910dd82bb811bc16de1a548daec75740cd6105c8eaec3d2c16ae040b0399810ac0c6e04c305b581a9c3f9a055d0cda441760ad205db021b8130c394a05830f7c810c41fd1119d8200815a4178606e702f383f9c29ca066b05b5817ac0d06046b02ed8129c0c2e0437023b81cec0cb606d702058168c38f2072307d8819c420920613022083fa41fe20fab0260847e23ddb040102b482f0c1e960f7302b983fcc395a06e702f383f9c0cd60b6b02f5811ac0bb605bb030b810dc0c4e05b7032d81b5c0e46042b09ac82f44209204310f4a8110417e20fe90f2c81c341f420b588e56c2f0c2a5a072307d182e8c2c5a066b021382d5c3f69152d830b819ac271219b50261458b63c0a1c448d16c185c0e2e066b027582d5c0a6e10c48fe6c57943f2917cd8fb082f7a379b04ad025144f36369a1a0c8ee6c1b443e8915cd8fb0848340c2e0717024b819ac09d60feb05cd83f6c17d6140c8fa6c7ae40be1174d828c83df2369b056905e183d2c0c2e0517038b8125c0cd60b6b027583fac08360b9b029d81b9c0b2e045705ab81a9c1fb60bc705f58102c1fda05a302d9812ac09a604c302e18144c0b0605dd07f483ec420921f448c86c154c08a607228f06c10dc316a1db88d06c2d5c2ae9120d8fb0866842ae1140d8b7a82fc2301b0fc307c78193c2f2a0577037b8133c0dde04c503a282ee43c8116f5882483fc235eb06f3030582d5c0cd60b7b05fd8131c0b8e04a7036283fb432a91575828d82e6c09f60b47023381b9c0d6e040105e182fc43e3205f08fdac2f0c3a2a040b028e815cc1f4607228cdac2e6c084e06e702f8810c43732057307f987962316b040102b483d2c16ae0f57026b81b5c0bae) (ReplayFast.packedGroup 6 0x170e94b0c3e3c083e38010b514f986394e16409730c3d542dad36618bb3818024cc3117702004e9860ad23fa107f48176c1fb6066b027582e6c09b60f6b07f88e70475813fa182b48f6840d861be707f383e640bd6065b1d604f6860ad20459032c8bb024b433bc103054e68616fe0f7f0a308b28243430bb902dc840825d430bc307a581b2c0dea0683088387dbc0b4619dc9650c498c16fd34a187a58ef040b560b67119084d5c0cd618d69790c15cc26ae23209390c1b9c0d7a066b02d34cc860baa0bde9190c3d2c08560437029b819ac09d60b57038b87d8431ae050b0d0b87f9a4c43043107f8812641f360b6b039d4f0863522060314104d0861786040b02098142a504306e707f3819ac0bd6046b032d869c471813bc187a5816ac1f0533c1820083fc4758206d102b0811024b832ac102e14e70608020529039481584221d3ec182d18102a5d833ac1029487cc408b53ac1829e82fc2558306e707f3819ac0bd6046b032d8e3024983187102ed4e30617e20ff10c238633a41830f9905d88443c0c513741820581b2c0b653b4182868167c0bbe04df05af819fc1ebe0b9f05df82dfc0afe053f088881644346234010a5b86cdc0cee0b77027b817dc09a20f7f093d84d440aee0f77037b82fdc0a5a05b1021f81a3c169e04af05d783dbc0c9e056f023a82db459021d0702de81674650206fd05d48110c384d328185b48132409521ce09640c3f74090604c29240c3ecc17c53881833f8137c173e2f009040c1cf40a5a06ec9780c3d7c0b3e0b5f037f82efc16fe057f029f84444680226010e8386cdc1f1e0f7f02bb814b4095e06ec9300c7a7c171e0bf7035781bb4366e052d07bf4d0060e7a17369200ca00409bd3801896e818aa5003050d0fff83f5417bd1fff82cf8177c3efd1bff829f810fc0a1a04e50c0681ae424fe04c5026781b3c0aee0bf7033b82e3c393d1f7f8c57819fc17b2197f05ef819440afd197f828684afc089a0fff07af849fe0c020fc305ef817fc173e06ff05df814fc3a0e0f8f0327815dc0dee04cf027b81bbc363d12bf830082f0c1f860bdf02ff83ffc1ebe0b9f037f82efc16fe057f029f8729c3d3e068f02c782e3c0aee0f7705fb819dc091e060f036781abc370e063f092f8128c0d460bcd023c867740bda04ed02a28104c0e7a04e107bf815040ae20f8902d08551409a2066b0f444497e0c020b690256813b40dda0fcd039e815043b6205c9024286e841eb206f08f4fc11a40cd204c902e48709a393f060105b4811a40cd20f8905c4879c2363f04c50a1081d123a3f06e702f3819ac16d60b7b021b811dc0b6e1c6f02e24507e0ad20bc307a581cd436de072302098102c0966042b0fb7812341fea06f507f4817940e12041507e2812623edf0bc30209867e236df0bc302d18118c0c49156f825981aaa32df05b507e8810923cdf0bc30391816cc0826040a8e37c2f0c1e9615af0205812cc0b46042b039182fd433f115af85e183d2c1fe60413027981c8c08560ba305da81aaa315f057f02818137a3e5f05c30e4a81b9c0bce0be702858182c0cd60b6b02758169c0c2e043707a38199c0d8e06bd0be7c100417860f4b0a208623c0e460673021581ccc0e56067d02be814840b9918cf8200815a40da205190220815840c511d4f82b483d2c0b56065907c14793e080205690bfb8170c0dce05e705f383f9c0cd60b6b0275817ac0bb6071b036d8196c1fd20ff105f883e6409620bc103144623e178605630331819f22e1f046d02b18142a261f0f4b021b8685417ea042a8887c2f0408811e0f837382f9c1fce066b0275817ac0c2e06c7036b871022fef040102b484d4421ee13e1021b814dc096e066b027583fac17360f6b031d8614221ef040102b482d5c0bae066b07f5811ac0bb61b5088bbc1c4431b11e778200815a416ae05d7033583fac08d605db02ad876da2f6f0633039985b82276f1d7b0285476de1fe212b705f8466de080205690906849ec1fe212b78c83810c434c114b7823f85f340c2e120d0a4845cde1efe1b37827f811fc0b7e15cc8a9bc110c0831193785ab8135c0cd604eb0235815ec0c8a14e70222460de0c02050d07c6811343a0e0f8f0327815dc0dee0fcf027b86b5a2daf0f7502c646b5e0a8206b102524735e0a5a073d07b64635e1786067b05ab811140d26060a89abc2f0c1e960433025581c8c0c2e0517038b8125c0cd60b6b027583fac0a76067b05c38161c1fb60beb03228111422221de702c646a5e0bce194707f34725e0b861c9502f38142c16d6065702d946c5e3ace0568898bc13540e7d1d1783738785c3961191785cd85d043ba11e178335811ac2ae11a1785e182d8c086606450fd3819ac0cf51fe785e184c441e951be782948411c0d851de78200815a40986055907f486dec0882062107e08126229cf040107f882fc41f8210268bb3c11a4254206c902a04759e0ab20f828ab3c1004178606390e588130a2ccf050d021f818fc16ca0f4f07e7813e409491fa785e183d2c0c2e0437021586c4c3f0e044705b1813ac0af606448953c16f417f91ca7830082da409de06ef02f7815dc0dee040f03478193c1fee11278334811a4099205c90c1381062384f06010f5082da2304f058902a04409e16c204408fe3c176c17b6066b05b581b9c1ece0f8302614471e1fce04c28f63c10040ad2190705f881964176204c3022081b9c0cd6046a8da3c2fc4268f065902614751e08020721025c4651e16d605eb032b81b5c0b66050a8923c19ac0bb51c478333815f2288f190d05e14611e0b8610478fd081b6a3f0f1b130fb085f02370f0601028683f0c1eca04c503a281814080a11e48d43c180408a20b9102a04521e0cee04f702bb81bdc0d1e064f0b908741e16d21fb102864641e17a20ff08883c681c1e951e0787aa81cd40b191a07837383f9c0cd605eb021b81b5c2a151ffb88bd81b7c08fe0bff0d7d82f0c0a1612950c7d8114c3e811afb836b817ac1fce12e08a7dc4184098518fb821381b9c3d460bad02e146dee0bf2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16410ce08741a69f3040312cc493e60a1a183707ec815e463e120f982b4890e41fd12f798200815a40aa20b5102f84ade62ae23c6899bcc3d2c0bb6063b033583fac170e04b70f0381bd4085521798300813bc0bde05770207812bc1fee129107b6489e60b6a04989e3cc15a448f20f69135c491e62af606b30e808966416ae0f5716dc8130a6f73050b02998142c0c1604b307b9815cc3fcd2db9833582dac3ee205c70313816dc176a041d0d914bae60a1a0fd51f3049ae60ad21a110e8081acc1fd20b570398819ac602213b69c5cc180c787128b9823583dac17d6066b027583fac5071273982778ece60b9e2b39830083f0c0e8a21a102624b4e60a360b9b12ec494e608d60f6b05f5819ac09d60feb05ab814dc092e3a3982858fa640c15323985c384cc40c8d3c3992cc8e662587306e709238bfa24873065912ec4e0e67e3221d8941cc2d5c0a6e04970b444ff66099e06cf02bb82fdc0cee0f8f05c78dd8247b3040102f883fc417420b7092eccc364080139d9820083e84678131d987aa8179243b32ed9146c8b1625db328d902e1872540dce05e70285819ac16d6043703338ed64311e1c96946cc9c840b8530d982f889da417e13f5982008110409820bc107f84ed6608020f4b02e1872540dce05e705f38142c0c16066b05b5813ac0866072b030b83d1c0cce06c70be7819f4098205cc962cc3d2c5f3205c30e4a8179c0a160b6b03958711a5f331c9505e18142c0b8605e70d4b82dac0ac6066313b04d66616be219892cccaa640b8539998a388f08434e21e4e90ccc2f646d313e9985e185edc1e9536999f8c815fa4d33331902854ea660ae21af4954cc2f0c1e9606e707f3819ac0bd60617021b81b5c0a1617b703054fc66080605c303738783c0cd6046b13304cc667892060a918cc2ed42add3d1985e183d2c0dce0fe70335817ac0c2e0437098781b5c0856071302798fb040e45321987c38191c16d605eb02db81b5c3d2a3268940cc1bb421ba04ae900cc93040b862fe9837382f9c1fce066b0275817ac08d606db032d869c473d125e98b3889ba273d3040102b48e30475820ff1106083fa26dd306b3020549ba60aca29689d74c19943ec23c689974c15a40a32049c9e74c193c301a06f703778590271d304cf027b81bbc2c821b869fb4c1804290e3b690b9049da60e8204b09db4c2f24171e0bf7036781d14098a050503828f9a40a81296992e08e98262d316410c6086a1a7cd3060107e1819e4094204a30ea0816a264d3050b1a108677278d326e107fe816fc0dbe04ff167881bfc0bbe2df105aa81a340baa06d513a48187409be0bbf098b819fc73420fff02ff814fc1ebe0b9f05e48c72478520ba903478163c0aee0f7707c7811bc16de04ef020f818bc4f120b69028683f0c0996052d1514816f417fa06fd02a582d2c0906044303158128c0986041905ba86e440b2a0b79021f4a8a6254e054b05a58dcc278530b6907c482e240806057f02968ef243d3e068f02bb83e3c2a6e1db09de4c68c40b220b7702fb8709c1eee0bf7022183dbc0ade1a5498e4c1434171a044d07ec8741c089e1e7707bb8182c0a16042f023981ccc0c661091031f8dd24384e04f10342811926e9324e113c449d262fee05691bc483fa40bb60bdb07ed818ec0cd60b6b027583fac0a360b9b033d82d5c0b360717025b8182c2d1234489e24c2f0c2de20f4a9a24c100475820ff10258814041f820b71035283e126f133d0918c449e260806057e9dc4c14343a0e043902278938463e20f77035481a140e1e06e098c4cba240a1614fb036b4ba2608020bc307a58130c0dce05e707f3819ac16d605eb02d381c6c0cce0bd7032d81af41fe204b1021082f041efa072b033183e2a7a130569032c8eb0408020bc307a582e6c1f36045b02ad819ac16d604eb07f58169c0c2e1f7107dd8199c0b6e057b02eb81af40c16050b0f4a86a040e560723034983e143a8e062107be4b7c60ad21cb10c8b8bbc4368e0fe898f8c180432020b689f78c180c09bd2ef182ed818ec0cd60feb05ab812dc0c1625e102854b3c60ad20f69030c8df8416aa068d02ea81b5409aa0403037f8177c1ebe050d07e18132c09be0b9f039f814fc0cfe05ff07ff82efc0afe0bc9175883f643a0e044f03278153c49c20f77037b8103c0a121c270bfb898841ede066f03778147c0d5a05bd05fe81bf41696054b02418128c0c5604c30351814ac352d2eb187e18132c6ca20b4b02a58f4c46e620577034787a7c346204f707fb81bdc081e061f02f78ccc26e630fc30265813bc083e333182518112c0c553d3185b4814341f8604cb18e8815dc0cee0f8f02778107c346204190251818ac393e067502c782e3c1eee0bf7031781abc77a206e307bc8178c394604fd02764ef460c020b6902ca81a541f1206550ed8815041eb204fd0dd04c7461f8604cb034782fbc40221e9f0284868c416ee04f702fb83fdc2fee262107bb81bdc17ee040f021f82dfc1ede061f02b7817bc0c5605bd0251814ac176606a305bc82f34352e0be30261815b438c13651828683f0c7622329102bb81a3c17de20110f4f814240b221a310e1382ddc0bee0ff70bfb898840c1a0f7705fb8103c087e0b7f029783dbc0ade05ef02aa816f40e2a361105fe812b40cda248102514ca4616d20f8f0b518ff847822041902418110c0a5606a3026183dfc372214610d4b4ec465a22068f02bb8ff8408963c109688c143440221e9f024a8164434621c2705bb818346421361182c783dbc3d3e056d05fe4c8461eee052f02aa4f0461f86046f05b7813bc0b7a1bcd05fe4c0460b8e041c9008c2f2417513fe185b48a584099537e18e588645c1e9604c30c9b8182c0a1605ab17908d2824bc30f4b033d8635c0c8a2ee102d58559a5dc30f4b09ab810aa4dc3040105e18b3840c7205391db083e1259c304ff02df87cba49c30f8f0327815dc0dee068f027b868c41f5137618e838d9824ec3066705be4ed863762057a95b0c741c0cd1336185e182f9c1fce04eb02f581b1c0dae) (ReplayFast.packedGroup 6 0x62707f3810740986049d021887dc26d3b0fc30359818cc087e19dd0c0683f8c3a0e1ca702518da34177216e5033b4827617860f4b1d0e81acc0c660ff30399810fc33ba042b0c0681c4c0c6e07370e8382dac0bd622e507fd83dec1eea16149d0ec2f0c683a19dd02098efb429ca04c29a0ec3d2c43da042b021b81cdc0cd605eb021383f1c4fdb041d17664efb60ad20bc3020981c4c68420b57033582fec16ce1b1716c283e0a43db0bc3023182e8c69da1bff021f81ad4301a32190e838b98445c934ed831882ed40a4a23190afc817ea41db050d07a5818fc1eca207518fc81cfc7d5a04c3024188eb40d66063114368e9b408560bb5190c8f9d40a7e127f0f4f4e9b6086e0637033582dac17360b5707b3817c43a9e040a9436c3d2c0b560b83020582d5c0bae066b07f581a6c0ab623d891d6cf7e4087e1d070a3d865ec0cd205890267815dc3b613ead85e181b9c0bce0fe7033582dac0bd605c7030b811dc0c4e06d7020e8bb340e4604131a10853940d660733037a87dbc7bf2043f0fb88186428f5352d85e183d2c4b320b5f13a689b34392a05c303738179c0cd60b6b02e38185c086e0477039d8189c08562f4d0c578137c0ca2063f18fc81cfc5d4206f5020e8bb340e4634210fb781acc3ee21bff025a810c40e1204989766c2f0c0b4617989366c2f0c0e661c9502e18d0843ff606e702f3819ac16d605c7030b8189c083a1f9897a6cf46409e636e893a6cb0e435213b4d85af8a9d471723a0d022e8a2e46c1a0ffd18a6819447de1314d96468f2347de23a4d0e838f3a4087d3a4d85b481434394e043f0c068d6146d1a0677027b815dc0dee068f026783f3c179e04690262865ec099205c90f6082f14083204ad02ba842240dda04ed0c3183e740e49368d830082da4567206cf05fb82e3c224d3c8d9d4c86b92591b040102b4868446f7217f705ab83d5c0bae066b05b583fac16f60617037d8156c7c1a05d10360817c40ae2067102e2865bc1fd13e0d8e048412426a9360d9c1c872546f713a0d91fa8e0e41ffa04df032881434087e0b7f07bf81394301a20810e83812bc0b5e1ca702bb8103c0cee3b3891fac5fdc6472173102f0862bc09be04c302418bdd416fe0f7f1f2283dd4410236f90264817243c0e04af0357814fc0aee0bf70e1383e3c171e2b6097bac2dfc1efe063f039e814b4410236f902e4885e4095e05af02bb8103c0cee05cf0dc34f9d63c0e06f5027a88b140e122274953ace9141f922db4913ac3f440932053b039d819ac16d6069b07cd88f6240eb068f05c7815dc17ee0677027781b3c370d33b587a583e0c7782374096dac3d2c552a2e55186a8160c0d0624011a5a810ac430a0437029b819ac09d60467022b82d5c664934b58200815a4480206b502c58c9140b8637d503358106c1736053b05dd8141c08ce0b57035b87a540d560ff309e683ec4686a0fe907ed813ac1ed60fa7022081af409122d4507be4d0d6080207090ee681ce408823ce50375817ac0c0d37d582b482f0c08d605db02d383fa40e1236d50f0683fcc082606ab0cee82edc7f0a04eb02b34db5608020fb10824811040932073b025d82dac09d60f9b02b38b51436a930d59f2a8130c0dce05e707f3819ac16d605eb02e3816dc0dae0fed120081ad40b161e95035583fcc3d493e559b2a8130a5cab345512004d956178606e70883819ac1fe605a302e383fb43d493455992281cd40986056902c181a0c432a058b1522812cc0d6e0bb70ae5819ac09d6342102ed8169c0ace19dd1fc283fa2432b0f4b10c2810ac628a04370335814ea552b056907a58900469ca07351e8a83da4628a053b039d819ac16d60b6707c38179c0986048307c182eac52893d1587a58a0540d96058b1522812cc458a15cb035b816dc6842040b190c819ac16d6055702f3817cc098605f502418a512502b056911f28120c3ee2066b05c38cf941fd233791f224cf96728a056891f2c130c0dce05e707f3819ac16d605eb02ed8101c0c2e0437023b81cec0df60707036b8ee1245cb3f69039f4f3960c2a31d9028a4d3960802056917d28130c0dce05e705f383f9c0cd60b6b0275817ac08d605db02d38185c0e36073b07a38199c0cae065b036b891941fd225d905d8811047eb22d4519c286d540b161e6e9232c12d40e123f851992812640b16234497d2c15a417860f4b02418e0945a4a0f69025a81c24614a066b023583d6c090e05a705b383e0c77820bab16528bb140b46338511fc8102a594b044903248e7641eaa1dc1032d4c29617860467022b82d5c664a04eb02738ef043ca9332587d381c5c7f0a1e6e9692c15a417860f4b0fb8819ac0a360b9b022b82d5c5a7220f9032c83f6c3f8e04eb02d581c5c081605a30f374e0960ad20f4b036581ad40b162cc511628196408b20559169c819ac090e2ec50b24816dc1f6e0b6b02f583e6c093625d89762c2f0c33ba061303898f9141eaa0f949162c15a43f8e0fe89662c15a41ed2070907c182d9c1ece066b05b5814ec168e046705d3812647f0a23458daa81b440b992d4582008170408420ff09ca2c1564528b1e071f224c5160e120fd1113c4f91616fe0f7f039f82f246df13a4595c28137a548b058b118c4c9160dce05e707f3819ac16d605eb02358176c0e76065b17c24fe160e12338497c2cba143e9a10490e3d4ee163a3e141e95c2c180c4031338585e183e8c17461b5496c2c19641f4935858257816bc0aee040f033b89ce2430b056909f883d2a5d0b0569037383f9c0cd605eb02ed8196c1fd206710fa64d2161f2631691f828137c16be05d91c5c4fc161f9218af117c4dc1617b21de49382c15a41e96340503818127c0cbe0743037382f9c1fce066b0275817ac08d60617036381b5c0aca0bc30305899841f5a33610bc04d0160b7e056515fc82f640b8634f907f385cc40bd6065b17bc8e0e257f3056903748d66247f3134103334f7e61f1e064f1e74815dc0dee38e907ef4c7e60a060651117c8ff643a4536f9832881cf40a06052d140c88be65d72)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x33b502614a58e0ad20b9907b4811fc173e0fff02ef819fc177e3c6307fe8c70a78c727a305aa8870c0a1a306307ea8fbc260c7056905ef8b50c62fa1cb109a349e8e0a1a21c312a18180c08063ef1161181bfc1ebe057f07c88164416fe31f10328868c417be3c03033b82ddc75d23c6918be83dfc0aee0f77030b81c5c092e135107c9852dc680205b10238814b4095e0baf0335813ac1fd6043f026882db4173606e707ed82fac0aea0bcd1da08b20417ca0b9d0b334b08e5a861e770f638ff0c78fa29c315e14808e7c7a253c9fe1c2e6c0cb6066b02f587dc4238d2bc383998d0843d8e19dd05cd83e6c0cd60b6b1c1e4a70e487a126298e1c2efc438736c305cf81bfc798536c385cf83ffc1ebe05ff037f819fc51853cc382b28e50c17be05e11ea18f1a25187058502b28e50c08fe2343119e8d8f40ca20b55139e8137a468705ad189e4f50e3bca1f6096a1ce5f455fa1f6092a1c1bfc728731bd027f816fc0dbe047f05ff82d7c0b3e067f02ff83ffc1ebe0bdf033282f644c060b55199081b54262e04df029f8a60c1f2617cd07a981c5c09d60fdb1d01818740a7a18af1c404a60e0c02050d1d01818740a7a3c031e3483dfc2ae20491023583dac17d6130902bf819ac09d60feb1c1c810fc16ae0537024b83ff40a16269907e9818fc5c06043907ec893e40c82072d027881b2477112e0385e4881f43d3d26039a018c80a74070b7f021e89bf26407053d0e8b8130a78071b37145c8ade2680730fd029e89bf46bfa17cd05a98185c0a2e066b05b58115c16ae0f6709068573426a233b49afecf1a42ae2046b02b58a2e40cd60b6b05ab83d9c4b4126fd9cbe85f3455fb0617038b8125c0cd604eb07f582e6c1fb60beb0cdb4c3f60ad20f69032c814f452fa0b7f1cbe85f340c2e0497033583fac17360beb093d4e5f64a722b7894bec187462fb267d0be6848340c2e1351113e499f678d21571023584c2444fb066b169c4f1f61736055b033583fac0c2e043702eb8e8e240fb068f05c7815dc17ee046f05b781abc0b7a0fc302968735c17fa2081027182e4c264131bd82c283d7c0aca3b3d05ff814340dbe047f02df82d7c09fe059f033f817fc1ffe3e3d05aa83f5409be05d9030189cf60a7a25e89d9ec2ffc0dbe047f129e48cf60afe063d023f8c4f40afd253d829e815fc0806313d93828dc14288d3e3d82d6814f46c7b348505ec8ed340c3a352d07fe8fbc41f920651181e490f63dda119c9c1ec171c0c4e27ec981ec18040a1a0b5f1e6e8aa647342157b1e3c814b4087e04e50c068d6143a0e04ed0e538da340cee057703478133c0e5e0669026281a841772042c9e6ec83743ff61263035981ccc6d3a3d190d724837641da050d05e183d2c40ba04e5021f81acc0c62136102618e9b45cba042b1df68677408c60ba31a764b9761e9606cb02798102c16ae0f57033582dac0b8e1f71039d8189c083a32e9113c481761e96209d0365813cc6d3a040b05ab83d5c0dae066b05b5817ac0b8e) (ReplayFast.packedGroup 2 0x177e05df05cf8950c0bc20565029e82f6409fe059f05ff81b7c0b7e0b5f14b1811fc75c605df028689b8c1faa3ef118e149b8e61c60bde9d71c2e7c1ffe0bbf02ef819fc0dfe30e307af817fc40460bde9871ceba45a863c691e018185c0a2e135105a9819ac16d606e7022b82d5c1ece))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 ||| pos 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 86, 92, 97, 106, 113, 120, 128, 144, 212, 215, 248] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h85, h86, h92, h97, h106, h113, h120, h128, h144, h212, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R1.H2 := by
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
  have result := Packed34Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L3Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof (Packed34Bank.R1.main (Packed34Bank.R2.main Packed34Bank.L1Proof Packed34Bank.L2Proof) Packed34Bank.L3Proof))
