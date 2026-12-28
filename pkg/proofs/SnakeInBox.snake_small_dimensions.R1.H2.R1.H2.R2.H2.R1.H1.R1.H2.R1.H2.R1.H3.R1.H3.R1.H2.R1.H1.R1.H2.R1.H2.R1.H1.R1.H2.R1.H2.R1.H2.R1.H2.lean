import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612)) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117108525670533) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959644179) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 51129505521691) (.fork (leaf 33537051025429) (leaf 51129237069845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412501) (leaf 64325524299797)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 34638307581975) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719529) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 51132727140421))) (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130306155323589) (leaf 114912724033677)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177109789777520525452) (leaf 52232238784527)))) (.fork (.fork (leaf 61028197556295) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 134704470319301) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 48934106488855) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345474265) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 108807751456828358694338600)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (.fork (leaf 62129856946225) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755)))) (.fork (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4342095) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4243813))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (leaf 4440525))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))))) (.fork (.fork (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4506093) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 1531915) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (.fork (leaf 1794059) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1990667) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (leaf 1204259)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 14228283476) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 942099)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 112161729380396)))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 136350985551916) (leaf 100067235512366)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971)))) (.fork (.fork (leaf 13422362683) (leaf 13690830907)) (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1532011)) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390)))))) (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b0bcd87e6c2ce6097305b98232c13960a5b0425820ac19360d5904a1835142f8a0a45052987f642ea60b291594c7ce42dad332986998294a465309930539835cc2ce60b7305cd8c8a43cb63fd09094cbcc418e13e299b18829c25c530a530f51834ca4c530b890b524e8a61b0209d10b784c8a619da17ff0f8d82e6c12862429856e8224a70530ced04c985ffc47920943056e8240c11263bc9852982e6c67931673052d48f2613261f1b064d859cc16e60a5b0fcd8294c3d4608929f64c36241ab12ec986c082f4412a216f09d64c5c0c2ffd2ac98400833b4132617ff0fe185a741b3a0b9d06118c52479a234491e44836043e420d550bd5821ac18d6167305b985dcc14b60c9b042d88922629309930bff829cc1ae6167305b987c6c17361e5b1124c250c7893089304198294a689309930bff896242ce61f0b052d8d8c414a60a71068585c2c16e608f3064d8316c12860833044949626132617ff070587c6c17360a7104a18224c6c6208331544c5a2c14a608f306ad4f2262ffe220911848c2242ce617ab11684c22616e20dc50bff87c2c6c6216f105c485a9476620aaa9184c3714132617ff0fa4825442ce20e0b0685859cc16e60a5b05558326c14a616a504998250a44130b7106e2824945fe217f10404859c41982090b04b982bca5fe317ff1df882dd43e853bf1844d825cc16560d8491f8c2dc41b8a0ced04c9838742fd6081b050d859cc16e608f30705822ac3d5617ab0b4d82e6c19161f7306498d8c479a20a710b388e2c42de20b890b528234c1a72092295b8c37142ffe0d450f81885c25ae3310106d185da24ae30ced04c98d5442ffd3171861185d4242e30ced0bff8356411960ccb0b39825cc3e360b9b0ff58250c68e30c931238c5a741c39387186768264c2d3a1fc31bd88294a5f6309a306994dec61b8a17ff06a287c0c128623b186ac87c6c5b63167304654d6c612e60cea92d8c5ffc1106333094d8c596c14a531b186768264c2ffe1f0b064585a2c2ce60b73047987c6c1736081b06ad8f54249631f4106c04e2c61002095106c087f943e420d549798c5ffc77a20b0311984ecc616e6086b11684ccc616ea17429198c264c2ffe0e0b068585c2c2ce60b7304798296c19360c5b10184d8c616e20dc50fa485d242de1323184c985ffc3e16168b0b39823cc3e360b9b06ad880c612863fd184498324c3d4627d18ba98294a77a30ced07058ea4419da170b18a8823cc2d3a0c5b06494a74616e20dc504c985ffc2fe21ff10b528351414a61fc31ef048b4616ea17549e68c200410c2166106c04934619da09930bff829cc1ae61f730b3982dcc11e61f1b05cd8796c14363d518649838746aa3169d0fe18e546128629518f818294a62a30ced04c985ffc1c160d0b0b85859cc16e608f30bf58296c19360c5b070e8250c19261f031028c7f0c14a53f9185b98206a5f230aed0b2e8ee424f23177306354ee4612ba17d295c8c38642eb21699064c4f6461b8a26910bff4d6461552084492c8c35142d493991857687c64147a0e1890c8c20041ae61e4b1990836024d231ed905db4ea461c3a2a918b3985faa65230d45052948a4612863c91990887e6a59230ba3070e4d2462ee6094a9248c59cc173538918b39828aa512308030be94c2463fb60b7b04f84fc463fb60a7a9788c2bb4107a1fdd05594ec46178a0d9304bd87dec13b6163b0ba38259c18ae0965047687db4115a31e09708c2d546c230c9b05b9821aa74230e1d04fe87d0a64230b73064d4884612ce3c1196c0827c25823177105e28364c16f608c705b387e5c69c209f10fb68352418da096505e98354a47c308c704b24f7863dfa16d296f0ca78412c935e18b398352c11962b2094f0c5b141aa531e186598354a43c3177105e28364c18da0d4906a982594172e22e184ed85d1a79c31fdb05b34b38618da0d529a70c2d9c3f2e2a0104764a38615da0ce70f4b85c745ec30a93041e87a4a4ec30b710404830242da533618bff8220c2d2a17690f2c4d5862dca0b3492b0c25cc19961e5894b0c206c62c30b730f2d485862ee20bc506c9825ec2df60b9718504a9867e420bc49930c2e5c44c309db04b34f186165217389630c300412ce244104ed85d8419c23d209030c2d4c1aa53fa186768264c2ffe0a731ad08908257430ced04c985ffc3e163dc11ad0c59cc16fa177d1d804a68615da1f9d052e87a4a7d430d450f2c4ba861b8a17ff1b2085d0c42420a250b2d8256c12e61773066587d2c7b0128a19b208b482614309f106a98fc861a621ec505a44dc861002340105b84ec8616e60d729590c22641ab1332186d48306246430bdb06b34f4863db608409690c33b4132621210bbe8888462820a529090c371419da09930bff8350c2e860b7d1910c26cc14a5222186768264c2ffe177d1a60490861b8a0ced04c985ffc14e60d730fb9859cc16e608f30f8d8796c14362ac09ee0c371419da09930bff87c2c1916168b0b3982dcc11e61f1b040d8356c558336410529826cc628217431a60c2c0c1c3924c18bb882f14199216c904f848306110617429fa0c21ec14f609db0fed82e5c16ce3341950087db2468317230b8e4f50615da1e7d063e85c724a830b7104c982bc414a5314186e285ffc13661efd0fa14d9061b8a17ff0f5987c0c2e85324184b8835c42e622c41866882102688332810bff4910615da096705b38276c3fb61edb0fb3829ec140e171d06b8831f47d0217189ec0c22643cb12d8184ed825ea6b030e1d06c08286c11e61f7298c0c59cc173608929f40c300415da09e9051e8210413821f189940c27f41a692281853e85c62790309fd06a14b20613b61fdb0f6d829ec510308410b98825c241030c010bed829ec10820b3104b84ec063e360d429580c37142ffe0a050bde828625a030dc50f42827e42d49390186e283514620317ff0f8182d627c0316e904204b8061b8a0a450fe287f642e712a0185e2890041b252201840082dc411de3401940083602480317b304398354a50030d7305b98322c2de1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f310538859c44d6a0951177c880d41606232906c085c84124221b51f5a8264c17360c930ba988812436b32291f5ac59cc119628e904ac49ad61b8a33351a5a8f2d46aaa28e89e5ac9ba44bd208989a5ac264c766a0ad3044c8352c2ce60d2b05cd836144e6b0d3906494ecd6508a38e9189a4ccd62ffe35d5151a8a114626a167314aa87bf47fa9313586e28264c11560b9b0b528324c1a8a27d0951ac33b413260ad31fea859cc2d360b9b0649834e42d3a0922901acbe546e093fd585b8833b413261f0b052d8a5542de20a530b768362456e135d5840082dc419da37551fb485bc413a20d8906e882f446f6238d50b39829cc52aa0d810b7687d04497138d584c982e6c6452089306498234c5871375586e28264c508a201905298a9543f8629551aaac59cc11563229176c4a55616e20dc50f858232c2fd616f11110825147d912a5586e28324c1736179b0fcd859cc12e60b730f8585d6c15563a690b524be5610020ced04c985ffc3e020881154a82df42efa1f9304a187c6c1936167305b98266c1a161f9b05388b86411252a958400833b41c3a2f310bf587fac14e2167304b985c843fa217d1049082e6c19960d9b1c808d862662b080106768e99416ca2e151b828372417920a2f1de28909464292e15840082dc419da0993064088612642b080106e2833b41326370506e482f24145e3bc51912835145dca23e5064985d4c14a633c9110248f96132617ff05cd85e6c2ce60973052d826ac14a60dfd0ff24bb96132617ff147287d0c3e360c9b0b3982dcc14b61f9b052989894192528e584c98fa947532167106498382c1216167304b98296c13560a530fa98e8942fc9256584c98324c1736179b0b39825cc14b6175b1332c5b4c14a53a65840082dc41b8a0ced0fff8b6141b920bc9046b82b5c1bee0b4f0ba785f3c105e0a2f071782cbc778a1f7112128c8941a8a0a451752859cc1c1616711f52c35442c9d2ea585b88264c2ffe0c0b052d8294c4c4a0c930bcd8316c753209730479879443fe2175b0b8587b3c2da60a7106fe828c4159e090d05968c4945ff208cf0fba8b892624b097517128d164119d2e2586668205459b1262584118593a744b17ff0bba8b9a2644b0dc50b52822ac2ce608cb182c4909616e20dc504c985ffc2f8a17f104c2859c4528a0e0a9de2c2dc41b8a26c5064982e6c18b61673047987c2c1196170b0b78829c4128a0d890b2c49b1616e20dc504c985ffc568a167107058342c2ce60b730f858232c14b60aab0b78825143cb225690b524ad161b8a09930bff8ae144c8a17c5069c8b914528b167304658296c52a21e589722c34ac1b0936458be98354a4c8b0dc504c985ffc508a0a5306a287c0c2d4a1e5916d8822aa508b0b7106e28296c1ab616730479822ac2d162a0495c2c264c11a60823148285d425b0b080105b8833b413262f0505408861613c20de1059b833c41c3a2f3115b885fac103616710b3982dcc3fe60b9b0f2d8324c14a608230ba84bc1614ee37058400833b4132617ff06c0829cc49a2167305be85df43e3609429482c2dc41b8a1ff30405859cc12e61f0b06558a8162de209450b52488161c16169b0b388354412452405840a82cb466b128058b5285dcc2d55200584008fe841b012ff986768264c2eaa32590bd5821ac18d60b7d0b3982dcc2ee60a5b064d8216c6c8227d106494bbe619da16ed0f76827b41bda0bed1a4c8ef4449a20a710b388a9e410020b71058087f442fa221b90bf8885e419260b9b0bcd87e6c2ce6097305b98296c2eb60aab14e8485e619da1fc30b4e8d56440322c3904494a9e610020b7106c0827841bc20cf115b88dee4184638710ba88296c2ce61ff29bdcc264c2ffe0c9305cd87e6c2ce60b73052d8326c14a61efd18dc4a6e610720cf898dcc220c128521b9840082c0413a23a589b5cc7b6c2fb609db0fed8259c3f2e33409e5cc324c56e23bc89a5cccf2414a524b985b88371419da17ff181c89b643f860b9d1de88d1246ab2167104498254474b2094506c48374417a22c390f818250c3e360c9b0b3982dcc189608cb0f25828645ae12c3984c98294c16c6165b141cc25cc1b35303986e2833b42ffe169d0f7e8324c2f361f9b062d825cc16e608f3059582aac2e16167104a882d441b0a2ed98b528251474b126d984008324c7cb20c5b0ba0823cc58b12cd9906c8930469c21fdb0b9382a9c56b120d984bd82dec13b61fdb045385c9c56b30af504064cd661c1a311904538b6044981355985cd87e6c2ce60b73052d8326c4ae13e59864985e746cb3179b04b98386a74b30b7118d885bc264b317ff0baa8d8443e852c598b85859c268b317ff05ba896c46c221754982cc5ffc11061e589fccc220c42e12f998ff982e6c62e20c929dccc37143ffe1751049687a142da52d9992cc8fea442e1259984c985ffc3e06222110ccca58414a53e99846585fac44420d58934cc59cc3e353a9985cd8316c2ce608f30f8585c2c6e313499840082dc42d0217910fc882bc4111e0c8f10944dc666c621670938cc33b42ffe0d9d0f4e88c6619263c910fa14b4663d561fe49a8cc224c2fba0b9b0b398246a623334e1070687f6c154d2e198be8898626c330b630449498663fa20b629d0cc200419da1e950f908387414e217eb120cc59cc1c153819869087962503317730fa58226240330dc50bff835143e0609430f8d82a6c2ce617731ef4c7c2c2d5636310b52497a6132617ff06a587d2c2ce617730f8d8256c72a126e984c98234c1926089905cd859cc1a952ce984f88259445c2097a9c74c59cc51d30d4b044c4c3a610460a529074c5f5415693f6984c985ffc3e16168b0b39823cc3e360b9b06ad8250c192625698f818234c14a529698b2c831e42ed1216986e885bc27cd30a59060c4b9a61be6098b1334c30441c113a6985b883714128a17c50b788b1a63fe216d29a34cfea417361673046582564175229a89fd4c33b4132608930649837743d46095904658332c2ce6097319148596c4fa129a986e28264c2ffe) (ReplayFast.packedGroup 6 0x32fd0b9c4b70e132608cb052d8ddf273870a5b14e1c9a642e8531c3841e85c7243870b7105cd8ea642ce60d51144e4eb0e1b8a099305298296c2cb6167304b9822ac3e5617450b524c30e15da097b06bd82dec13b60bdb0fed8301c2d0e1f8706c38339c1c320839045485a6411f2171d0b1e87d625c870aed05038339c70593a4385598354a5487097304854c90e178a0d93043d829ec13b61fdb0b7d82e5c118e0b4904b2831b46f07178506a949e0e3e360b9b0fa185d4c192523838600833842ec208409ac1c7c6c3e8525838fcb8e60e465a34e094c1c5dc4178a1edb0bed8276c3fb617471a708aa0e111209649941c264c2ffe164b0f258252c2ce60b730bb98296c1936085b0ba18dc0e3e860c930449820cc4fa133038b7e85f0c2fa53d0384c9828ac14b616791c81c368c14a529038bb882f141b2608890fc28d80e5e5a176c9301c30041b2608cd17ee821043ea20d71151e821ec7e820aad04ed87eb45d593ffd841188bf45dfa0c9293fec264c2ffe0c9504aa85eac10d6167305b98296c19360a530b8185d0a43fb0c93065c8bbf62f3636fd84b9820aa4dfb0c010f508328415b132fd8b3987f2a45fb0dc506028208c3d0a1f38927ec264c1116168b04b9823cc19960d5b1bbecedf414a5277d861685b4a76fb0dc50bff87c0c7d41237d8bb882f141b2616490f62825c410f60a7b04ed87f6c172e0b67133ec354c74fb172d0bb64a9f615ba0e1c993ec294c44fb2961070e4f1f616520ab8963ec294c6282295c923ec2dd42ffd387d8fe08210250fb0e310f4882d2240fb0ae90b8e4fef62ee21ed10524835e43d520ad895dec2bb412620cf90fbc82cf41bc535bd86e285fe43f46089294dec2a8c51c131bd8f3b8313416ed3ebd8bb3858ec198d36bd8b66835da4d7b164904b24eaf615da0dd51e5e87e742e393cbd857685b54187a0dd4925ec80f4180138bd950085dc4172e0c5704ed858ec10f608fb0fbd827c414221f510644825b41ae1353d8bb887b6c2fb609db0fed821ec12ce0b7b06b88c27411d93a3d8f2e8300a547b0d711f888d382447b0c0106e6835c412e21f6d06e082ac42d1a16d4901ec2b0413820d9897eec5dc41b2617db1b5c87f6c3f5a0b7b0fcb8d384465a09f092eeca2b4100139dd840087984453931dd8bec859e243bb087b053d879ec13b61fdb0b1d87d9c172e0b6706cb8807259bb17c704138309c13b61fdb061d87d9c172e0b6704cb880724ebb0dc506e88591414f1335d8f858322c2ce60b730b258206c43da0a1894aec340c1c39315d8f2d89ab242bb163b05738f5025cbb0ced066e82da24cbb1e731d2ec25cc14952a5d867685ffc14e60d730fb9859cc16e608f30b2587c6c3cb60a1b050c89ab41c3a099d0fa14ae7614e60d730fb9859cc16e608f30f8d8796c143626ad1d084867669220a189f4ec2bb41476209d0b1d859f410fa0ae70b8e48a7618c20d809e4ec20041b020b61124ec29cc2ce616f2944ec7c2c2de1309d8584827c2413b1edb0bed8dae413b61fdb054b87e5c6e5a34e0918ec29cc1ae6167305b98382c19163e28948ec27c43f5a232c908ec592c18313e1d85ec836da5c3b08010ff58306c143609730bb9823cc1c5617cb0fb9836042fb217d1053c4c07611420d80900ec2bb4139a08ed0fb68dcb477db087d0b3e85c7267db17ff11f6c2dd43ced3ded860c8200419da0ba9199083874545a0d8090f6c33b42ffe16bd14d64dbb610020ced0bff87e8414c20d81100287dcc2d7a0dbd1c76c23cc51db0a1b070e4c3b617b20a4e9076c252c7edb2cad05384bdb63d3a16dd070e49db63fa20d809db6c33b42ffe09bd055e838727adb17ff0441821ba6adb17d50b5a495b618020aed0be487f241c31216d93568cf242f552e6d85568a1b26cdb0bd905e2499b676421e5a9d36c9a643e152a6d85768364c11c60ae31636c354c2e3a1f971c36c7f6c19cd286d8b3685db260db0d930f6d85f6c13b61fdb052b87e5c6c892bad8f96879b4475b0cf504c64f6b62ffe098306448384411e939ad9c568d382535b0dbd070e4c6b612ee21ad86ba85ffa7d5b1fdb0fcb4bab6172e0d529b56c35cc1b0126ad86e28264c2ffe1eb3191048ab62ce60cda9e56c27441b012cad8bb982c2a695b169506c0492b61166166c9c56c7f6c104d28ad853087e846e0a232906c04bcb63f5a0d529b96c364c3d2616930f698ccb62e660d529196c2ab41aa53d2d934c87d0a5a5b087b04ed85e1a4a5b08011c0c83562525b0ced04c985ffc16fa177d04a14d8b62ffe1e7506ba82f52545b0929050c4c8b614320b730f254f0b67322171c9616c7cb413e1342d8bff8b8443e85382d8f8c8e64412fa171c9016c231419620b4897e6c35d417f937cd840082dc41b8a0ced04c985ffc401a0c250fa485d24641a284d0540827841bc20b37050082c045e623f4d1a6685bb42d3a1efd1e5c4d33613263e990b3982e6c1926175316cc4fd3619da17ff16268fa642ce61ff30fc58592c3e360b9b19148250c11260c93070e8966410461feb0ba885ca412e60c71050c8292c199629689626c33b42ffe16ed1fcc4e13614fa171c9426c33b46c621f0b04458322c1516168b0b39825cc16e6177304798382c2c961f1b05cd8282c14960ccb040d87d2c1ab60893064988a343dda25709146c200419da09931c8682df42ea60a530f518368c13460e1d06808220414620c71044c8c1642ed20a19059c888024a1b086d04f84e436637217fe9486c5dc4178a0d9304628331413e20d530fbd858ec18ad320d8400833b42ffe0dc905e48235c6c62088312b08222a401b080106768cfd412021f0105f682074662933f586768264c2ffe2a7511ba893d448ea177d047e87bb42fda0943101a87c6c1936167305b98342c14e2167104a88a55249eb080105b885ffc13c20de1059b8280416022ef9198a82c0c45223fa891bac200416e20ced04c985ffc16fa247504f08378414020b01177c8cc5416063468953ac200419da0d010440837b43fda2d84923ac20042ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97305b985fac2e360c9b070e87b74734638289dddc5e4410a2173899ddc3714178a0b3704478a4b4120a1f1b064d82a6c113e167305b985dcc3e160d0b0fcd85aac6c6208930fdc831e4497716a5069c821c251770dc50bff87b6413b208a504128389445d608f7189d4ccee10020b9b062d859cc11e60c4b0b858f86c16d1313b840082dc419da09931a6d8208c3f861f530b6b8b36c63b6089305cd85e6c18b6167304b9823cc14e61f0b04e5828ac2fd6098b0b8585f641c3a1e790f34837441b0223ab0b784c76e10020ced06ee831e41c3a17eb0ff5859cc12e60e0b05258a56a59b728db05e24d36e178a239b186d8a36e120a0b6e986dc200419da099310ad8294c14b6165b0b39825cc1c160b9b05258224c1bba0c7914adc2da414420a7090adc33b41b46089305cd85e6c2ce6097306258272c14561e9b0bec879e42fa20b690b768248a40b7080105b885ffc1b020b6104f082f8416ea0c7491cdc264c43d63c9b052988a6c1b460893062d823cc2e163a9b06dc824e410e13a9b8b9c8794416a23f1a914dcdc6c19d93c9b86768596c58d609731e8d8292c11260ddd06b44fc6e19da361b1b8dcf46c112638d306ee87fac74ba0d689e8dc200417360c5b0b39823cc1896170b04b48f86e1442172105384d86e10020b71067685ffc1b46089305cd8a4cc2ce61edd0f3482f7414e60a2b0bb5836043cf209e105f0830dc10620c75071b82dd41aea097506a685f5c480a083690f5c264c3f96082b0b39825cc2fd60a5b0bcd89eaa45d7080105b885e443f22085104388242c3fee0973041585ce25ed7080105b88f1ac3d020851044782f1464d61ff704828203c5ea62c6b12a04c5ae1326164b04a5859cc2ee617eb052d8216c4f55326b9ffe87fda44d721fd0ffb4f1ae2eae2aaa9635c33b414b61e5b0b3982dcc1736081b06498998c112537ab848287b5a4f5738d305294eeae44c2097a95d5c324c5ae6089291d5c99cc10013dab86498224c43560a531cd5c20cc3d46247104a1486ae19da09930bff85d4c3f862a7d04a14aaae178a0ced04c985fa4120a3573047b8a4ac16de08ef0bec8272c179617cb0b3982dcc2ee60b9b0f2d8306c192608930bd18368c60e5292b85b88371471e636311015858e414721685064985bc417360c5b0b39823cc1396170b0fec8374410e1202b85b88371448961fd313258368c65e61e450449859cc2f360a73051585fac19b6097306bc8262c10561ed106e885f44106216f110e18354415720c23053b8200419da17ff06c08f3441c3a0a410fae8240c1c120d331a8c830b4135a089505bb8bbcc2eda096704ed85a9c112e0be30fc64992e1c3e1fd904e585f2c2ce6177305cd8306c71a5244b84c98ae2c3fb209cb05e5859cc16e60b9b0f2d8c3a419252b8b840082dc41b8a0ced04c985ffc65e61673053982e2c145617eb052d8294c16a60823064985e6c3f36085b062d825cc16e6177304798202c105609eb0bad82aac19361ef3063585c2c15720d5105a885bc42c8a0dd11680835e414e216a30fd185e8c48160b650bb28220416c209550bba8290c7731240b8400833b42ffe0d811e688387410421efd1f2c831244aca3b9904d6830b41c6a1e43070189bcc13b609670bb682ddc5de70d4d0ba687f7a4de70d9305cb8255c748532f3870582e6c19260893049c82ee410e138f384c987c2c1916168b0b3982dcc11e60b9b05e58356c192608930fec8b5ce104639029ab9c37144da608a504128389411ee3eb3103985eda6ce71f410b38499ce12a20e090520859c264e70ced04c98322c2d160b7304798206c1ab6307390288387240e70b7104c98fff414a60a5b0b2d8356c2ce60973047987f2c1c56168b0b9c835442de2275d0fdb4face10020b7104c982e4c5ea60e1f05b78c8cc18661ea314998e34c2fd61feb040d8286c2ce6097305b9823cc1c161fcb0bc58322c3ee6173906a882d4479a616f09499c33b41736179b0b39825cc2fd6082b070e8308c3e713233840082dc419da17ff044982e6c2f360c5b0b39825cc11e60a730f8585fac1236082b0b8587ce42e720c2306a882d441c3a16f106c08240c13a217dd0710829c24da7099315a98b94c17262f530fdb4f34e1b0209d1053882084189138d386768324c11260c230f51838725ea70dc50f228368c63023d0295a9c3714525a089f0bf787c6c1136167304b98ba8c1056168506a885ce25ca7080106e2833b4132617ff1289859cc14e61f0b051585fac14b6363105298fff416de08ef17518261469260e1d0bd18224c12f2179b0fcd8316c2fa2097305b9823cc1b02098b064d85c2c12a2167105208382419a60d0304a14d24e10020b710bff87f0c3dfa0c931f2c895942f362719071a87fc412e63a9904d58f34412820be49289c371419da09930bff8382c3f9608ab058d87c6c17360c93044985f0c4dc61fc31ffe8234c7446175305b7823bc3dde097519148d6f41c3a09ef040d8353416e60c8b1b1885a9410f2087105ba835d43ca20aef120285bba4dc70b7106e28264c14a6165b0f2d8256c1ab6097305b985dcc11e60ccb071582f2c10361f4b0b458d8c44f4616f118b182dbc7f46168506a88b8042d49316397318226460b22a629731c3714148a2a629331c308c2f460e1c9531c2dc41b8a27a30b788fe8c40c616a5043c821c41aa217b69031ce28c2f6d3fa386e28eb0c2d0a0b6e93d1c33b42ffe275d070f82dbc18460e1d191482b747347174314d1cbf342ffd31a3855685f4a43470da304494fa8e180e0e189751c2dc43e160a2b13ae85bc255470bc506c98231c3f2e2ca39bc18259269470d87042389f0a71470b7106e285f142d0a3d030b78859cc1ba20e0b05cd89cd410e1232386a987b1412c92d238bba82ff26a4709930bff87c2c2d161673047987c6c17360d5b1e2485d0a7447099313c185ffa644709930bff82b4c11a623189a11c264c2ffe0a3304998224c792217429fe1c33642eb2093d054149f0e107208f89de1c5aac2d492bc39b1882ec43e16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bef0bff4907e1b460dd10f89821c412721e789ff7c790416512fef867685ffc71a63bef8f5e832f41c3933ef98bb827da47df1f8906994f7be180e256c96f7c200475320a7110e182d44795931ef85ed8595a43df0815059682ad25ddf096704764dbbe13460da3058f4ebbe178a1f8518d14cbbe13262cef0bff4f3be188208409677cfdbc18460c9305cd859cc14b620ef8b818294a7edf0ced04c9895bc14a60a5b0f2d859cc16e60b9b040d8a9f41125256f86768264c2ffe0903041983874635e08929b37c3714132617ff04658296c14a61f0306a28356268df0b7106e28d8c42d4a0a4504a287f642de20d51045c49ebe1152171c9dd7c368c1a652baf84c985fac14b627aa9ed7c200416e217910428822e2735f0dc506028224a635f24910bf5486be16e20993044287f626d5f0823055c49abe16e20dc50b44898a2655f0ced0b8588cc411e60add062d8224a715f0d4b1457c22645b8530af86768264c2ffe0e0b068585c2c2ce60b73047985fac19360c5b1cd58224a4a5f080106e282f1419da099304d28bdac621e0dd7060782b7c1a02088106f687fb4459e0c250492822943e9217491b1887c2c11160c8b0b45859cc12e60b73047982e6c14960bcb06ad8324c112626cf06d18294c104608ee9367c23bc3ed21fd915e18a132459f0bc51a67824141c3d34cf86e28264c2ffe3f0f16278324c1736179b0fcd8216c2ce6097305b985dcc18960a5b0b8d82aac19361ef30bf482da4148a2d8504778b40414a61f031b2082d845a4609429627c5fa41b8a09930bff823bc10462c8f05228fa3c11260b9b0bcd87e6c2ce6097305b98296c2e360c9b052987c0c6c8229a304a14fa3e1b8a099306d1831e414a60a5b0b398382c115624ba9647c264c16d2333b05258224c12e60da314d84fc3e1b8a09930bff87b6413b20b69199d8292c1926089304b9823bc1b46165b18744c43e1b8a0ced0bff8c15c19260b9b0bcd87e6c10b60c5b0b39825cc16e617730479829cc17e61f0b06258352c13960a6b0bb5837ac2fd60a5b066d8262c105609eb070d85c6c15560c9b0f7985c2c69ee0b37044785fb4525a36310f6c82764667534f785e28f1dc6cee31770fec8bddc6f562b7697bbc37142ffe1ed904ec8f46a56ef080114bb8b36c7a3621fd05a8891d414420d8094bbc9f9c422d3177840082dc42f221f9104384d9de1b8a0925193b885ec3fed32778fec8aca46c613c77867685ffc68ae2dd70b7687b743f520bdd0534879a4796e09430ba188edc2eae363091dbc20041b8a09930bff89adc1b0222370b20821c42f7216a505698bf324d6f17ff0b6b8bf345a021eb91ffe4f2de10020dc50452838946e6e0a010b6b87ce41b72205b05384dcde10020b7104c985ffc3ffe0d81111b8590410e20dd1041885bc42d2223ab151b8294c2f5a0cd31b168790a546f099305c9890da446f0b711d4c829c412a22168921bc200416e217ff0fff8590410e20dd10b7885a4447560e2d06ba8790c186a0c7496ebc371419da17ff070e8bb5c3db209d904528ccea5daf080106e28264c2ffe17e916ab8d8c466760c691b828291448ea09410b2085e7410e21efd044c831e414a62b710f818d9043d6a0d3296abc200416e20dc504c9827841bc20b010b6b82da456e20a451be68294c5a021e8505d882ae258af17d90f3c4d15e10020b710bc88214444d53057840082dc42f8628bb1d638a25c2f221f9104288223c432e1ff696cbc382c2e16167304798af1c18b621a290cbc37141326082310f585ce4124a0871070585c2c2ce608f30bf58296c18b627aa944bc200472ce3b1714968b71c19360a2119164ec5e100239e70b6b89f9c422e363106458cd7416e60a2105308dab2422f08011d0b828842e4220ed050c4e85e100228170b398592c56020a6112ee836044cba1f68940bc200414e60c4b06c087da414c233f493f3c200419da0ddd1194821a411260d81042d82984433939e784008208c1846316b15808288414c232e7119485d5c1b0132e7840082dc41b8a0ced04c9838743fd6081b050d825cc16e608f305258796c3ee61f690529836044b320d4504f08378442e139678bd487ea45b8e366704118308c5cf5366786e28b69c184a1f490ba48a19c2ce6164b1580829842eae37209433c272c14562bc70bec8368c11261e79042d836c4433933a78fb6823b410da291c96d3c200416e20dc506768264c724e0a0106788c29c11260c7906d187ee4578e16730705822ac10e216a517cc8234c64f930a786e28264c1736179b0fcd859cc12e60b7315e382cac15560b930f22836142d49392784008a89c11260b9b042d859cc2ee60a7304a58db1a544f080106e28264c18f20da30fdc8af1c2ce60e0b0455829c42d4a0a61046983604778f266d05294af1e19da09930bf58296c60e52dc7840082cdc525a1f1b064d859cc16e60a730f258db1e1b020a6115804eb1e450e16d7166d87fdc2fde0ced1ba38d8c43e16167305cd8224c1bba2f4786d18c9ca6e8f080106768d11c1bba0c7906d18c51c5e620c6919fa8dc142c82087098a3c200419da099318ed87f0c2d3a0a531a248596c14420973052582da2688f0dc506768264c2ffe089305cd85e6c3f36167304b982dcc14b61e9b05558326c7d0e1e4505228294c667617530f6e8250a7d0f0dc504c985a9411a60a5310ad895c412452287840082dc41b8a0ced04c985ffc10460c2319dd887ac5cf636fb16fd87b741bba23c919188e0a446621743044982e6c2f361f9b042d8f46c2ce6097305b985dcc2cd20a5b066d85c6c15561ef30529835142d4a0d330b42834e417fa1671043885dd43f22178905b0828042de12dfb8400833b41c3a1feb04b98292c1ad2176905108be526df7080106e2833b4184a092510bd8cdec2ce60b9b0449837741c3a1feb040d825cc16e60a4b064585da41602363099bdc200416e21f0b06258d8c413c20de105808fa6412d1217b84008eeec16e12e7b86768264c2ffe2c6b05298368c11260b9b0bcd87e6c2ce6) (ReplayFast.packedGroup 6 0x45e10bf5820cc538575e18bb8825ec4a1a2160a2f0c33b41c3a1e63141c87faa93c317a323705c7862ee21edb0bed8276c3fb6087b05bd835c412e208d10698827c28dc34e6104c95eb86174609a321d05ab86cac20dc4a570c5cc4108172e186b88d38416122c10a170c5dc4178a0d9305bd827ec118e0b670fcb8354c2d8a1fad153082594520609f0a870c2bb419ce1e973fb0c5c742d26085d054953d8613b61f66bbb0c2cb4102a08ed04b38359c13b60bdb05138389c41d153618b8198e82c6c30aed05038339c3d2e69611ea085c7415c61692b2b0c2de43f8a0978bcb0c5a9cb2c309db043d5a58615da365f1ea0835743d25616186e282fe414f17e619e7085db2bcc316730f8d8cefa9cc343a105c99ae82acc30993313090e8417266ba1183f8324c18461ff6a930c5cb42fa5626186768264c2ffe16ed21c093e841bfa1753064985e6c3f36085b04b982dcc2ee609ab064d831ac2e861fe50b6e825529f4317ff0fa18326c16e61f9b06498208c3fed6ba18676966042ffd73a18bab94a82a7435b21265058e861bfa0a52a1d0d680482017da18f2d8294abb4317ff20d085c0cb3420ced1a1682d54df826400acd0c325494420dc53c0096c842ff24100a0d0c200419da17ff2fa09d8842e86175505aa87c6c2d2a167306c085fac13ca0e1ca950c23dc8c4162a184008255412822afeae50c3714180a4b40a650c33b4132617ff285097d042e860b55044d8326c13ba48c0a850c33b4132617ff0b6e82b7412060b550529831ac2ea61773042d82c4ab64317ff052d8796c2ce60b730bd587c6c10365d21933f85d0ada4317ff0539835cc2ce60b730f8d8c5743e8559218f2d8286c787d49218bc285f4ae24317ab043597d042ce60b730bf58296c19363c3ebb10c5ffc14e65ec106b951886b6826821251087bdad4430a95070e5288610020dc5067685ffc1b661f431a168c9643e361673053985fac152a0e1d2c10c27946959682186e2833b4132617ff236087bdc1b665bc137e0c33b42ffe1efd0f4e85a742eaa3dff2fa056f061c3a17eb040d859cc16e617ab0f8d85a6c17361e5b05aa85d0cd3820b931d1185fe4192a7800b4e0c371413260a531fb7820cc180a0923058957b062ce60b730f8d8796cf68156c185b98796c41dd46c186768264c2ffe58c105c18240c15ba16dd05aa85eac18d616730bb98296c10b60a530ba982c4c3ded58c1afa09a306152a0b54a460c25cc16e61e9b0fcd82c4c735e36feafa0c5ffc2f56086b0b3982dcc14b60c9b3da0c9ab42e855b41a60087bdc9683080106e2833b4132617ff06d9976042dda232921c082e4c64463a230b398352c1196172b0bb5837ac848216dd056e8224c2f361f9b042d825cc16e6177304d58326c18d61f4304aa837f412821fe4a120c200419da17ff0ba18326c15360b730bb9821ac3f3616ab04498277417460ddd0bd18255412820d81041096e0416e2089904ac85d1410921674adc0c2dc41b8a1fff0b52859d4131217aca1c0c5ffc4792319eaec0c33b4132617ff2d00904041726342338c0966061c3a3f6f14e185faae3030ced138c97a042d3a307f064957a06100209930bff87d0c62921f1b044d8326c153639dd0b39825cc16e6177305f98312c1a9608cb053585dac2fd60b2b05b5827ac10d61f9b0b558bfbc12aa08930710820cc18660da306c085da414826d01218087cd417aa0a75145782dc42d221f7106c250c0616e21fff0504834b2da030b7106e287ffc2d4a089919b09440414ea0bd50f9a82fc41a59510185b887a242d21410186768264c14a63a230b3985fac578e0e1d06498f24462815a01867685ffc14b61e5b0b3982dcc3e360b9b040d8d1c43e854c0186e29d0063dee0c050bdb590061c3a2a910bd55e00619da099313ff838743fd6081b04b982dcc1b361e5b05b18bbfa4fff0ced0bff87bf42d3a2c3905894f7fe132617ab0635859cc2ee60a5b042d8294c10660b12977fc9f44162536ff8ba98248a4dff0d030b818d9fa55ff08010bff85d0c3e361673053985dac1b020821063a4c3fe189216f0907fc3004178a0aed06b8821ec18f60a7b04ed82f6c3fb61edb0fb3878ec148e08c7042085c7412ca35910be04d9fe7b7e0a52933fc33b42eaa2f6d05aa4c9fe1c3a090305294f1fe19da175505aa87f942dba3a910f554c1fe2ffe0b9b0fcd8befe2ce60b730bf58296c1936223e99dfc340c2e8523bf85b4835e27b7f0ced0bff8296c3cb6167305b987c6c10363a109f5fc5ffc13062abe9b5fc5ffc130632bf155fc9cfc2ed932bf8bb882bb42ffe098306368252455460c991fe14c2fe2ee20bc506a488df4158a166e939fc2cb411e93b3f866c87d6415420990919fc2bb42e3a16a91cc84d4fe18020aed06068203412ba263f064487b04196a1714931fc364c13a608a2951fc387412061742911fc5d0c787f0ced04c985ffc2e062c7c9c1fc34141789283f8b8c87ca4407f1ea104204ff7e2ee226df04f8825ec3ef609db0b1d8259c18ae08ed0fb68ce7c1b2539df859682c54101931df85768b37c1b253edf8bb882a5c49be3c10936fc30042fb60a7b04b8835c41c622c40966fc7b0c13860a92926fc5dc43d2e0d970fed858ec16ce1e7b0fb68792412e13b5f86008b0443fb60dbb053d8281c19ce0d710b68827046cbd315f854985a4c10ba0aa2972fce67c14a5365f9ea087c624cbf0c01056085b44165a0d10912fc5dc4178a17070f838276c17b6097b063d87d1c13e226bd04b84de7e178a2b9f06828313a573f0b0505e24ce7e2e5a17f506a985ccc1525359f864a8a67c4ff9399f86fe87d0a533f216d04aa4c67e7ede174290cfc3264150e0e171fe14da7e15460a92934fc2f141b261f4504718b28a453f0ced0bff82e6c3f36167305b985fac1936209f8fa185d0c13fa295c9b8fc34fc4e3f0acd0fef4ec7e199a09cd0bdf4cc7e10020dc50bff87a1410460c930f8985ef43d7a1fa30fec88bf46c3f08b90ba082ca2743f0ced160f8324c11260c2316484b07e19da)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1771054b8365c13b6163b0f6d825ec3cf60d7104b89ba449052167eab14c30042ee2093f29508204c63be0a9704cb8365c13b60c3b0b1d87b6c12f60e070f3d835c412e21e513748859fca05248298b3196bc4193d502986008371419da09930bff838748f2217eb3508966442ce60a530fc58592c3f9617ab0f8d87d0c2e861753056998d44103e09f9055c830a416520e190620880fad3930dcd05e69ce84127d51c9b26487ffcf5924ec92f64c5bfc3d9a16bea764c7ffcd5120ba33364c21fc169a16bebd64c3734119a0bcd33849ce84107e5349057750b263ffe097f046682f343f7e1f7f29a4837bac993177106c987ffcba9217cd0fe687f3c12fe176d05b387f6c14f61e9704b890d242e3e1f310fdf837bca6921f7f23c887d74a1c1534986e283014f5c14349abb8925443efd5d49860082bb4132646890fe4820a42f026b8904a795dc4d4220a5305a99392412e2167b061d8381c4ad94e498bb8833b41b2617ff342483874a7c217eb0486859cc3e3617430701895b4180e09db05dd82e5c12ae0ab106a9859243c920ab2b424c5dc42cc60bcf0698895b4180e0e0704ed830ec12f6167b04f8835c411a209cebdc4c5bc42c8a2d00b5c4c2f1413260d930b5c95a243e620bcf374491e4410c60a5305a99c62411f20cc506a982e5c13b63deeb8c4c5e1c108e09db0fed821ec85620d70b744c3714f5c20c050f2755a2612e22d2d057c51a2683a26289306856a262d0626f2b544c37143ffe7289a3708301417dd628986768264c2ffe4771070e85fac3fd60c1b0b39825cc2ee61fcb0f8d8366c2f9617430701820cc8e12670906e29ce848dc25709860282bbace1373a1069f51c261b8a099306c99082412e2087b053d8276c3fb6097b04c385e1c18ce0b9704ab82d9ceee2479105b18243414a646e105a9830141aa60b6f0bb882f148c120cc504f8831b4c92146098bb882f141b261ef12904990c41aa5520986c98594c5cd942098bb88264cc5e265f10b5c95dc4a7c20a5304869664416a608bf0fba9dfc49fe209f10b24879244de622610fb653fc611a217bebbf8c5dc4178a17ff06bd87dec76220bdb0b1d87a942f76168706ab8315c1106649106b7879244dfa0ab0b2f8c3714132647910fec8294c8dc20b53060292bc4cde2097b05bd8276c3fb60c070673963c2cde30c010bb882dbcb5e30931059895a4295e317db0fed90ac416dd62f186b8821ec2cf609db061d87b6c3ece0e073bb891e443fb258f186e282bb413260a53237093f44180a171d053e85c643dd20b6ebbb8c7bdcaee30dc50bfc927828ee30c010bb8833b415da099306c985ffc3eba0add0ba187c6c1136167304b98272c105673a128d88318c2cc617a30529834fc3cfe0b533438834c42e6253b12108835c41aa6087b063d829ec3f5a09db05ed87f6c3db6097b0fb3878ec16ce084104f885c742eda0ca9068a87c242f816871860082bb41b260971043d859ec13b60c3b0f6d85a9c3ece0b97070385c741aa6097d2fe887c64e7630ca9042054ec61802177106c9834c42e6274b12108821041aa61edb0bed87eb413b61fdb04b382dec846151b18fec8264ce7427731069f82a7cc9620d7104b887cc412621e7f04318294c16a642b10fed9d2c4410142b186c982dec118e1f973e188354ae9630c01329885dc2c9630c010576821ec2cf609db061d87b6c3ece0e070b8e825f43e32171906548f802ee630aed04c982e8c3d460a5305a99cf44886263312c18825c2c6630c010bb89f8c4b2620b1f0598824c41082653184e087d4461222e42ac98c3004dd22173105bd821043fb6413184e08b90afc63177106c987b6c2fb609db0fed85d1c12ce0b7b0fcb8354cf8620b1f0fd6834c48463309d0bb65f0c62ee20bc504988331413e20d0904b2590c6198a29b8a218c2bb41ae25831843d859ec13b60c3b0f6d87d9c1c0e4fd10b8e57f463f5a17950fc653f461802097d0f8c85c6418520ca9117e821042dd20b6eb9e8c3004178a0d93048f820fc3e620971043d8276c2f0e09c70b5382e5c1aa61fad066287e342df20da1062a50746102609933d289a84414a60b5332a898544c1a25f5125689794412e14ad1860085dc43d420e3104f882c241a1244d10fed8281c19ce3d410b8c51346178a0d93046382d9c3f2e096518f085db2c1a31fff0fbb5034613b61f671ea057d4618020aed200885a4c1526085d063e8f504ff221f6704208276c162e7e50b1a8c37141bf239dd1e3f9b54610021e610baa823041431655184bd82dec13b61fdb054b9254682a250e0b8a8c35c4a2a36e9104b858546bca20d70a0a8c31f42d257e51866882a8abca3087b0f3d8276c2c761f6706cb919467a821692bd28d1e443eba50e10fed82decff22585106b8825c4b8a30c013a289514410817451859887edaa8a317710fa8827c412621fb6ac28c2bb410f61e7b04ed858ec3ece0d973fb05fe4615da1edb051d8276c2c760a9705739fd828f230ced04c985ffc1c3a17eb0ff5859cc12e61f1b06cd85d0c10660962a6c8c33b43ee67621047982b7451d97991849898042b3230ced04c985ffcd42216630529838741bfa3d2d0bf55ba46180217710b989c042ad236011042059a461802177105e28364cfc221f752f88821041c62173104f89724616120d090bb682594a9230cb30b365924613260d930701820cc1566489190308294ae1231e7b3188858ec10fa0d970b4957c462ee20bc506c9835c412e20cd10fa8827c42c921e4904b285db4a6230bd30f5658c4615da087b0f3d8276c2c761f6706cb85c742cfa1692a288c33b42ffe0a5b0f2d859cc16e61f1b040d8a9f42e857e118bb888774e5c16e11857687b6c147609db0b1d82a5c15ce3bed0b495a84614c60c6329f05c8463d2e50e1043e85a4a84230c010bb882e5c3f2e0c5704ed87f6c2c76087b0bed87dec1ae209713808c21041a6260118fa8827c280230c01054b8265c1b2e09db061d858ec3db61f670703879ec1082365f04e0835c2a7c30ced04c985ffc1c3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1731042087b6ce3c209db2782821ec12ce168d06b882c242eda16bea782c3004178a0d9328828276c10f6174704b8825942e620cb304208376c107671e105ed830ec3d4e1f2711d65941618020a9706cb8276c2c761edb0f3d8a202a20b0c010f6d82c9c2d4e0841067a85cc42f19760585768338cfa725c050b8e5e8163ece0ce705738276c3fb6163b043d82dec14767150ae02c348c9b720a92a602c2f141b260a7b2c2887f6c3e6623e0ac02c33b413260a2b052d8336c1af20a530f6e834cabff30ced15ce85ffa9ff30c01042090044917167f9af9c82f1499f21f5106b8821ec18f60a7b0f3d8276c17b61fdb0b1d8319c3ece0b97067d8595c118e0d2705b38365c12ca43593d7c8364c2ca66eb90bb191344e1220cad0bff8260c11e97af985768364c1aa60aad317c9f3e42e3962f986918a6842fa57cf9a9048338ce1223daca67cc364c977258f90b299bae42ec66958ac7cde1e4f2f26d7905569bde2a1f30dad294c583e65ec20aeca07cc21042eda22610f6d5bde6d6f217311630831f498f2176d061d8799c2cd96b79860082104e6f31edb051d8276c2c760c07054b9fce2daf30d932f1c8354c11a20b972cb0835c2f2f30c0106c9825c410f60a7b0f3d8276c3fb6163b0f6d82c9c2d4e0c6705cb82d9c1b2e084106a982ab42eda166d0671971e415260b23067a571e619c608550bc6531e61802083b07038210413d21718bc3cc2bb42e3a4a390fb38239c19ce0ae705568276c17b61fdb0b1d821ec12ce0a6705bd828ec1ae25a9904b852ee615da091d375c928e41a460aad26dc9a66415254db9be9c8a6842fa6306d052b8595c3cae09db05ed87f6c12f60897063d9ec64c6720d70b75cc5dc4178a0d930b299b6643e66173304b28231c198e1fdb0b1d829ec2ece0d71058485db2d9731fdb265cc281c19ce4b38aa5cc2594c973174704639e2e613b61fdb0fb39ace291731edb051d8276c2c760c073f9cc2b9cafb15f398fff9bce6907208d10b5f5dce62cf61e7b061d858ec9fb17b3984c99cce42ffd6b39850392ce63d2e57d8b99cc35ccad827620b19cc25c4dd221fe2be9cc3004152e0d9704ed858ec3db608970f3d8210412e21731059887f8ae273087d0b4987cf4152e09db06f3578e615da0d9306a9928e4172e1f97048e8276c3fb60b1714de528e618020d9306a982e5c2f2e1f9704ed82f6c3fb6087b064b85f6c410250e104b892b843fc5483986b89c0e610f6167b0f3d8276c1876163b0fb393f661c0e0d972becc2bb47a8269610b4985c64167a171ca5ecc7b043e2973d98691859f43d2563d9869e87b5287b30aed06c985ffc13061f9906cc8374c747965d9ae9087d0a8bb31771057685ffc13060aad0f8490764747a0d98a0ecc5dc4178a0d93055687c241aa61f990b6282a628db30ced04c985fac14b60cdb171483872a5b3082306119ad6285b30c9304498308cb9316cd985b88264c2ffe5f590ba187c6c2ce61f0b052d8336c2de279990529583662e8652991a5c87c6abeb30993137f85ffa9eb374b10b685dd6612fa384cabacd5c241b89675986c982d9c3f2e2ce10bb65ad66870246e0a5acc300416621ea1046c8271286b30d93043d829ec7e8209db0fed832cc172e3982a2acc5dc41a120889151e5a5662ee246590fed9134416121f2d06b8831ec3cf60bdb0b1d85c5c1b2e369ea32cc29ec3e2e1e9706b89bc64152572598fd685db2a4b3177105e2911643fb60a7b04b8859243c9209651f5e85db288b3177105e28231c16ce096506a485db2a0b3177105e288784c7321fdb053d89b7c12e2164904b287d1c198e0bdb0b1d82e9c2ece1ead0bb658e66178a0d93046387e5c46456d998bb894384b0a21fdb06b882c2489a1799986e282d14d53169998bb882a5c3d2e0d9704ed87f6c2c761edb04bd8319c16ce1e7b06b8825c416125a99b7488a1b2d5330bad069952a6618021ea1055854a662ffe1743069988ab43e355c998b518e0fc8a220cf7278c552662ee20971043d8276c12f60b270b53827c419ea086d05c65026610da0b8d0f7a85db2de3308d1055153c66178a7da906d287e94e0d26b18bd8cc35c4e7d20970b58cc5dc4178a0d930fff9f8643f9a082d04bf90b2418e61f7f2bb885c7ca2320ba30fdf87cc412e2796105c6544661b8a46e10602837bafc330c0105e282bb43ffe7c190fe4820a4185e0c73150087cbc2f2e577105ed8253c3f0e08f8be0cc2f14e9d27de9063985ecc54020b970bcb87e5c18ae09db05ed87f6c2c76087b0fc38325c2fb60d870fbd835c412e26e9139f487bdcaee253e905d182c7ae7d362e90bb854fa61b8a46e106029d1a2fbd30dc50fff9fba42dfe57710f8f9ca243ffe0ba3043f87cc493d30971043d8276c130e178714dc5fba6178a0d930fd982ecc1aa60b970fcb8276c3fb6087b060385f6c19ce42e904b858ba6f3222080a174c7ffc1b5e5ce986008d97c7a82283eba74c7ffcd1d25ec905e2831cc2d9a17beb474c2f1419da08132bb8995a415ba09dd05d197d04aad217b3150083734119a17970fcb820fc1c6e0b1f05ed87f6c16aa1f87064b85f6c1b0e5ca12a34555a63ffe66c8b2b4c371419da09930bff87ffc1c3a46e10bf587fac180a167304b987c6c1b361743041982d8c121a0bef05e285ecc540217970fcb82f6c3fb61f87064b85f6c1b0e746985b7951a61802083906578d28c577a16e91c5e82102e0d30bc505768364c3ffe0bc3057f831cc17fe5771064f9aea4119a167f29a48207ad7534ca905d1859fc3e6209711696833e2fb530ced05768264c1b2617ff0fff94724163a0bc304a985cdc15fe4d9134e4958a4c9520e1d0bf5859cc3e361f430ba1820cc14a60dfd0f9f87dd499520bff18ef87a5c7dbe1fdb065682d9c11d94ca986e291b84180a081eb254c2dc42ee20bc5067685ffc15ba0ddd0ba187c6c2ce61f0b04659e4a463be0bff2bb882e8c193e167f0f98825c410f609db04bd85e1c19f20c45046287d1413e2096f06f882d648a530a910b785e4a61802) (ReplayFast.packedGroup 6 0x17c3045185c4c123a085d0b5187e8c3daa0a1f052a8268493d1747585768245411aa0e153c3ad31e42e3958758bb882f141b26505904b2949641a92237d05628374c153209af2bdac300487b20b990b6083442b76b43d9125e83442976b177106e285ffc3de24b950f59826cc1b660d250f9296154936a1ef6a2dac5dc41a1208890b849ff52936b4bd5047b906d42eae5734a0dac20042d021e810647895043fee0a5b0f2d859cc16e61fcb040d85dc419da0aed10bd8f6bc2f860b9d070e87d742e3a58b506b887d441a124bb8ac5ac21ec18f60a7b0f3d8276c17b61fdb0b1d82e5c2cae0b6706cb91cd2ae6b7d353b9c835c28e6b0aed06c9983e41526171d3baa8a684980a3aef06a95f4d62ee20aed0f2887d44161208d1068492ee42e3a1f5d05cf8264c1b260dbf05298296c3cb6167305b987f2c1ae6081b0f77988d42f8628e1307c87f6c89a2165334cc588d610020ced055c827243ebe0e1d0694836043f824ff8a21ac2dc413260a530b2d8356c12e608f30bc585a2c61fd7fd586b8831ec14f60bdb0fed833ec16ce290306445ef56ca0a171d06719194297ab177105e28364c3ece08e73d028276c17b6087b0ba38259c14ce5c9106b85e7563eea4ad50fb38239c19ce0ae704ed82f6c3fb6163b043d85d1c1b4e0967053382dec14760d713348825c295ab0bc536aa821ec18f60a7b0b3d879ece12209db05ed87f6c1876163b063382e5c19f616c7046382d9c184e0d973baa8259490aa1f5135aa5dd562ee20bc506c9822243f0a332d0bb65ad562ee20d930584834242eda44d10b999d814a4116d558bb882bb41ae209710fa882c2411a20d0925dc85c7410fa765504ed82b1c2f8e0a970f8a98f642d25765586008364c3db6097b06339ba4410821ea104d09b1542eda166d045985ccce2716c5586b382d9c17b61fdb0b638209c3e2a1ed4ac2ac7ffcde7216fea42ac3004178a0aed06c987a943e660d5339ec85c74c1f20d3d043e82c8c3da61ed525ec83222972b177105e28364ca62a0d09044482e143f0a0d71043d831ec14f6167b0f3d8276c17b61fdb061d858ec164e1f6705cb833ec2d8e0ca70b8b82d9c1c0e0d9706a99c2541b267895148185db415ea1733384892454135d6c9585fb85ebc195e0dc506029125660fe42d8bc4ac7ffc1b5d58958bff82bac5f7e16eab84ac7ffcfe2a290306d750256767e0c00bf8ac7ffc15ea0daf22ac9cc54135d5715844782a3c1b8a090f0ffb83014acc14b1598af82bb2e62b57d93b1254c56cff261153068835dc11a21f2d06b8821ec14f609db0fed8319c16ce5209226852456101a0c0d070a8228ac22b0bc53d029889498ca17310f9898f94b7ca096530688364cefca1f5106b8831ec14f60bdb0fed833ec194e0b673ff296054155a1f2d06a987ccccbc958158600832242eda1ec10f4683234101a65e4bff2c364cdaca5c650f998354aefcb0d9328c2947141aa60aad2c1256f96118e41850fed87d4414f60d70b1f2c249c1a4e09db0fed87b6c12f60a7b3748835c2cbcb26030fba9d3941b2617ff04c18354ca38a0aad0fa8835c418f60a7b0b3d82f6c3fb60c3b067d8205c2e2e165705b38309c1912176d050885a34cb0a0a03065185f4ae9cb0bc506c98594c2d8a51850fa8835c410f60a7b0b3d8276c3fb60c3b0bfd82c9c2d4e44d107038aeb4172a1f5505f485c62d6cb0cb705b8880143e2216f0b1b2c264c2ffe0a5312cc8e70adacb0d9330b28594ca30a1f5106b8829ec3fb660d1226887cb41aed5165841185b4ac2cb0d930fff8354ca38a1f5106b8831ec14f6167b05ed87f6c18760cfb06538595c1a4e0e072e32958942d7d5c65a1ac82ab47b594c6585e28364c2ffe098304b8821ec18f60a7b0b3d8276c17b61fdb061d832ec120e0a8704c38251c164e16a7044b833ec2d8e0ca70b8b8595c118e0d2705b38381c184e096506229834486b2097524529fa941aa651c5055687d4419120e113352823d2fd4b0d930b29832cc89a20b8d0f96833d2cd4b0c0105768364c1aa651c5055682e043ea20991064487b04142216c1064c9a294cb0a1ed50b8e828f43fba7644b452c7d543e3148a5860082bb41b2617ff04c185a8c3e660d5305a982ab42eda09ad044682a34ba4a1f510644838443d8208f50f6a9961463855d25a61282bb4ec4a0b9f0f5f836fcd38a0dc505e282bb42ffe091d05f187d1414de1ed92f12c220c132660d90bff5d89611a2353eab12c300415da0d9306a9947142d5a0c893d2285b047859622585cb9084413b617313612c21ec12e14c25855690f14b04a0971063d8c7bce0495825860085cc43d1a40f8b812c300415da087b063d859ec86b209db05ed830ec3eea1edb0b638309c1082179532c285c743e2a083d0f6a50f1615da08d106b8831ec2cf60bdb061d8329c2cae0e073d229a7162e3a083d059e85c62a38b0c0106c993e1412e2087b063d829ec2cf609db05ed87f6c18761edb069d832ec120e0a8704c38251c144e16a706338385c172e0cfb06fd8389c194e165706938381c184e084106a982bb43ffe7c4535a285afc11a216ad3d2285c7410aa0a6d0fc65ad1615da17ff04c182ab486b24545064482344a20a08550b8e8be44e30a08f4a2a2c30042ee217ff04c182424d48a0c9923229441410aa16a106d082a0cec8b08d904e2820e4ad114645919f9e9165f221f2307065a9162ffe09830488823d2a48b17ff068182a543f697c458bca944143f1a16ad282282f143e8a60d10576996142e3a0b9106f482e82a08b404504e2581161c2a171ca022c2bb414da658523c285c729f0b0c010b9882104e3c20d76a3c2c2ba445017b8586768264c19860ac30b895ce1610020ced04c985ffc2eca1f650b4f82b7c13be20ef0fda5961615da2f910f6a821743f3a3aeea4c2c25f43da971858bfe8d5b2a30b0d930f999ba12830b0c010ba38b204118d6e8585e28364ce90a0971043d829ec13b61fdb059385a9c118e0b6704b2832cc171a0cf5306887cb42ed97485860085dc43ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x223ca01ec30042ee209750fba937341ae209710f68977741a62173104f882dec3fb617db3a588210287bb0a5306d185c4abbbb6a1d25ce95574f9ba225f396e830042ee20bc506c991d742c920e31282c9496412ca0dd30ba387d1c13b60bdb0f6d85cec13760841132f8270410b172dd8bb882f1412621f4516745f376178a1ea5060085dc49eba475d0f24838c4daba09db0f6d825ec108209c1172187f6c118e17a705b397c429ebb17710498823a4618609f0a3aec30042ee209f104bd835ec13b60bdb0f5d85eec2da20b8105585b5761b4e096730265d5761bfa16d2aaaec300419a26a5d071897fb410820bf50f6d8376c147609db05ed858ec180e17c706e382b9c15da47850b8e8295493096a5d860085dc4178a09f104bd835ec16f6177b0fbd8276c17b61fdb061d858ec180e174704b385eec2d0e0a670bed88204160e0c57042092a6419425b9d15c8825928f3b1673048d85f72b73b0bc528ce8364a973b177105e28364c833a5c1d3346827c412f60d7b0fbd8276c17b6163b0ba38259c14ce0c5704b2946762d8a6dcd133e506762ee20aed06c985ffc1306771d0f24859241492589d379685db412ce0d6704ed82f6c120e0a87070b8291c19321759042283364127a1653054156276178a0aed06c985ffc13060965282c85d1c2ca609db04838867aee3b0c010bb882f142ffe098304f8825ec1af6177b04ed82f6c18760c070ba38369c12ce0abb0bdd85a1c1a8e0a67048b82c1c1932761d04b287d142d8a0ab1065092d648f0a0a82bb0ec2f141b261ea53b0690254495a176cb50ec2f147b220a770f5b9ecb43d4a77ed38d6570761b26781d136f97fb43fb60bd30b2382112f03b177104f8825ec1af609db05ed8311c12ce0a67295657fb62ee21e493f3089b7aefdb177105e285e1492da0cd1277698fb413e226df0fed99d62c7db0c010576825ec16f6177b04ed87f6c187617c7045382c5c2fb6172706738210415ea09a13a3a87b543fea085d045153bb61802177106c9879b417ea7f6d04f8825ec1af60b7b0fbd8276c17b61fdb0b1d85f1c122e0c9706ab85f6c41020c5704208354c1342556d0f6a82acc5e2217e2bfb6c300415da0931071889b7c10821fdb0f6d8376c1a2e0b5715518276c17b617c7064b955b4156617e3069e8bc443da9556d857685ffc130616831788878f43da9496d860085dc415da17ff04c1961b4ec1a0da705d385e9c3f4e09db05ed87f6c1876097b04838271c3f8e0dbb045d8321c142e09f1054c85b444cbe0e3104e0837049b59586d860085dc415da17ff04c1916b43c920e3133ac85db43fb6096706b385f6c178e082704ed82f6c108209070f838205c158209c106e082a649b5b17990601824743f3a6c0ca2d6c5dc413e2097b04ed87aec9eb171ad8bb88364cb95a09f104bd835ec13b60bdb06238369c12ce0a6729569d8342eda166d0b2982112a55b0d9304228594c2e5a286cae56c5dc43c920e31345689b7c3fb6164705b38e9f4108968ad86009bcb42eda096705b38276c3fb61edb32965bcb61b260bd33b068211410ce163b0f235ecb61802177105e28897c8a5a09650ba38231c13b61fdb0f6d825ec13e20e313296d04c41081452d8bb88364c188a164904f8825ec1af6177b0fbd8276c17b60c3b0b1d82cec3d7609670ff38299c160e0c57054c9b7342eda0c2d2dda82ebc2d5e4f590b968354c521a1fd30bd7837142ffe0db3364a97f34805a4ff50f57500b61b8a1e85065757f362ffe097727fa837f43e861f1b044d859cc12e609cb051585d6c2da60d1304118284c58ae0b6eb6e6d52441b254dcd8bb8821ec18f60a7b0b3d8276c17b61fdb061d87b6c1976097b0b7d8241c150e09870bc38271c164e16a70fb38385c112e0b9704ab85cec3e0e0a47065382e9c3dce08170b8b8231c16ce0e070613827c4919a1eb732265233618020aed06c9834c410da176d252699a342e5a237d06a99d784929a287d042083344122a4d4d0b8e883fc6b220b112aa6821743e314d4d978882e543da9554d857685c7441fe0aa904cc825f42eb9494d860082bb415320d9105c097f442f2a0d110f71836342e3a16f50f6a831743f3a1799042252936178a0d93067a95264ec1a1ead06c6825942ca60b95046282f8ac89b0bc5057a9f234e31a404d2426c2b14657e09653026dd8342ed9404d85e28364c15320a7721c69416412ca525904628374caf6a0baf3846837142f5e17f9055750e36178a1ea53b0685db418da083915de823dc1b8a708d2c86830142ff20b6eb8c6c3714178a0a77334687a94f51a085f0b2f96dd4180a176eb346d41642e5a5258bd46c2f14150a1ea5047b83714e11a1f252b0687bdaf91b0bc506c98f6441b6e0ac5195f8a1f4554609650bb68594cca1a760cb846c3004178a0aed06c9961d4150a1ea52dba9c434b21a0bd30f369d8341aa6650d071882d242f5e16a13a3a87b5410722f113c7a85c7410ba0a0cb286c300410820cd1390656436178a67590bc285ebae21b0dc505e285ffc1b66560d3b0699d642f0a09aebb06d4c441b25560d86c99cfd4f7ea0d5333ac87f4c185a4c0cb906c2454141a08a305768247410ba6c0d852a87b52981b0977057685ffc9fea0dfd0fa187c6c1136167304b985d6c2da617c315e3828343eba6044a7fac264c2ffe0a53052d979847b7d7bf586c98274c17a60c0ca5faca014153573f5860082bb41b260cd1041c821041c6278f504228594c16a609d305e98aef42eda1ff504d68cafc1c2a171d0fae9dbd499ea62f5059f5dbd61b8a0993257a8f6fc14a61e4506a287eba95eb0dc5068f8291418dd62f58bff933d41a3e0c6f0fd19789299eb09931edf8294c6dde5f59294c5e3d618020bc50bff8260c2f0a2aa3192199d6418da1e910b5082a8417ea1ed50fbc8bc442fc65a88adbac300416e20dc504c985ffc3e0a0c850b2f85e7c1b3e0db3114f82e7c2d5e2aa3273a831b419a20841071882d242e221e911eb6821bc47621742a73ac2f142f0a7475060082bb4141a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x506306c99ab8c9f460bc5055687e14c5c6096505b882f142ffe0d7d37b185ae43e8a63611ec882edc3fb6174324e19b3642cce0b67290487c6c2de2090d0b3985dac13360cdb2a618358ad5c70d93045e9de8cbec60d52b171c2bb42e8e1f4704638331c13b60bdb0fed858ec18ce1f670b2b87a5ce4221767317c85db42e3a0ce30b3657d8ee2c66f638576992e4e6f240a339ec85a4c3d265f23059187f6c2cce0b6721a194824151a0ce30b8e87d9c1b6e556384ed8301c158e17c70f8c87b543e521f14b8b1d8d84c97273790fed8599c16ce52090b7185a4c152e099704ed830ec3ece0e0732d15298e16e21feb040d825cc16e60ccb064585d2c2de20899054883562c8c765230fed8209c2cee65030f3b5218e2cee67a32831c3114c0c70bc506c9992e412ca1f8527d1c354cef470b972b6187e5acf475ba3365c9948af7473261047656e8e12ea49a3054b87a5c132e09db0fed830ec3db61f6704639d68e1c0e3d4132d1d028c6cbe79a3bbfe85c62b3470e1d04fe8d58293470a7706c997c8c3fb61f970f2b90d0c1aa609ad33515da8e1b8a5aa30bff59a8e3d6e3ac939519328ab54708a51b188e9b42e8572a3845e8edb42d261feb0b51825cc15b60d32a651d628c2ce60cdb069985a8cc1460a92ac51c5ffc3e361e430b7e8ebbcc1470b2306bb5028e152e40d1379157c8e140e42c2b791c3004178a0aed06c982a5c132e09db061d8251c3ece0b9707038354c2e321f190fc282594138a7523867482ba4f7f9652392c18364a8a470a390bec5e48e2ee20bc50bff8260c16f61e87068b827c415060ac50fac5b88eef860bc4a711c2a5c1b2e09db0b1d87b6c12f61e7b38a85a88e16e20dc50b4285bc4175a6a9906e896b0c18c667c2a611c2dc41b8a0ced06d185c4cf33216f10b4285f64124665431e8185bb42fa20b68afe1c5db412ce78b905b35df0e86860ac5155159f0e10020dc50bff8d8c41ba216a50624822441b027243069482d442c7217b10b30825041b2a179d0fda827f417a969c38f24859b2938717ff0f859c30c2ce609fd1ac15fb0e14c65ec38bff85c0ca1f14ec384bd82decad8709db0fed94b0a8d871f7528415eb0e6cda0db6ad61c33b42fd60e1d063196012a5870c07054b90b0e19ce57d8be61c5dc44dbe08d104f85330e176e74c386ec82f12a9870ced05d69aa64152209dd0b3a5a30ee0725a4304b85c30e19da17ff0f858322c2ce60b730f8d8206c547d774385e2880b4868567438fed85f6c47057b438bb885cb42eda086d04f8823448b6a7a44a1a1c5dc41b260b7b05b387e5c13e2232d0bb65950e1b8a0ced0bff8368c3c8a1e790515859cc3e360b9b0fa185a742e256e4386e28c5043d0a089b1b7e833b484861738ad21c5dc41262309131b05c90e18960a2b05b4829e284870b9d045c5f10e19da09930bff8224c1926169d15e3820cc3c857843bec183712b0870b2910bd5a10ea0860bc4a421c2034191a1e70a821c2f6417ed6043860082bb42fb60a0704138339c2e3a3cbd053e827543f2a173d042082f041631738386e2827dcbb0675833ec1c7c94c6055d8386e287ec42e4a0c70bac1c5ffc1c160d0b0585859cc16e617730bf58326c18d665d8b0c1c37141c0a7c82bf41c5dc4ec060d92b741c30042ee2709139089b8443fb6097106b882dec11a20cd12941c27c41c620840a141c7e5410817c83938c9bf0464b16c83ba0187a4a9907177106c982dec16ce1f971a7087db42e5a1f2d33015c20e9a0650838bb88877459ba650306b8825c43fb60b7b05b38d3843eda0b090f24827c2d6070b950bca85c741a2a0840b181c3714154a26ad052d8906467dd4d03860087d8415c20840b281c339c3d2e7202bc81c5c74b207177106c987d9c19ce09db0fed8259c16f61f971a7087db4ec070cad04569980e59c209f0a301ce1b42e397a038514838a41b020869070e5c80e15da7403390887a4c13aa0dd5069e825742e3974039df682bb2a8070d9d070e5900e10021fa1053083602b00717ff3d9c837f4da41700385768364c15c608e33ffec5c741a460d52b7fec7e3c2c9a0cbebbfec300415da1ee90b749eff6e762171cadfecfb7c58221fdb053d835c47fbe3b5ea1fed54f467da75fd0f7b5b7f6435e74bca6fec7d742e3975fd86e285ffc1b660d7724fe87adc637a68fca4fec5dc4e3c258fd043d829ec13b61fdb04bd8349c16ce2c1104f8821b47d7d7afd8fa185d0c1bfa5f58a57ec264c2ffe1f1b044d859cc12e60a5b0bad8294c1bfa5164aa7ec78fc189a0a7ea27ec28fc189a0c7eac7ecc904180168fd86e285ffc15ee6abd38be82764f6fa08772bbe8223ce7420a3eabbedf2f4121e449505775edf610020ced04c985ffc16ca17650b4f82b7c12be09552fa085eac10d60c6b0b3982dcc2ee60a5b064d8216c6e05717d8400833b43cee4c7d05b285d942d3e0adf04aa85eac18d616730bb985dac14b6085b06498224c132608ef04119ce1418660a52a63ec21dca8f9747db6e682592a8fb7cbd06e285ffc3db208250bb88f6441b6e7bbd04f889b7c617e1fdb068387a1c1a4e0b67068b8dafc58217bbd860082bb412f60b7b04ed87f6c10f60c070bed8339c1ae20971066887b44108220810fe085cc43d421fb705bb838646b7a1fa3045482e6c2e3a16730fae8312c145623bea35ec294c1bfa082312b25aaf61b8a0b25060285dbcaeb208ef3e5ec2004e7420e012b8a532f63fde74bda29e82002a97b44bd064a942f2897b099306498224c743e082304d188662a17b0801067685ffc1736085b0b3985dcc2fd61ef306358255416aa1ee50b72835841c3a0a2105d18340c6a317d3d8610828841af16d3d86fe9ad629a7b1f1d0b8e5d4f618461712aa9ec32dc15ee513ca29ecd87c3e71793d85768281c19ce2e4323c289ebaa27b403d160887f6c2fb60dbb0fdd829ec178e082706b8825c4e87a0c010bb8833444dbe084104f88268412f616d504ed82fd45ddd743d8b688300417020dc11e5e85b5414aa0d310f989ba447756) (ReplayFast.packedGroup 6 0x5e2b0bd5821ac18d671210b3982dcc2ee60b252c59578ae1b8a43330bd094a84114a0b25291585adc87a608cd0bdb952f416ed522ba2199c6cc8ee5422b840083714969617ab0fd5821ac18d671210b39825cc16e617730452832941c4a0b251ec8829cc3e16176b06f5902cc1be6098b064d82c2c10b60db7201987c74f8861ef737658f3442ce20a7122e585a541b020b510bdb5172e10020b7104c987ffc10ea0c75071985e242de217ad04a889db2dd970b710bb885adc179a60d3163087f6c16f61667246588e0cc1664bb506b8825c413e21e510544879241c6216f10bb693fe4185a0c4113345232e178a0aed0f6d828ec13b6163b054b82b9c7a82171d0b4985d8c19c62aa3371182b14db994b4b86e29f92c164a73a106e29352cba9716b736a5c20142f6d4d4b85e69834c3fb60b7b0fcb9182c1b8a60b339bc835c412e25c5104fc85edafc970dc5067685ffc12ee7f8b04d9836cc194a26ad0f7b9d7cc2cb61e5b04b982dcc3ed6081b201983874af6664b30b5b85e84179a4ec33f85982cce6f2359f06b8825c4dd220b76bfc5c371419da09930bff977cc114a0e251ec8836dc9a160a730f39835cc8ee6167304b982dcc3e3a1ff3070587bac3e360b9b05ad87dac3cb67e8b0f7b8324c2d3a618b8fe1883bc3c857e8bb14585adc179a2c61306987f6c16f61f970f2b973cc16aa0c9506bb9422c16ed628bb38585e849fa67f0b04aa8325416ee1f4d265c87f6c16ce1f970f2b9422c1aed708b848883222a117177106c982cb4d6a57f0b8f2a835dc10ea0b2d0566826b4bf85670b85b8833b4132617ff0baa859c413ca1e9d06ce8790c2e060a5316348ee629a1708013e059042c79a25bb30baa82d5481663a190b39836041c163672a085c5adc179a60d30fed82dec16ce1f9721059182e47061edb051d8276c2c760a9705739882efc660d76a105d33cc2ee17c0b8f7b9aecc2d6e640b0bd09502e6d7a43d2b205c5dc42eaa0b55325982b94192a40b305bb859cc119a0b9b06bb90f4c19260b2d11c185f0c3db617db04ed87f6c114e096705bd838342eda08d11286577cecce675f32af99ce82ebe7567323b9557ce19da099306c985ffc2d6e0bcd306987f6c16f60b670fcb82d5cb9e60b55325982a54192a0e1d20d082ddc10360e03044185c0c16e60bb70f2d9f74c91215cf38bb885e8499e760b325da825c413e21e490bb682cb41aed68f38676829cc1ae61f730b3982dcc11e61f1b05cd8796c143608932e19838728ee76db306765edce10020dc5067685ffc1bf24e732059859cc2c961f1b0ba1896c41a060e1d0ff58286c12e608f3052587dcc73ba175505aa85a541b021f690460820629ce756731cee992caace747b30bff599ce16e20ced04c985ffcaf6640b30b398382c11561eab0f8d87d0c2e860d030b818387410360a1b05b9823cc19161e5b0fb98d8c414a63cd10b38829c415a626af1c5885bc2af6717ff2dd991ecef6721efd369056ece79a264b2b5d9c33b4e36640b30b398382c2f5679b31e689b6ce3ce61f7304b9823cc3ed60a1b37995e6ce100216710baa87d045a3171b386768264c2ffe16ed2959859cc2f561f1b05cd8324c3f86169d06ce8790c2eaa17031de38f342a5670a731e68992cc10d60c6b05b985dcc1936085b3e21592ce100217552c1082d52b167176b20598326c10b640333e21582ce179a7038a059c33b42ed617eb3799d00cc1c394f33934c8790aee670ced0bff829cc3ce61f730b39825cc11e60d6b0fb58286c826543338400833b42eaa0b550b7287b94ffa555338bff9b4841bfa09930bff835ccbff2762105b98240cfb414133a0199668afc670acd1ea09134adc671f4304fe837f464fd56338bd5821ac18d6167305b985dcc2fd60a5b064d8216c112660332e19c33b4132617ff056e87a8cc7421e42a219c200479a2175505aa85b943dca3a1906c0580cef8860e1ca019d074c2ffd7fd38b4a9bf4abfa74bb521fe5bf4e152a3580a7e9c2bb412f60b7b04ed87f6c180e0ce71ea08d97c2e3208a9103e58f4eceb209f0a1e9d2ed4ebf97dd385e287eb42d8a1f6305595d74e2e5a4920aae9c2dcc19365ed2a2e9c2bb4c086097d05ae8375293a71fdb160887bc4a9266522a0e9c340c152a0c74af69debf42ffd6ed3bb6982f129da77cc306b85db4e2e0a5082ab69d2ed4aa7966d3bf4187db28da71e4b151688642b5a708010bf58286c2ce608f30b2585eac3ee60c1905aa9b544603974d3b291827c2a9a716933269da34c3d2544d38b499fd4c3d2558d3846894a0ad1a70aed06c987d8c19c67ffcb069c5f6c47064cb8bfa9c2bb41b261723059185c742ec60d52b3a9c20041a6a173505a082042d6a7176d043687eb413e20d53148182c8c51215d5385768339c3d2e16930f498338c4681455385b8837142fd6081b0b3982dcc11560c8b1b188a812fca70d932b098594cd4a54e5385b885ffc574217430b7887c6c152235e0b529c5dc4178a17ff047b821dc15ee1e770bab832dc8226549304ba87dd412ee429306fe9414cc9720d7d3dc95414e178a0d930f5285b143e6672110fed8341c110e0c170fcb9f44af7270965054282e1411120dc506c985ffce6f24cb90fed85aec1a0e1e8705b387e5c193277550bb685a4c11660a9704cb9025413b60c3b05db87d9c1c0e08831b2f85c64168677fd0f8d82a6c3f6e16730bb9829147bd1429384c98294c1ab608f30b458d8c4be2554938bb882f1459ba65030fed8231c2cce0b671a7087db411121fad3a3e57c4e178a1f75325c932e43fb616bb06838221c3d0e0b67060b87e5c9a261ea50b629f44e89a20a9922ec836da9a27177105e28364c12ca0a8505c282224508a0c990bb682edc11664094a089c2f147b220db7325c85b14ec270b8504b25584e1b261e77325c9cde49972481306be87f6c3d261f9730518354af82709930bc987e4c10a61fd305c99218cc8c609750b3b85d5cffc54813854b8265c13b60c3b0fb39d68affc717ff0f5b829dc3cee0cb70fba825dc2e06))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1742a503d226c2ffd7207860082bb41baa6b0304ea5f01e2ee20bc506c99801c2f9a1fcd34039cbec16da0c6521fd5a01e178a1e65043290fec1ad9600785e29bfec10ca5afb12605bfee178a0aed257d967ec18ca0a7d04be9e40ab7f70bc50f648341412e173fbafbd95b4aa7f717eb052d8f0fa87f75c3b05b35f7ee3fb608c70b3382d9c58227fdb0fb6917ee3f5a62eabcfdc7e5cf5f559fbaedd952ec54020b970fcb8276c3fb617c7067391ceaddf716d50be38209c13b61fdb05cb9ebee5402793aad7dc25ec9f760b7aa57dd52ece1f572fb8bb88364c2f9a1fcd0fe7835fc2efe173f0bb687dd412ce0b6704ed87f6c3db61f673fbd5c3eebef6793b2c8187f6cfef708273b9d57dee80f60bc4b7bdcf0fcec414f7bb069992e49d8660b339bc87f6c12e20d710bd38599c16ce6690b1bdc5fac10360a1b0b3982dcc11e60e0b064587dccb7d5457b8bb88364c2ca608ad34e185db2e2f70c0105e282bb414f6080705038339c3d2e5f232870825c42e3a1e9306ec8357416321ea10bbc82fa2c4f70bc50bff87ffc3e9e1e9f066f85b7c1bbe0b5f05ef8363c177a0d0504af87dd43dc25dbb203dc599454020b970fcb93eee13b61fdb0be3910eacf770aed06c985c8c16462c6cb5ddc2cb4102a08ed06ea8e2b416cd43bb8fd6821b4e9a55dbb8fba9640cf27654bb0fed8209c8e7545bb86c987a4c2d260b231996526ee2ee20d930fd6821b41aa609f105918ebbadd771edb0bed828ecff2209db0fed858ec152e1f9705739934ae5770b2d3dd19f8cac5770b2d040a87fd2f9770bc506c987ecc17660d52ba5dd8ceca97717db1b5c87f6c16f61f973f418d382917709930f8d8326c2ce60b73052d87e6c87b96f3b840a8eaf4eec1773b857698ceceeb2473b860082bb41baa09d5060a82854a67742830b8e58cee90760c00a19dc7c2c6a4616731d115b4ee9a061f750bed87f6cf275653b8bb882decc7a5793b85bd82d9c3f2e66d31a705c4ee2ffe0bdf05de95b4c87a57e3b84c985ffc2ed61f6b0b39825cc3e36165b3c1d5e8ee2ee21fff04d685eb42eda0a891616588ee1b260b670fcb899f2b8771fdb361dc209c88754c3b86e28264c2d4a28451948510ee8ba62e42bc1dc5d0ca6c21f42b41dc28b42da5483b847085b841081503b8b398346ac07758eb11c1500ee3ec60d52bfedd948c58215fdb8f648fa74e1054fdb84b382d9c13b61fdb04bd9ef6e14f67a1aadedd900c183241db050c5cf6e19da17ff05d48220c79020e1caeedc7b6c2fb60a3b04ed87f6c2c760a970fcb82b9ce8066e110f499fd4cd1a67eeaa0edc200414e216710b9085d041b0176db8fff8353c2d3e58db0fcf5eb6e14ee1eb7266d5ab6e12f60b7b0fbd8276c3fb6163b054b8339c18ae7e32a66dc7ffcb1b61f76aa6dc21ec3ef67a1aa26dc34ccf1b709ad37115636e10ee5b5ab46dc2f642d5d48db867685ffc2f56086b0635859cc16e617730bf58326c10b60e1d121485d0af6b73ead150056d6e196e0bc52f8d85e8418ee3e1d06e282f142ffe0ab7067b85bdc2eee1f570b3b826dc94b61ef706d99916c2d6e1ec90682946ac54020b970fcb8315c13b61fdb0b1d821ec3ef66a5bbd0d835da94b70bc505829f16c2d6e1ec92d4d5f16e1b8a3cd12a9983294f0b5745b84c991af42ffd645b86e2838148135785b86e2833b4132617ff1e68821842cc20a730f39835cc3ee655330b39825cc16e608f30f6c827cc2f560d6b0f8d85fcc3ed61e5b050d9726c2dca1e55070e8340c3c860dfd049a820d414a677330fda82eb42d21619b85b885ffc886a17030f2187c6c2ce61f0b05c58c3fa8d3716413d4dc790415715a9b85e2831cc179a60d3325c93b0ce6f2177733d55726e12aa0ced0bff82a541c3a09fd22d5826d43c85589b86009d48c15d9489b84fe9b4f2e137080106b0892741b01409b9e689c6ccd1e55f1b86e282f142ffe77ab0b6c87b64114a0ca50592969acb4360c650bd9831cc10e66d1b210d8797ada370d933e0d82adc19ee16f70bbb87d5c2cee09b70b5b8354c172e1f97062b8276c3fb6163b043d85f6c3ef60d7711c19e86e2d9a4ed2ad0dc2f14ffd60d0505829f06c189e421bb0d590ccaf837401b060f9206c866617ab0635859cc2ee60a730f8582c2cd7d5481b853888c741616279122195006ec35641aabff5d0ccc18d661ab0bb982c2c2eee16f7067b9f7aaf7d70acd04df56fae14e26beba6f5859c297d70c010bb8825c41ae25f112c695f7ae18ee1f5730755b7ae159a0a36a6f5c200416e20d5105a88e8a28bd7172d059183832b3d70acd04e75a7ae159a170ea4f5c339c7a825d52a8f5d834ce6f24ec32bd55fbae2ee20bc505bd8341c3d0e08c70bd38599c16ce0d17367598bac13e252eb85628cafac5d7177105e287bc4170a747cb675c2f141b266e230bb68594c2d8a76130f56563ae2fb63ead2d55523ae10020b710fe88bb22c1d717ff04c182adc176e0db70b3b826dc3dee596b0538835dc159a636b0fed9cdae1a4e08f5264158dae19ce1e971ea085a4c3d265d530b9182c8c16ee2a6d041887edab2d717ff04c185adc179a60d30fed82dec118e0d270bd38599c16ce08f537559232c3cfa209cad35c2f143d921e65043282adc19ee16f7063b85ddc3eae167704db85adc4982097b05bd87dec13b61fdb0b1d82a5c19ce0c5737d5986ac9f556faba0d593eaec4161ef6bbd5dc484866557abb25c99eae3fb617a705b39baaab7570bc504c98364c2ffe16fd06fe8294c3fa62aa337118354c3d4a1e6d059185f4a8b570b710bff827f468823561060482042a357540b0b5b586aeac660ceca0d5c5d54886616e534795baae1802177111c1982cc976a09712f8894a0ab5571edb051d8276c2c760a9705739f8ca855717e9065b972ae10020dc505e285ffc156e7b2b0f7c83414160a16b70f7b836cce366252f205991dcc2ce63cd10f5585eac2eaa4333046087f92f6570dc50bff8260c84561fd5047a8249c1a4e09db0fed87d9c172e1e97310587bdc1b66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4904f85975e2ffe53fb0ba15e75e152e099704ed830ec3ece0e0722d35875e133e76db06cf5fb5ec676793caf6bd4bac17896ed78bf58286c2ce608f30fb99a99a8daf09b7043b92b5ab5af0ce70f4b9b20a95af0cb7386b94b5e91ae16b6b16bd735c3fb617db306b5735e118e0b671a7087db42ee20bc506c99ff6c58220cb315415235eda960dc4b86bc2bdc11ee40d6b06bd8cecd87540d7afab85adafeaf0bd90f4757d5ec4ae17a106e285ffc2cee51570f7b836ccbaae16d906db9f7ecd8761e771e6893b9c2f6d5d57a8e38f3443cee71570fed8209c19ce565730219fb9c1a2a0dd4b8abd320c1aed5157aaf39eb0c87ce4cb90f3b87f6ce30e79fb04bb5595e180217db05038209c19ce45d304209fb9cf28e0b18b12bc37149f2e16d90452832947b2273670b3b9965c3dee43e70f3b9331c12ee59033cfd87f6c3d2e72bb06bb57e5e157217b6b7cbc5e8c5b2d4f97a0cb8371419da09930bff87bdc1b6665971b1887c2c1916168b0b3982dcc11e61f1b05cd8206c1ab63daab2cbdce1c2f6d4597870585c2c655e167304798316c192630af15e35065e1b8a1677348b82a94184a09251b1887c2c11160c8b054585a2c2ce6097305b985dcc11e60e0b0fe587c6c19960bcb040d87d2c1ab64f172f8b8a28497ce1fdb2af38209ce7ce633b328157c5e998655e7338b53c5eabce7b17266199c5e87ce4c470f3b5ec5e51424be70fed8339c3d2e3d410f4985f0c2f6e0b51063882ae411720d2910d78226444420db90f2c5a45e16e20dc504c985ffcabce17b73bd398decebce26ad2df38382c12160d0b0b39825cc16e61f0b06a58272c19b6082b064d95f9c51424be70fed8339c3d2e3d410f4985a4c2f8616a31a3785f142d0a1e850b788294c11321f0311f78d9baafcf17ff266190f9c888e1e76adf3c29c4a7ce0d76a5f3de7ec635973e7b6e3879daa7cf4c830fed98daa87cf1771319d9274cd8756de785ec83764115d75e7bac38296aabcf0a3b10ae882728bcf0b9b062d859cc11e60a2b0b859bb9cc2c161e784008790479397ee7bbac82bb2bdcf1fe107045bb9e3c720870a773c35cc62c246a6ab73c7c6c1936167305b985fac3c963deca573c338cdd7572e78400820841c421674a173c5dc413e20df13e099f94a99cf0c93296c82bbaa9cf080106e285ffc3ffe37cd04419ed9caece3c9d0410828841c42390105ac859d4128a17acabb3c200412820a410f9a5ed9e13261f5327fa90c044031736785e285f6c3fb67fdb160885b1453056d678b3982dcc14e617eb0f259900c7bd979678f6d85f6c147609db0fed858ec152e1f9705738f5043d2670030b495d99e2ee20bc504b28a40c13e2086d05a45a99e10020e0b0bd5859c42eaa7f8712585f19e2f3609730425820ac99797467af4399a9c1926363115648208c47e23f6f19185c19e2ffe25b1044196a9a80cf63270f9292e9abf4f177104b892ed4b48d77a7845582aac2ce60b73053987c2c1a165beaa5d3c5ffc16ea71212f5358e9e3fb643a78bed9f69e140e0ce722d35b69ef9760964a6d3dcd1c1b8975a78bff82dd4e24269a6a2d3c5c64b1361f18acd3c2d4c14a569a78400833b416aa175536e382a543e827246af53da09cd14e0b550bda95e1aad4f70a72e9359a9e79a27386a353d289c13257aa7b4609bf1ab54f1f1b0b398312c1a9608cb053582f54c5420a95044c8cd82994f0e1d0ff58206c12e60b73056d8796c665168a7b41393e1cf6e570a784308f3443ce60d730fb9825cc16e608f30bf987dac3cd60a1b05ea82dc419da17ff05ba9c6cc8c4d632786e285ffc13b25bc6ae93c200416e20ced0bff82dd4e36660470b3982fcc14d6176b0bf582f541c3a6bb3292282a543f120b550b48831ac12423f6ca313c3874d76652450fc485a42944f0a730fb9859cc11e60b9b050d8324c5fde30e8a613d7b1ca84d7427846883222a84f69c70bff5909e180209713d8c9609e3d420be8b413c33b42ffe39dd273987dccec427fc784798340c51d96fc7867685ffc11063fa120d0992cc44fa26acade3c33b42ffe0b753890939cc16aa5ad335105f71e16aa64b335105b71e10020ced0bff82dd4e2427b472bd99bf4c16a969c785ba9271ed70e62c72ed05471edd8e0ced0fb988ca471d95ec7923e92d02dd8f0ced053987dcc2ce608f30f8d82e6c143608930649886ac2d3a3148b163c33b42dda0a95246d82d52d98f0acd05cf5331e3faa5446ba63c37742ed154c786e282a946c623a6d25a35631e79a20a7306b987dcc2ce60b73047987c6c3cb60a1b3ba353d1e11d26746bba3c5ffc16ea6f7ab3a3c2f143e8a08f8bda3c5ffc16ea71213fc352d1ecc8e17feb9a3c2a944d5a0a5b0f2d859cc16e60e0b0b25835ccb7b5554785e2835f4160a1692bca3c368413a95947bd2382f12d28f17ff06ba954ccbda61f1b064d859cc16e61f0b06858792cac8f36312ded5991e1aea5ed2a323da91c43dd7a478582952e2b48f164904f85a91e1c4e4a479190823b2e48f0e1d2923c5fac1036167305b98382c19163718a623c91f4787e76a2aa23c5ffc2eea7adaa223c2dd4eb0578478bed8281c19ce365f1ea09626c2e316047870585eacf3657f878bff82dd42d2a0b54a7c3c2d54136a5787854a90682cf0f177106c987d34674d5b87a475829c2d70f17ff05ba8c1fae70f09932f4398dec192638d304118294c575e75878f2d8356c2ce60b7304798382c1ae6168b2df55c61e2ffe1fd50bba85d5cb1b57e87a96c8324abd0f0dc505cd8316c43861673047985d2414e6170b16f75aa1e13262c6b15d582dc41b8a099305cd85e6c3f360c5b0b39825cc16e608f30f858272c1456175b055585c2c6c625b070529879141b4616a50b4285bc41ba208712291879e2b60f0b7106e285ffc10461e8506fe85b4c145a7b88ae83c30c4132a170ca683c371413260a5b194891b628a0f177106c982dec16ce24c10be687f341ad9610785e283414e7f57e0786768264c2ffe0b9b0fcd859cc16e617eb052d8326cdc66) (ReplayFast.packedGroup 6 0x471f0b51836d417aa5d071ad8859aae13f08010676829ac2fd60bd5238f8250412aa0a95070e87c74863d471f840085ffce136169504108abfcb956631f84419330a863f0aed06208279412aa0c9505bb9e814f7a9651fa48f8e77414e616730bd59a09a923f406706e25c47ef3de761f047b87b843cee4cc704bb952ec4705761f85e283414178a441f042f9887c3faa61d737699a36cada5621f86cf9e7ec3fb60a7b06b882e7c165a7cc31dd5823b2883f501f340f5e07e178a581f85ec82ebad03f1e7737699eb0cada5501f8b2a823dc8fde5bef260057fbe2ee21edb1a9e8dae413b61e49361251fbe196e4def2df7dc61c12ee59033cfd87f6c14f60bfb050387a5cdbdf52ef06b8537be1b8a17ff0f7b836cc968249c6bcf7c2f142db23d9106829735ce6ce1fdb2b77507be12ea4be70fed85f6c104e0ce7237755bbe47064cb92fe951bbe2ffe167704db88fb4435a773b04bb54bbe18020bc5057697c8c17b23d4138bd85a4c123a0b3d058c827042d5158ef8f2d82dcc8da548efb35787be415ee080106e282f142ffe496f04ec82294194a0825043b832dc2d6e08f7048282c143f6e1ef70bdb9d6dc9dce252f33539ce1cc3ce0c210510821c48bce0b390649525bebf5e097525f387f6c2fb60827067385adc11ee0cb705e2821dc2cee09b720d7951bc120a0b050fdb87bdc2f6e51c735439d19c12ee773b0f3b551be2f420bc5048282c143f6e1ef70bdb9471cd50e3cd104bb9bfec3ced5faf847b821dc178a0cb70b3b826dc2d6e41af15cf87bdca38e433b1b18824143f6e17b73bdb9aa1ccd4e17a104bb95abc3ced45af8bd082584c8061e772a99825dcbb761f752757506be1b8a0bc50bff836cced5d4eafac819d00aed5f0b050f7b55abe3eea6ffab357d1b5c12ea68f70bd0832dc11ee087706e2972bc114a0af73b97572be15ee54af0b5b532be19da209f0bff552beee5e58c70f3b87dd4a98e0976b457c2dc41b8a09930bff85a942c8a1e452f97c5bc414a60a2d3aae5dcbe10020dc505e285ffc2cee09b70b5b90f3c1b660a25069287c94194a26ad26d387bdcb18e0a5b0b2d8796c3cee167304b982dcc1afa1f750fe587c6c1c560bcb040d825dcff9e0dd9265c992e4e6f21fdb301b8341c3f2e55470f4985a8c2f86782f0fdb910bc793a61e70b2097e5a885f7d3d04005e0be178a08e90fa289a7c11c60ae3064c9818cf2457fcf8400833b42ffe0bb704418350c13fa0e1d1750859a414d23c9d30f387f642c826b0ea1e7c3714da96734f35a787bdcb18e7ac305b8879dc3eea09772f699a51c3e36089b064d82a6c2ce6097305b985dcc99724ec3325c87c2c1396082b068585aac3fb642e7068387a1c2f4e0b67068b87e5c151216f1286796d3cf19f0dc505db829142d4a70cf8b4285edaa19f080105e287edc3fb208c52ca382a142f6e0d51043885ce4184261e6ada7de43c1b6d6b4f983f9fa1c2f6d734f86e282f142ffe16d90f6c82764104a0e251ec8836dc981e3cd10f3b87dd4f27a09770fed82dec1a0e1e87046385e9c2cce0b67068b87e5cf21e1ef734278382c1a16170b3adb859cc16e608f30fdb8296c19360c5b0fa28224c19262aa32e1987f4c578d684f85b885dc4178a518f0fdb87d1412ca2aa30bdb85e14170a1fd304f8994ec15120c2d3a2d8296c3cb60d5b0b3982dcc11e61e8b0fc587f2c17360bcb0b458324c3fb216f106118354447563c60a8c7c264c1b2617ff3047859cc14b60cdb32478324c2f3609730bad9b23c14a60b5306fe85b4c1aa60c2d0bb6917ecca756c8f8bff87f4c1b461703226d5923e132617b704118308c14a632ef0fe99e36c8db1608f840087f2c17360893064985e8c1b464b0f061087ac4177261e73587c5ce42f6d4b0f84008264c10e2164106c082884ea1e0a53163585edaea1f0ced0fe18208c5c3a0e1cbc87c2f14102673792173835f4158a5ed73ceb8aa8c2eda6ceb2aa387a4c3ec6176306fa9f8cc3ece08e704ed82f6c180e17c706e385c643daa0ce9052a5303e16e2177105e2829cc3ce60d730b39825cc16e60e0b0f8d82e6c16b617f30f358796cf3ee165538c38218412ee0bd5215585a44ad4e0a8906c487bdc10e24cb92761879443fb609f1057d832b4170a708abcfbc2f1413261e770fba9e4f412ee1fdb05bd8341c3d0e08c70bd382d9c1a2e1f970f2b9e3dc3dee0d7d2eed90b9cf3ae0ac52f6b87a4c5546176d367585f0c3fa60c2d2dd589992f1ef0993273b85ffad1ef0dc504c985ffcde6e16d90f6c82294194a0e2505928f64410ee0cb70b3b826dc2d6e0af7047b836dc94ee0a7306b987dcc2ce60b73047987fcc1c1617ab0f7587c6c17360b5b0f2d8286cccee1e770fba825dcb36e1ef7273bda3cc192609fd30c5599de19da1655266382d54ce166a20a53bc200416e240770b2a9bb5c998e6a670b3982fcc14d60bd52155981dc18d617730585829c412420d890b48581defb8e0ceca03bc79dc3eea09772cdb9965c3ded77b7840082dc4eb6e1671053885f441ba20d8104a885bc43e16167305cd8224c192617a317a35d6de2e1608f3062d8224cdf2e0c92acdbc2f141326081306be9776cc67679d73f6b93f4cc97255470f4987f6c85ce17c3068387a1c2f4e0b67068b87e5c3cae0ac52f6b89a7c2f6e2aa30bb69b3ac3f6e75e70fe987d8c185a0a532dd582ddc2da608310bad8a90c14e16f37840082dc4da6e17910fc882bc4111e0c8f04fb9e10ce706090f2ec187dd41a1655d305875b4de11ee0af7296b978daaa6f09770fba879dcf54e0b55054a9330c834217b504da92d2a826f0ccf0fba85b3abc6f0ced0bff821dc2d6e7fd73890928dc3ee676212b399ff1a946f40370f3b87dd412ee68370b3987c2c14b626ad2f698326c16e60d0b2df585edab06f4ae737085a0de3e364b4713569d79c2f6d6037ba619e75a806f64b33ad35ff5e1b8a0aa51b189da8c3e160c8b0b45859cc16e608f30f8d8206c1ab63c3ea9ebc29cc1ae61f733b10859cc16e608f30f8d96482abaf))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe94105298296c2cb61e5b0b39825cc16e609f30f45835ac3dd6169b0fb582fac1ae6081b3d1daad041c060d030bc1838750e826e230436827c41be216f1069683744cea60bb530cd61d06178a1fad0b6282acc2d46753d0bdb6ad0610020b710bb8833b41b2617ff0f2185bf413fa0e1d0bd185c4c2f8609234ca08354c3f5a176d061687cb413e20a890b78835441c121fe1051a8360414ea0b210fda66506eba60bc4f4a0c2f141b2617ff0fe985c0c1b466e2315518354c3c8617130f3687a946605be4185e28364c2ffe0b5306fe8354c3c861fad0b628380c156617b70b518208c2e25864184c98364c3e361673052d8336cd91e0a5305a98354c3f5a176d061692bf42f6da24184babf103848317e957c0b9103f8836ffb18d66f106c20e8440ee20c37141132930105098208cd9b24ff50b4289643a883099327af85ffbc8830bc542208f874c20d84418bb8ac1043fb60b7b05b387e5c54024c830fb690eecdff9b041860082bb42fb6082706739fb9ce40e09d506ea9bff41c2a0915299d6be0612ea1f7566009eb0daf01b781b46d82f13af030993057b825ddf7020c530447b6e03f7030cb7043ba6e03b70308f74dc0eba043db60ddb0bed828ec13b60bdb0fed858ec180e1efb05739a7fdbd02164d0bff82ddc968e54c73f7387c6c11360a9b0b39825cc2ee61f0b06a58232c139617eb052d820ac16d6175b0b55aa8043e32a1810441b2205b6021fb6d0c0c2bb4176e47850b8e822a41b6dde8185e2ba8041a0a16b6d740c25dc453e69ff043bb5a036d030d052fe975a06968e1f1b044d82a6c2ce609730bb987c2c18960d4b04658272c2e5617eb052d8336c10560b6b0f4d85d6c2d56aa01065bba8042c9a54c705bb835dd2e02c8816a40a12049175d48186e28264df1021e450529a1206b60e17b6fc40c3714132616a504698294cbeb24c22e440c200416e20dc5067685ffc11060a450b52822644a5a0d590f2c8360415220a690b78838741412080904fe837943e6997018bff87edd42020883588087f6c13f6db01c68085edb36030b7106e28264c2f8a094506a285bc4d0760a52c980c2dc41b8a09930bff85c4dda0217c504a283514be5ded018676894b4e98e1e58c680c2dc41b8a089942808d1bc2f8a16852294835630a03099306118208c14a64d071b3787f4c135a17113ba17c406f3461f18d880c281c19ce2e433f739e68b42030bc505db87d15dc021fdb0503a780619ce75bef700c5dc41b8a0bc505bd8231c16ce1f9704b28a40c150a09f10b5282a2410da17450fe9988ebd40356d30b5b6a806178a0d050482832dc1b8a09930bdb87edc2d6e54c72d83922ec14a60a130f229b3642d0a16a4e600c2f1418ca1665150082e5c3f2e085704ed87f6c18760c070bed8339c11ee7fff44009dffc12ed88018bff9ee143f367ee705b99169c193620c10f3760006b6fe0d70bfffc2bb42d5e2e433f7392dfaefff0dc50bff92d1c3e36167306a58232ceb7e088317219fb9c2e321ea93bfe87edc148a3d80baffc7d0c6c8209fd06fe98d92f3ff08013d01833b2d3ff0a730fb9859cc11e61f1b050d932bafdff0bc506328a804172e1f97062b8276c3fb6163b2a6d56bfe2fb67b5b2ff752bfe178a69bf0b59831942cca2a01063982e5c3f2e0c5704ed87f6c2c76087b060385f6c19ce1f7b3bbf825d42cee09b727bf98cec67d94f7fafbd8cfb2eeff0af735bf55dfefdce0d7122d385c64b6ff3e8132135adfe196e537ea5bfc7ca411527874a9bfc23dc1b8a17ff2b3f87b64114a0b250b3b939fc3cee087704db87bdce30e417f0bd088e0cba4e16b6a0bfc5edc9dce66a7352d85ada9cff09b7319d9d6faacff08770b3b826dcb8fe17a1319d879dc3dee427f11c185ada84ff0dc507029271ab8ff6a5b0b5b87bdc1b8a0e0528e39165c6506433b2b239fefc79a26183251094e848dc17fbfb7df8c1fc99cd6fbf8bff9e6fcfc0e4a0704498324c3e867ae10f8d8226c2ce60973046585dac1bd60b6b04f59539ceb7f2e433f7385c64b1360bb6bcdfd7dec3eea0976b4dfd23bc2d620af720f7859dc136e4ebebf5fc5d7c3dc21f75377d53afee23e08f70400830042ee20dc505e28364c2ffe70df0b6c82764194a082505928f64410ee0cb706db83414f1be09770fba879dce27e17a12fe992ed4e6f24fd33059835c412e25fa734619834cc97209f104b287edc3fb60e310bc287a1c554608412fa882ccc188216a3384d8fef410420e2b2155825cc2cd60bd4b89fc264c2ffe483f0bf58206c1436167305b9823cc2f560b1b0f8d82e6c3cd61f7305aa82f54c9660c952e5582ddc2e2217b50f2182ff416a6175321708324c3fb660d30f7b520fef3be1ef7306987f6c16f61e870b3382d9c89be177106c988e0c976a60b306b8825c4bf4e09f13748915ecb8a22aa3071882ddcbea20b33064a85a8cbabe0b54bcefc33b4f9be16730539829ac2ed60deb303b82f5410d60c6b2e5582dcc2ee60c9b042d8224cc0660b710fff82e8c3d4652450fc485eb2f9bf0ced0bd582e6c2eaa0b55064982a54a80544dfac75835daf1bf1fd521af87b84998e1e76b86fdf57cc1bd50df8ffc85edac1bf0bc50f3b834143eea1ee135af53d7e3e16168b24e1859cc11e61f1b06ad8b97ad6bf7ac321af52d7e3f161fcb1e3e54d7e1096082b1e3e50d7ea3d65fd2beafc59549abd5d5f9fde8e2442f554d5f86e282f142ffe0877065b9947c1a0a718704bb9c484ecbe553704d989ab4f6721e5b1fc8981daecbf080106e2833b42ffe17a12dcf836cc4d5a1ef7052d8596c3cb6095b0b39825cc16e617730b7987dac1036096b05ea93e7c1c3a1f1d218f9c26c2d2a08212e5598c7c18e94f9f840082a54806609550410825041ac15b9f86e29767cbfa61ef726f79330c2ff21fc538335767e180217710bff9c27c2ce61f1b0ba1896c499860bb730699cde4976a7039276187f6cd18609f12dfd835c4bf4e09fb068387a1c2cce0b67068b8cafc3f6e287d06988210416ee457b062097d44e136) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x366f0ffb85f14dc865842f528c5ffd17220b5306fe9eb0c1b8a0bc50bff82edc3db23fa115d092d1c3e36089b054d859cc12e6177306a58232c2fd60b6b0bad85aad572254c76440b01443dee1fb7265c93b0c3fb642e733ac98e64118a0c2d054285b4d40a317c35fc870146178a0b05048282a7b7f231ef70fdb836dc1afa4cb90f499cde43fb60a9704cb8aa8c13b60c3b04718261c2f0e1f670703820e4b9d20cf8d5c8cde7c86be16b6c5c8c36dc1b8a0bc505eca0e44104a4ff506a282edb07231fff1ec8954cda882589525a393fd4beb21f1b044d82a6c2ce609730bb98312c1a9608cb0bf582dac2d56089948c88de7c129a435f3f6197b0dda02098ec8c8c2f14a98e8e9105db87bdc150ac881058293b0cb28e1fb7046290b9b1d230dc51ec892fd4968dd69185e2831cc3dede69186e282f142ffe0813612085b6413b208a50412838954482bc410fba825dc7b220db7047b832dc10ee0af77648af24618ca2a011f569e4f3d9230bc54648ada042d6d8c918b2682ddc1aeeafe10f6d8376c2fb6083b051d8276c17b61fdb061d858ec180e17c704b385b9c14ae1f8705f38355c16f61f9705c382b9cfdceb4110bdb82f141072db110bf58206d28c2167305b987edc16b61e5b048287d151b822aa2ed88c2f1419da0aed06c9b34442f860c23070e87d742e3a0e15045487c642eba09a5048287ff43f6e0d534610bb2839a23177106c9a284582221fd306a9988ec135a086d04f8837c5e2220b9b0fcd859cc16e60a5b064db9f03e2230bc50b89a0e842d461fb7048293d1b822309930bff8294d12c20a5b0b2d8796c1ab6167304b982dcc11e61e8b0fc587f2c3e36169b05cd87dac1ae60bcb0b458790d568209fd36fe6284619da0aed04c985ffc1c06170306818294c1c3a0a5b0f8e859cc2e3a0b9b05ca82ba42e2616a30f9e6d0462ee20bc504c98364c2ffe0b9305a9837f41aa61fad0b6285db43e5a09f17ff085edc104608396f7087edc120a08e9065887de3ffc317eb0b3987c6c1736be40f7f0e37042f6dafe184008300416e20bc504c985ffd0b8209a505d2824142f6e1fb77d3082e5c2f2e1f97062b8276c17b61fdb0b1d8301c2f8e09670b4382f9c19ce1f7b3f73b638417260dfd0411b7b842fd61feb040d8286c2ce6097305b9823cc3e360b5b0bc582fac19161f730f2185b4cf4760e03051685bc41ba20c490b888224415b20d8106748f3bbbdc30ced057685ffd95c21e4307018340c1c3a1f1d0b8e82e5415d21ed5068c87cf415ca0c290b5185e746cb21712e570c200416e20ced0f8d8226c19364afd0b39825cc16e60a2d053987c2c17160deb070d87e6c2de27a3b0b8983744189217a30448838741b020de5069485e73b1c30b7104c985ffdf6c20b9b0bcd87e6c2ce6097305b987c2c2fd60a5b066d8262c1936e161052985c0c1b46799906998790c2de209ad04fe835442eda535f061697b9bf6c30801060082dc42ee217ff7430826b42eda0c2d0f96827c4151289610b818368c2e2617c370b085fac10360a1b0b3982dcc11e61e8b0f8d8322c3ee61e430b7885bf41aa2b721070482e543fc21ed506c08245470f9896184c98294cf476165b04b982fabc2c30ced057685ffc2f860a130611838743eba0d030b8eadc841c2a08a90b7e87b541a321e43044a87aa48f3a1f1afd30c5dc419da0d930bffa30855a42eca106a985cb5c34209ad0436ba1843fb60b7b0f2b827c41be283a10be18308d328216fd4a30838741a064f33236c651862fd61feb040d859cc12e60b7305ad82b6c3cb6e3c0f430c33b415da099305038339cfdcee7a10b89a0e841b4617a306a88294c14b61e5b0b3982dcc3f96081b055c8387418521f1d103e83463cf430ced04c985ffc2f860a130611aae842e060d03193e6ae8619da09930bff91b642ce61f1b0f2185bf56e421f5d265360e8616e20ced04c985ffc3ffe1713245d8368c2f460a53052d8796c1ab6167305b9823cc13e60d6b0f758206c2d160d2d070e85bc413fa0dd10f2199d4c176a4434f0d0c300415da623b0bb687f6c12ce0d6705038209c134e0ce704ed82f6cfdce0a870b2ba4a8532821ffd0b8e82e5415d21ed5068c824543d3208410bac87d641942163d0fc664a8615da17c30f9185c4c2e3a16a305ca8263413ea1ed4f650c33b4132617ff0fe987eb414a60a5b0b2d8796c1ab6167304b982dcc11e61e8b0f8d85a6c3ed60beb06b98206c2d16fb210f2185bf413fa0e1d0fae85e8c2e2617c35b9087f6c16f60b670f2b9e8ed5681b72185768339c13ce7ee70b8e838541152175cfd90c33b415da17ff07018340c1c3a1f1d061185c4c2d460ab306ab82d5c17b61fdb047385f9cfdce171d05ca82ba43e79ad21867682bb41b2617ff05a9837f410460d530b8987eb42d4617a37f108380c19061e430f8d8226c2ce609730bf58296c19b6175b070eb8f043e3a4602ff10c2dc42ee20ced0bff8260c156626f306ab8276c17b6170704b387f9c1af6176d061687cb42da609f105ad87d6c11b60a890b3982dcc11e61f0b0bf5830ac1b1616f1070e835443e3a36af07048300c185217e1042c6308619da0aed04c98364c2ffe0b9b0bcd87e6c2ce6097305b985fac14b60cdb0bad8326dc7821fdb06738279cfdcee7c106a987f4c3f5a8dc105298259c1bfa09db0f218255c1c060d030559838743dc64d3cf3e0c33b415da09930bff82d4c14a617030f2185bf413fa0e1d0fae85c741c2a08a90f9185d73c783099306c985ffc16ce8dc106a9988ec16a609ad052985c0c775d8dc184c985ffc3fa61fad052985db41bfa082313be6170613260d930bff9e4f43fb60b7b04fd8231c16ce1f970f2b82d5dd5821fb74320beb041736179b0b39825cc14b60cdb0bad9b23c14a60b5306fe8354c3c861fad068185db4578e277cfd60c264d9982be4174a08aa23d5830c010bb882f1411d21f4515518259413c60b8504f8832c4ecce16f90f4885e1c108209db0f948fa8b99830b710bb8833b4132617ff0fffa19057c82) (ReplayFast.packedGroup 6 0xc9b0b3982dcc3e160d0b640485bc3ac130c010bb88364c18a20a510b2885c3d34121fad6a5866826c4761f6305c66a8261802177105e282bb41b2617ff04c18f5041aeef4b1284582cb51012176d043687eb4937609f106a985ff4116a171d22f587fd419c60ad10f86821042d5209e9048c87cf41bb21e82e404c35442f61880986c982cb416463602e804c2adc1b2693f11ea0831f43ece08e704ed82f6c114e0dc70f53831dc1aeedbf106a999eecc476f4b10b9682a4c111a49bb045a87fd3b7e31f630fd682a4c2edaecb10f7a90264131a08b1062a64fc62d261e93067187d8c18ee67bb06bb6f7c693d60d76eef8c592c2ce60a5b13568592d86e21e4afaf8f9a4495fdb5f1d2f8835c497d68f713f75697c610f6d8f10b3d617c6bfb60bc4fcf8c35f4b06e633aecf8c25ec16f61f7b04ed87f6c2c760a9706738315ca9a591f18bb882f141b260d7d058293f4dc1e279d73c9e89304aa8e1fdb596887d8c3f2e1ef121a18354ca9a60a8d39ec9558c3ecdbaf1860082f143ece08e706738276c17b61fdb0be38259c152e1efb06e387e5caa8e1e9322ddbb2c4c476176d0f6285d8c1bea1ed5052a826842d420b48f278e134495fda4f1840083504165184f18400834845cb9b8f1a5bf82bb3b1e309db061d87d9c1c0e8770e478c30042fb60a7b05038b90c507e5bfaf078c7b6c147609db0b1d8301c15ce8770efb8d7decc5ad9f718bb882f1411920ac904f863dc6f40a877106038381c13b60c3b0f6d859eca2a18771857691e144f5e1f18edb8cfa04b04d9b7185e283764f08dab71f1b8835db96e30ced04c987df417a9b371b1129e8149c4654d2f1b8c5d5d46e30c775eb870dc62ce60b73064d9975b7ae30cf751d89fbfc178ae07144b885c150ae1f571843d879ec13b6163b0fb382e5c1b2e44d2c2b8d63acd5b67bdb0fed87e5d9f6258fd6458bbec312e30bc50bffb05c43dfe0bbd06829607cbfa5c17185e2834149fb6d67105e285ffd55620dff05de90f4c2f4a0dd95d38759c6178ad0712fe985e941bb2ba716458a92c374e362253d02b9b44e3c2087b063d829ec13b60bdb0fed834ec1976097b067d85b1c194e17170b2b8349c9906f4b1060085dc415da0d93059685db410da1fad04f882e441aa608d13b128f6b4f6860c8d0f86821042e3a09e905d0741c62ffe907185de87bdbc0e30a2f069782f152f620dcf6458a3ac42e0aefb1b56da32c4f7b5cfb1843d879ec13b6163b0fb3bcec32f6317ff7dd882ef42e5e379f4dd87eec6178ab3b10b82a6ec6c44a7a057368879ec2c76f3b186cb9f8cb67630bc50b978341461da43d2d1d8e06c5fb6280b115007f6c6178a0d0556d888e0d196217dad6d8c2cb447061edb0bed8276c3fb609670bb6821b43f5a177106c982dec15f61f973c9d827c41aa608d148e8832d447061edb04ed821ec114e4842c0d8c2f150d620a2f06978373d1d620c730b82980eb1d630bc50bff85cbc177a0c4d266382b3df962c8b0c358c2f141a0a0bc57958b0ac5a562aab18bff837fdf3a2b8b0f958c2f152562d2b18639980eb256317ff0f7fae7457161c2b185e2b72c5f96317b30439bc2c3b963c8b1301da92c3d963177105bd82d9da3a18cb18fedbd2c62ffe098339b5752c61aa61e6d059183033496317ff6c5882cfdc16208bedc58c2ef495fdd8b18bff87bdc177ab5d12c6d722c63faa0b2d7f987c2c7a1620c773f7f742c618eec0b106c9782c6177a0c4d257f702c61aa680b1b3a187e5bfe63177105768364c2ffeb031045eb0cc41a3a0b1d04a987cdc3ca6fbd105de82ffc6f3e31df054b87a5c1b2e09db0fed858ec3db60c6705b3879ec4706176d34e1825c386631f57067b859dd3a61bd318fba8e6b415a99d31ca98bd4c51a6272fb061f634c740621e76fa98c333c826e1ee135dd654c62ffe0bbd1bcf826dd1862a13104eb82d3c3d3e0c5f052f8edb43fd6081b04b982dcc3ed61e6b6d18684c63dee6adb301d9ef6c3fb60b670fcb85db48b760a970b4b8365c13b60bdb0b1d82c9c194e1e7b057ab674558625bfaed18c31dc16ee1ef705ea9ab6cb1d60c9511c1b88c43fb67bdaf118c5ffc16ce1f970bb6826b48b761fb5301b8220c176dac3186b882345f5a18c318bb88364c3f9a1f7f0bb68259c1ace0b6704ed82f6c3fb61edb0fb3837ec14f60a070f4b88e0cdbddb0318bab85ddc3eae0c7747e8680c63eea08ed04b382d9c13b61fdb0f6d87d9c104e4d03379d63f4618020aed7ee8b4f45f7a28bd1047283394fd7e0d5efde8c2bb41b261ec306e1824fcc5761f75436862f46136e1e77369d95abba7a30aed06c9833f415fa163f0fba9191bfba31655067b87adc14ee16f70b3b826dc95fed5d15ae8cc6f43dedd5d185e285c14178a58eb11c18f87533a1f9d1aa7e837fb73a344fd0f7f7674619a239decce8c5dc4976a5fd330599ab6c12e25fed04f874746585a176cc8e8c5dc4178a0d930b2985cb4c476086d04f887e14e84deed186e28264c184a1e452d838294b6da30b7b05b387e5ccf0de6d1b8f0963f34da317ff06ba9394b0da34a4706537eb46180217710f6d825eca505ead18fcbb8f0355a316b70f2687bdb15a375ff0bff7cb47b9a20cecd968c5dc416f60d070f438231c2f4e0b67068bb9d4413e1dcd185399d88454ba16730f6e8847319a30ced0b258792c2ce60b730bf58326c525a0e1cc268c5955cd220af7047b821dd76a1e8d1860082bb42fb60a7b0f6382f1c104e0ce72d6b9c8441ae209713a01b3d44108209a10f6a825743e29cf51860082bb417020dc10f6a834f414a9e751a42682f134ea345af050c83064f3fe17b6dda8c5ffc2fd2d6912b57825dc1aea8b5185e287f5592a20dd955c89dabc2ee20bc506c987bdc1afa4cb9325c93b0ce6f260370fed90b9c3d260d070f438591c2f4e0b67068b87e5c3de20ac53c878259413a60844e4a8c200416e20dc50bffba9442f2208510700823c42fee1ed915d08220c968e1f1b044d859cc12e60d4b04658212c10560dc535b2822641ab2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4aff2a6394f5c60fed44125a3ae3242c9a0d770f8d8226c15360b770b39825cc2ee60c4b06a58232c2e560a5b05b585d6c2d56896905db8220d9102dc410bdb625a618b2d169686485edba2d30bc54b5487edbc2d309b70f5ba99a5acd20a777b34b79a725921e76cf34db23c14a5ee6984c98cc7c14a60dad55c47d9a61a7e247d4584759a61aca0d5f496485f7b4cd3f6a97ed4859dc10ee0a770f7b85d5c7b2208f706e285ffc1b66a7a9057b85adc1b8a0bc504c98364c2ffe5fd3045e832f4583e0bb72edd85fac3fd6081b6fb8836dc12ee167304b982dcc12eac8f10f8d8292c1996174b0f2d8220c3fb60b43044c87cec1a0e088705a38305c3f2e0dfd054c8294ddf531fd31dbe835141aa62aa3129685e15049216b90bb469ea61b8a17ff0502b6aa3f75309930bff8352c1696174b0fa5859cc12e60b730bb987c6c1996081b04ad82d0d471263a0fed4c7bdc1b8a17ff06d9838142eae1677043b829ddc9e208bd2edd82bdc7b2208f742d4c3714132617ff160f85fac1036167305b9822ac3e360c8b0f2db7dc4176e0cb704bb825d46c62088305a1837f414a60d450b52a3aa6e19e4a62fb54c316410ee0cb7735465aa63e8aee00f354c59dc11eea629057b85d5d355216b6ed54c5ef5ebe19aa9853b82dc42ee20dc505e28264c1b2617ff739487bdc1b660e057af88b07c117a17eb0ff58206cbb76167304b982dcc11560b5b0f9582b6c19161e5b1b1890e9c12ee1fdb05bd8231c3f2e0db7605485bc4151209f105c282594188af128e054c2dc42ee20dc505e287dc41be209f10bdb82b142d0a2aa30b5287f4ddda21744f394c37142ffe08a50652820941c4a0b257278822f418861ef74594c2dc42ee20bc504c98364c583e17eb0ff58206c2ce6097305b987a2c16b60adb06458796c874e0db70fed82dec1a0e1e87046382d9c1a2e1f97509485bc4151209f105c282595e2531f450b6287edc1aa66c8f2cd3684a62ee20bc504c9837c413e217b705628cafc1aa22aa30bb687f4c185a0a5307048208c4ec1a6298b5885bdc136e1677481497f4c117a8a297614825d5ae118a298400826042e5e92c90467976ec874e1fdb05bd8231c2f4e0b6758148293bd8539429389d989ec12be43a706db87f5548519429e814976edb051a4298fed82dec118e17a705b3ac0a3b05343a70fed82dec118e17a705b3836dd6053e0f15af8740a7a5921e76c814f2f243d6ee7c9053baff259a125bfcdfe4c3005129268c339bc982cdc5920d7104b8838c410820cd10fef79f262ee21ef125da822f566e2abc94f64a6dc43fb6aac8d5e4c2345bd91cbc98bb8a17c48d86c9c971e487bc4f3a9e3c98bb8bc724dd06e5c906b8825c58b920e3104f882dec3ef61fdb0b1d8339cb5ae0c573fa97972610f6a2897ab87172618020cd1042087b6cbbb609db043d92e7412e1c9c9bd029d00d66e1f1c9d96887f6c2fb60a7b0673ba3441ae209713a01b67c4dd21dec9fab8835c33d93177105e287e141a120d71043d831ec14f61e7b04ed82f6c3fb6163b05cb85c5c16ce0d973baa92c5355930bc50b33aba25e59316c536e690d0ba593f9494964c59559891e2c9860085dc413e2ecc905bd85e043f021fdb4db87b3262ee209f104bd835ec13b60bdb043d85eec15625bfad264c5a2da88208f306ad89ab3719317eb040d859cc16e61f1b0f2d89ab4968df0c985e29dabdf291d0c9a5a39600df1127e3b0f8d8226c1536167304b985dcc17160dab053585fac19b6098b0425820ac1c36175b0b55a752536920dc552a48264b36930b7106e28264c2d4a68af0b22879142de2de09052983544145a09b905118382549e21738cea4c371419da17ff068197d641c3a1e8505119a2bb2a9308410f94834634a9317c50f429a88c14a5f9498f7b82f1512921e653068aa52649826adb06bb62526178a60d1063985d5c11ee0af750a4c32dc2ffe0b757524bb9242d6e0bcd5dc47b9279c92ae498566835db9c934aff1db685fac10360a1b0b3982dcc11e60e0b064587dcc6c623cd1512485edbd493084d7124829341aee0b7724f5b34243fb6b6d0f124eadc42d6da24986e282014b7d582498bb88364c2ca609c50f7891164115a9108e624c37142ffe0db305de87adc15ee08f75c2485ddc3ffeff890fbb6e1261b8a0e050f26832dc2eae08772613837142ffe1fff0f6c822943eee087738c395a9bff130bc50f3bbbe253f131ec90b5b7be2618eef788d7c4c2004885e469b06c07de262d6e1f57055b85bdc2eae1677123ea6e24109abb8986bb826dd46e19b89867b8daf495fdab8984c987fac1036097305b982b6c3cb62fb1052968e2619da17ff0f818e40416860cdd044e83873db130dc506768264c2ffe16a505a183514113a0dfd05298796c1ab60b73047982f2c2d160e231a376a62610020dc506768264c2ffe16a505a1822741bfa4c3b0529835443cb60b7305e58ffbc5c01ae8985e282dec118e1f974fb89b69bad132ba11b1883714132617ff2b73bd2243e8617431b2082c0da51231410569a33447cd216a4e944c264c14a658ef31b268a269ec27402e144c2f141bb245a6fe44c31ddd9120bc505329f01bd913cc89397d9bfeb99130bc50b329f01be91308ab36b382aaba9130bc505b6879941ad9a489ec44bc224dff584898f70827dbf1130e0b61b88342bb1130bc54c44dd2ec3cca45076444c7f6c2fb6633af844c2994c00db089df8482deba11317710bb68259c13b6097b0b7d9575bfe13bc9105e26fc263fb6793cef84c2f143e8af7090fed87e5c54022aa2fb84c5f6cc676b100eb84c3004b9ae5aff0fed829ec100e0a07067390e9cb7f60d710b8cbc405b6e18b0986bbaf425c6e216b6e984c364c2ffe0b5306fe8354c2da60c2d392c6f4262ffe16b1483885d5d55a24afee684ef7c43fb60b7b05b38345c3f2e1e57680482a5c2d2e099704ed82f6c18761edb0b5387d9c1bce0dfb06538381dfc11910986e995ed3c2130ced070e87ef4a07617eaff04c31ddac12aa08ef04c2dc43e36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f3070587a2c1156169b05cd82d6c1c561f6b05f58322c3cd61e5b0be587dcc6c628ab90be8837441b0216f1435c85a95917209854b9c61ae61b8a09930be28791410f223ab052987d4c3e258ab9840082dc41b8a09930bff87ffc14e208710b208360414420821545c85f143c8a1645052985bc41aa21ff10bec9ab843f460c130bd685b4cd15e084306c1b2dc414e9a8b9970eb22e616e20dc504c98b07c2fd61feb040d859cc12e60b730705822ac17360e2b06458796c2d4a2d010b428294c483e16f0cb9cc264c14a6092306d187c4b0e73f0c9069f7ece62d661ef7067b85bdc178a0b050b3bb8ce3167324c10bc782e3d52724ec2c99cc3334139de3398fabaa5243eaefd38c19ce7e241789fd3985e28f8750271dd39bfabb84e33a73080105b88360416a217b10f68837442de2169106f887f841c1216750616826b5a111d9398bb985a147785e9399260a04e3527324c1644482deb12731f7b2761858ec18ae7cbac89cd141c9905e139f48c8204c15ee81398f5b829dd7c730dc50bffa28e43db21677043ba58e5747209b75374879db2c731fd55d1c826dc3cee0bb706beaf0e374731655551cb28e419ae8948d51cc24bde191ca3984dba8523147308770b3b826dd6a32c23904ba98b5c3cedc2398f3b85d5c196ec038de1cc30042ee20d93778c9cde4997279d70fed9551c3d261f977c8cacc6565a268d30fb187bc43ece0d5321a18276ce7b20a8d060382b1c2f8e1ed50f8c82f043e29c039dfec8371529325d4adfecf626418b2fc9971cc823dd4dd20dc5067685ffc3faa0d7d0441bf764154a09251b1887d24ed461f0b05459154c2ce617730f8d87d2c168609fd06fe822641c3a0cdd127e7f767acb2c5d9257fa976499728b510fed89ab43f2e0a5b0b3987c6d78b22ea0d2ecd137cc675c5d986e2833b42ffe8d5943ac827f41bfae109066e823753eb238af0b398382c115616a50542b7b6415162819127e77b6616e2177106e282f141326ccd9044c8796419960acb0b6587b2c12e60b730bb9823cc1b96165b049585b6c11d60a532a61834cc2de20dad06f885a1416ee17d97cf8b67c42cf2594704f8823143f6dccd9840082dc41b8a099305a585d2c3e96fba904b982dcc2ee60c9105488282c1c560adb06b982f2c12b60d810b788294c12a21685069985ec42fb20dad0b3c828c33eb30dc504c985f141a8a0a53052d85edc2ce61fcb045587c6c2d36ed88c3acc37142ffe0b430f8d8226c2ce60973053987c2c1a9608cb0bf58296c15e6175b044ca4564188a0a454d8087edc2f867967319dafe431ab30dc5051289ab414b6165b0f2d8256c1ab6167304b982dcc2ee608f306798332c1ae6081b0fa585a2c11329159840082dc419da0d5912968796415220d81066e85bc412a20e1d0ff082a74193a0cc0eb2cc37142f424cb9276187f6c3e760d07044382d1c182e1f97054cbb164144a26ad0b2d8256c12e61773066587d2c11321e595e2cc7aa42e32d51906bb7b16616e2177106e282f15c9e242e7054487bc59f3216730f858312c1a9608cb04e58296c2de2df99044d82a6c12e61773041585aacf19e1fb7046285edc2d0aa0511a3777e6619da17ff05a1ad265ced1cf998bff87e2c3f9608ab0f8d82d0c2dfa0dfd06dba6e6498760a852bda9116337330dc505e29e33c3f6e08c50bdb8aa8c2d0a1fd354c478e6611ee36ed5acca166412ee1f752c819735ce8061fdb2d6b9c845c9320d76daccc3714154a09250fa4bf4648aa621ecc2ccc200416e20dc504c985ffc1106bc991356a626443da17eb0ff58206c1436167304b982dcc11e60cf30705822ac3e360a0b066587dac2e961f7305a1837f411320a531dbe8351413520da90ff485a9494c60d81040487dc42fe20cc10bd89491c106a0a31068682c343f69fc99ca4c85adb79330a5b0f2d859cc16e61f1b040d887b4e7b62ea0da4cc33741bfa28aeca4cc7b849ef5e499857685c8c165a08150b8e834f57a61d899e44c82edb313353d75c64b77c54ea1c899b16b835f43eeaef1939bc932e4c06e1fdb2aa387a4c3f2ef919598ca47c41b6def198bb882f141b26633b7cf887b6c1bb617db2c759b84413b60bdb0fedacb442e8e0967053387e5c3de2775529048b78366334cb9325c9cde43fb6166705b387e5d7a31fd19f968b5a237a33177105e2acb44f3ae1ef10b499dd55e5920964da8cc5955e191d51986038381c13b60c3b0fb38265cfc65f91986c99f8cc1646403b5d787a467c2d217a104db821dc3dee0dc50bff836cc3d6e0af7047baf86414eede68df0cc37142ffeb6e904ec82294104a0e250592859dc7b22a6e906db832dc14ee17570f7098b5cc67616b704ba833543db60ddb0bed820ec147609db05ed87f6c1876163b04b385b9c14ae1f8705f382dec3f2e0b870573a2064583e17eb040d8286c2ce60b7304798382c19161f7357b482dddc3d20d76c40cc33b42ffe4aff0b26835dc16eee1e949f487edc1872fde9052d8596c3cb60d5b0bdb859cc12e60b73047987a2c3e36169b05cd82d6c3ed60beb06b985a2dd2827a3b69f4b344556820c2314ae74fa61046d308c9f4c2f1411d21f456f848278c4f85fde985e28264c1b2617ff0fdb85edd13d21673066d9b23dd5a20a530bad82d4c1bfa082304b98354d95c2179b0fd685b15f6421e42c4f4c364c3e360b5b73e0a37041aa5e1e98bf587fac1036167304b982dcc16b60adb0f2dbdba43f6eead10bdb7dba7dfc2df08db74c59dc2eae0cb74374a9ba612ee1f75316b61ba61b8a9ae9070287b842d6d9ae98bff829dc2fd21ee1316b98cec2d6e09750f6d8376c2fb609db05ed87f6c167617070ff38351c1a0e1f9759b4832f4583e17eb0ff58206c1436167304b982dcc11e60e0b045587c6c16b60a4b066587cac15b60c8b0ba58796c3ee6363173b4831641b6eaf6905bba3da41aedaf698b2696e1c2ce18f6984c9b45a42f6eeed12d83a79a3ced30dc505e28264c1b2617ff05db82a6411060b4306fe836dc14a6089977d46cda62ffe) (ReplayFast.packedGroup 6 0xa776812e4b242ceef0c8f012c200416e2fdc50f4085e443f220a0f070085c04121ef5c54be2827dc1b9a8489706265f16178a17e949e2859cc2fd62c1f0547831cc139a0b05706298cec2fb668430fed82dedd27193c58b798382d078a084d78a260f1616c25d82fee2c59dd1b8a095f7f22b37144e3ee8c4e6e2c204d75898dc5853bb0713eb8b1f57055b87adc19ee60d10bbb832dde38a175744e2a4b243dee16f7063b859dd418989c58b7bb8b13e38b084d68e26c716139acec4e8e2f87142caad2c4f0e2c79dd038a3b1ee0e2f43159d8981c58409829dd25920cf7776267b16199a09bef762c2add9d89aec5866685c3b9d8b1fff6362824dc2f9e08df04bf85dfd158a0c3ee362c7adcc1a217575d62c5bdc2ceefe456562a9313558b2ef3041f72b17218a60d0c562ef9e50289f2c586e6acb163dc2e0c4e962d83442deea2c4f162c59dd0289a2c58f3ba4b242cee0c7704db85d5c19ee17775a6282f1495fe08655fc26d317098a099f49649b31c2cbda4c58f3ba4b243ded84c58f3ba4b24136e16775724ba3163cbe8738d462fc31525926deb045b7c3163fae0ccd051b74316139a8144c862c33341aede0c58b7bafd13418b0bc5058282f1410269f84dfa2c2adc1b8a17ff0fffa1515168a16d90f6c82764164a0af7043b87ddc3eae1eb7053b85d5c196e0c77047bbcd15890a16b6c5a2c21dda689f34585e287b254689d3458fff87ddc3eaef144d1a2c2f141a0ae169150082e5c2f2e1f97062b8276c17b61fdb0b1d821ec180e1ffb0bed8339c3ef6577ec2a2c7d5c18ee0bc53068831cc160aa1450b6cade05e28b1eb7053b85d5c196e0af740a268517c27289391260605162eeefe45863b837143cee9a450f7c9437c1b8a740105e28204c18e6a6450f64b56134c8b804505e282c15ba720bc50532a2ce3348bca450bf4b89150671ca45d12282f142fd2e2450b5b834156b09e245ffc2bd213448b0bc506328599454020b970bcb87e5c10ae0c5704ed82f6c3fb60c3b0b1d821ec180e1ffb0bed8339c3ef688450bf49fb9cc6767da777c2b9a13108b7ee7319db0a242e321f195c78a00043d1dc0458bf4a0117cd0aff85862cbbe137f0b0bc50f7ba7e1618e6e338f7c2c2bdc2eee08f7063bb42152f0a968505e265e1612eec58505e2831ddc70a0a65126082dec2ef61fdb061d85f6c19ce633b3f738b90d71e20db6f1c2c3714178a9d856ac283815ebe23e1d42d467616178a633b0bed87f6c3f2e2a015ac2cf875c271d58585e287bdc18e63e1d451c71616178a1ef9043282c14120a0c776842837142ffe08f70bdb87edd9e0a0a45319d87b6c2fb6de7904ed87f6c12ce1f9768bc825d515a208832a63a9b45b2720a9acb42c7dd54911e68586e282f15e90a1ef90592820141c0a0cef71428297c16fe1e6f06ff8376418e69c85709c78a161bde1f6f05e287bdc18e69c8536f3a28e3390b0bc505328930416f6c88927617d2162cee0af7063ba9be411ee17776242c2f150e0aa0850432829944982097b05bd8276c3fb60c070beda7803a10b0dc50bff836cdf671a085a661b3c15c2720bb70b598a805c9e21f97045e98e9b9e0b0dc505e285ffc160a09050f7b836cdebe2de790fdb61c161b8a17ff0b6c82294194a08250712b3fe57ff2e4f1045e8590c3f060c4305e285ffcad5e0bb706db825ddfe12e6f9160f832f43d7a8b290bf587fac10360c1b050d82694120a167304b982dcc2ee608f30bdb87edc2de609f3070587e2c3f961eab06b582e6c16b617f3071582eac3ed60adb06458796c2f961f734002bb9a416eec6050fedac5e38c0b0801060082dc42ee217db049da501410e21e5106a882d441aee16f10408836042fca0a890f9a87f04e5ce0c2d0420826b43e5209150bb685f0412ce0a111e086501618020b710bb887b442fa20dd10b4882d841b2a16f10b3a83104aece0df104d682104185a176d684487a444421800584898384d5f11bff985e28219449823d915844836db9ff30bc505db836ddfe12a7f90432ac2244981a7f9840083004178a17ff727895abc117a16430fc18310c12eee6f9160f832f43d7a8b290bf587fac10360a1b04d2824142ce6097305b9823cc2f6e1fb7070587a2c3f9617f3071582eac3ed60c8b0fb998ded5ed209130709a95e43fb617db0503afbe413620b5106bc836043d521fc14aa46fbe6180217b125af82ae42fa20c4106148365410820d190550a74e3cdf3fb7905e269be62f424cc3319d87b6c1bb617db041d828ec13b60bdb0fed830ec2c7609670b738295c3f0e0be705bd87e5c170e0ae73f73b45e412ea1f756fbc823dd29f217771260653e62eee0dc505e285ffc5402e139048282c143dee0db304bbac3e43f6ede792a636c3e62f6e1fb76f3c92bfc968ea4c90b2687c6c6792d0c8efbcc3714178a08a50652820941c4a3d91047b825dc1b6e177712608a805b6f2fb798f7b82c157c71db7985e2833b415da0d935f0c82694174a0905041c85edc3f6ea579160f92bfc2c9a0b7706bba30855a42eca166888354c2f860c232930838743ffa4dfcd2bcc5fac3fd6081b31bd859cc12e60b730b2682d6c15b61e5b05bbac5e7d5a20d76e8bce85e45402913906bb685e62ee20d930be687f35a911be79866682afbbcf30b7105e285ffd9b72084d0f7b85ef4583e0cbd0f5e8593412260e130bf587fac10360c1b0b39825cc16e61773070587f2c11560b5b0525838ac3ed60beb06458796c2f96363149dcaa1e42fa20dd1172e85bc5b0f268af067b85bdc2cee1e7704bb87dd53112fc88ec3cc37142f8a168518ee6a1e610020dc5603c85f143cf20d79229182da4144217b0e03cc200416e20dc504c987ffc2d4a1e450b228294c2f5a16f153dc835442f627a9b25af69ee610020b710bff85f64d5c20b69427882884114217b10ff885b4c10860d830b3a64ee61b8a0a4506e28b07c2fd61673045585a941b8a17ff0441a3aa39b73080105b8837142ffe1ef7160f87af42fd61feb040d8306c1436167304b982dcc2ee6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa2c50fc18dc7c583e17eb040d8306c2ce60b730bb987e2c3f960b9b0f2d85f2c15deee6955626b49725920bff7864634963ffe16df047fa949525927beb04ff694973d8a163ee292c5d5c19ee177704db82adc3eae0a770b7b859dc18ee91257092acb143ced9125e09285adbc24b16554964bc323824b0a7706e285ffd344a1ed904ec826dc19ee17770fff87ddc156e1f570b3bae8942caa92c9063b85bdde191ba258f3b85bddcd099a2584db833dc2dee0ab70fff87ddc3eaed2258bbb87adc15ee175705e2833b5904a0c1d04478317c3dbef825042787b25084a92c90f7f831cc179a17053c0fa28e3084bf2c5051f7e097d04a0a3f6762827358089e8258b2aa4b255471c825863bb80942caa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd36e152c7ffd994a0e0f0f87abb141a1e92c934f585a3b994b17770b3b8371419da09930bff87ffd1a4abf25050e8230c19860ac30b618297c13da0cff691282764194a0e250592b84943c7e7c6704e687c4c1bfdbf25b068829dc18eeb7250b2aab494159a0bbf68126dc97ce4ad22558e2824fbce4b0dc5065282094164a90c50bff828fc127e) (ReplayFast.packedGroup 1 0xf5b832dc10ee1fff629282135a54a1f4f0617a4ce4199e92c92cf587cbba54b1fff615282f5d518a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 84, 90, 144, 169, 180, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h79, h84, h90, h144, h169, h180, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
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
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b72 b84 b90 b103
