import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 37935634358277) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 79790579942186610048679940))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869320014209028) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (leaf 100615985488007) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945329673))) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727649128457))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884133))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 34637770743847)))))) (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585039)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702322573477) (.fork (leaf 103915996881045) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418967))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505150469))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566992417901034094726) (leaf 128107668971721))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688525)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886822541))) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 52232238784583) (.fork (leaf 61028331806791) (leaf 61029271347279)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 100949364644900102929465414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 132505178579145))) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 121510599237829))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 65426915254295) (.fork (leaf 47834326425623) (leaf 65427317907479))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 1777753) (.fork (leaf 66526963769431) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144474900589715786290544798) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690018337)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330403) (leaf 6644326435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 64328208785445) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8255332443))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4260105))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4260111))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4342047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4227385) (leaf 4227389))) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4243787))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 13422518344)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 37716295688)) (.fork (leaf 37984780302) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (.fork (leaf 4964915) (leaf 5046879))) (.fork (leaf 5128759) (.fork (leaf 5128809) (leaf 5210739)))) (.fork (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529))) (.fork (leaf 44834103871) (.fork (leaf 5538459) (leaf 45505274433)))))) (.fork (.fork (.fork (.fork (leaf 5554845) (.fork (leaf 5620389) (leaf 5636775))) (.fork (leaf 5702319) (.fork (leaf 5718705) (leaf 5784249)))) (.fork (.fork (leaf 5800635) (.fork (leaf 47653020231) (leaf 5866179))) (.fork (leaf 48324190793) (.fork (leaf 48458424905) (leaf 48861127243))))) (.fork (.fork (.fork (leaf 49129595467) (.fork (leaf 5997267) (leaf 49666531917))) (.fork (leaf 49935000141) (.fork (leaf 50471936591) (leaf 6177513)))) (.fork (.fork (leaf 6103631) (.fork (leaf 51277341265) (leaf 6259443))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27a8990cc7ffc111a1fd49e0cc7dc43d1a1fc29a0cc29c42a4a1fff0fc4821243ee12019856187ffc3c16162b0fea8efa6151a1fc295f4c304c2c5533e98b0982e2a47d31e390e924f7a63f560c1a96f4c2dd44bd135e98ad58201a4bd31d250f1c8e5a253d30c1505564c7a6169a16c30e618530c3bfa17fd1d74c98a415452ae98b61877f414c61fb49e74c56ac3fd63d689a74c2d34398614c30bfe8d4a261d315b505da8318c3e192f699fc8875026ed31fa50ae287dc276d31ff10ea08306c46d31fab0bd54f5a62ce21d250524879243fe139698b38874942d862ca90524879243aca1ff10ff58306c143615ab0fd5871ac16f615fb043d8781c6f5225290fff85dd414dd37a99594871f24f5337290b614eea62d8617bb043d856ac3f560b7b0afd8281c2f7a1cc30a61877f476513ea98b6182dec3ef615ab0fd585eec100e0bfb1c944f2a6187a0aac9654caca4605134a98b388201c3c0e15ab0e35827ac14363a289794c23443fe137298a618cca476531f6305514aca63e6a1fae9994c2d34398614c30afe8d4a63c3a0aac9294c57bc72531cc310948218c1545212985a68730c2986156d1314c560c15593a298ff88234438e13229856187ffc1116162b0b3a890a6291a1fc29c14c222c50530c130ec54c0a67792202992408ff26100e33911c3889f262b5609ea9de4c30042ce22cc90bdd821ec38f615ab0fd5871ac16d609eb05bd8306c28d61c910548871f428fa1edd0e9e8a04475212cc9860087ffc60e2388919c88ab447f821c7d0a3e87b743a7a3c711250851bc2a1e15351e2482dac2ed61f6b0ad582eac3f5609ab062d8256c3bd61d4115448e12439a20bb09e24c724415220c1105b08d782709316710e9282d342d860b6b0bb5823ac2b560bab043587fac11b6097b0f6d87fc42a621589059c82d942cc61cc50a9e852a429a2156d0f3c4aa2610123271053882d4c3c161f710f08830d271130c010538859c43ffe38b10e3e851f43dba1d3d140887eac14d61deb0a4d8296c3eb608bb1c38892842a1e3c710a37854d44be21f210e98824c439221f4f053782dac5262088d0ad5856fc3faa1feb04df8242c3fe21ebf0b0982024157e1753051f8d7c63c221f7092f8c7494169a0bb113388724416d608eb0ad5821ac3fd6161b0a6d855ec3db62b711078878942d7a091d0a8e87a8241e31d250b6182d94171216630a7182a8a56e316710e9282d342d861ff1058487d4416ca1d390e7185af4124a1e1d0a8e820124ce30c11061a8782c64e30c130a4982e8278e30b4d0b61830f42c7a33c09c38c30045d6216709838c30042ce20c3f0a5f872fc2d7e1ebf04df856fc7da238b10e3e851f43dba1d3d140887eac3bd634b11758c201c3c0e15ab0e3582dac14361c91054887c84492134b19f888dcc43e9d38b18600853ec6a221c6b0f90853ac392137318e9e892845022150f0fd5877ac293608bb1498851c415ea1fae9498c30043ffe1d8d0f90824c439420aa10e48829bc296a1fe9049f82dac111a0b3f0fdb856ac1352163b0edd858fc3f2a158d05df854fc117e087f05ff871fc3bfe167f0f7f855fc15fe14ff0bbf4fb4667222ad10e3e851f43dba2f509568c30042ce20b7b0fbd853ec2b561fab0e35826ac3fd61deb0a758da425ea316710e9282d342d861fff0e9e8928460a21fab0eb587dac2db61c910548830442e220b610ec482d942cc60aa30a5e82ab4187a3de09628c59c43ad61f6b0e48826242e21305185ed820ec5f213f918e68871c25f230b4d0fd789a84123a0af50aca4ce461802167104038281c3c0e15ab0fd5871ac16d609eb0bd58286c6d231c9105488ea463a8215c10b7082ec4792309890ff84b2462ce21d311248c544417621d090ff84c246391a1f709048c22343ce93f1195888db8443c227118e3e8928428f92b118e988d44438fa147d0f6e8b0426a23167105bd87dec29f615ab0fd5871ac3fd61deb0a7582ec439220a910e848f0462a221ff09608c74f43f5e28110fd58a782502316710fff87dac18361c910548830442a220b610ff8877847bc3146f0a9a8d7863caa0c3511b087fca53c31deb057a851c243c336e10e3e8ed8428f936e18600859c416f61f7b0a7d856ac3f561c6b04d587fac3bd614eb0ea082a442b822f618b7082ec44ec315310ff84ed863f5e0af51eb04cd863b16236186098782a7ac30c01173087eac2f561deb041d8c5863a821c710fe0876525cc30c010eb587dac2db61c910548881843a8209ab0ed5856ac175617db0eed8968240c30c010ae082f0438e21d951dd0c2fac5743086b061d4ce862ce21d310a8882ec46b431f510ff8496863a4a16c31350852f4154617110b318209416c926a185a682ab43ada32a18a4a87a524543163d05514f2862a4a16c504d48256249430b4d0b61872f4157a0aad041e82a8a5e43152506228272429313b2186008c8843f5617ab043d8b88429f61c6b0a758a48639220a910e8887b843a812e2185a6871f428fa0a3d1510c72f4155932218b3887dac18361c91054882c442bc21ff09410c2d343f3a099d05564ff06169a16c30e3e851f4147a1e3d19e0c2ab4297a0aa29ee0c59c43a4a1f6b060d85b6c3ef61c910548871f42bc20a990ff88762416c92ac1860082d34125215291c004b30638d61c7a9a60c3004100e0a070ad587eac3e3617ab040c87fa412523b418ab48750256830c0105a6855a43ad23241040c82174155a17bb043d871ec2b561fab0e358566c1336146b18204c90618021f1b044d856ac175609ab0b4d8766c60831d410f0c87b842d312f818b38874942d861f1b044d8526c2b560bab0fd587fac3f3608070ecd87dac2db62081124082d94144a16250ff882a8c2bc21e3d0f88875642b3124818e9285b0c3bc617e30551482062ce21d250b6182314298a08650ff882a8c16220abd056c4b40618020b4d0f34825a43a820aad0f70824a4147a1f110aac8266274030c0105a6820643fd209290a94879a412d2380185568a0063a821c7b1000c71ac28d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cb0f598282c29561fa50a4c855543f460b05053687bf2436b15250ea682ac414a216510fd2823cc2c260c33055985cac29321fa30a36828a2516b1d4d056187ffc2d1a3c350f26878343f861f3d0bb1825642c6a2d358e7c820743d0525358f8d851ac680929358a9287ffc121a23250f2282ac42a1126358538854942b8a1725119287dc2786b1fff0b4685a22686b080104d085684150128358a92826a42d8a0af89feac5f6c79d23fc49beac7ffc129a168d1eea4af56293a3ea499eac2eac2bd523d58fd587dea7bab1fff0aa6883e4129925d58561887543ffd29d585a6830b45da921d5946a8bee475a92ed58b618208c107a23a49d6ac75343ffe28d51082879343b160c130f058212c76a928d58ea6878ac1256161304898242c14963b5590e2858d256ab0b4d0a618a79439853d558b88872425aab0a0719c887eac6a3139558600871c428e217510e98875025cab16710b6187ffc552a1d8505c2874bc3eea1775044b85ebc70ab1d250f9a8552416ca16db0f6d87eac10d60bfb047d8ce5669d2147c91cac7ffc3b1a0c150bfe8730c2bf61dfb0ad582eac3e761cbb0add852d43e1a09b4954acfc542fb62dc50ad58cd947dca1feb1ad28a2563ffe1cc70bba8549a7e2b0c010b3887ffc43ca0c410ab08758417020af10e6387dd42eea1f070a938d6e4542a31e905fd87eac3ed63a158f9a82242542b0b4d040389f942b5608710afd8530c398617fd0f5a82ab43a3a099497f2c3054292a099493f2c2d34100e0c070ad582eac2bf61eeb0a618730c3e6229e58bfe8c79617060aac90f2c7cd47cc93ee59dd287ffa5dcb0c010afd87fec2b561c6b04d587fac2fd63d691ee24d3961802167105c885e4410e130e5851885a2241cb170904e84fd9616f61f7b0ad587eac76cb080705fd8c7a266cb1fff1ab287a5c11ea085e9ab2c7ffc3eea1775062b4a5963ffe08e70fba82c9a7ccb0c0105a687ffc6c721d950aca83054142a0aad048e851f416f61f7b0ad587eac1356080705fd8750463d23ba5847385dd43c2d33a58f038c7a2474b16bd0bde4f69639a2273896d2c23d42d2d35a59eb48ff124b4b086b0bfd4e6963bf60bab04ad4c6963f86258504164fa96113a082c9752c29c42a4a0ac30f228251450f132a585018798a454b15250ae28771478f134a58f2287e92494b0a710a9282b0c2d0a1e850fd24fc963b92082c9792c9f24135537258aaa8572417c93b25850a872a2564b168d0fb84cc96122609529192c53842a4a1d4d056187ffc3c8a090d0fd2854243b8a16510fe182f743f4614990a3687bf2444b1d4d056187d7411ba0a349212c74d44a0938258f0982a02504b0ac30bd18768c29313fc5860085f6c187615ab0435826ac3fd60beb1ee2c88e45ed12dc58bed830ec2b56086b040385fec63d121c58b9e820b27d8b15250ea682b0c3ffe1e4d0f0687f0c3e7a1dc504ac8f2842ec61fed0f414a3166ef235b917a2830027e8b2ba10bfd4bd166f722f689ba2c53cc3f4927458fca82dec2b56163a99a2c29c415861fff0a468a9e4428a0c1305a9858ac59f12145853882b0c2ca61e8b0be5856c43b621c750b048c8e43c852c459ec28e764293615ab0fd58c116100e1f7b1fe04fe162ffe1f4b041582a7414853b858e5d856ec667133858fb682ab2470b0bab0ecd4f61656b22d859d02820626b0b17ad0fee4961613ba08fd0fd14a6162a8a1fa298c2c7a542e3a3e858b50852525d0b1fff04468747a4d0b1f710a6982a342e261d2b0fe14f2162fb6083b1a42c56ac3f5608070fbd8ac12610b1d951b1c8fc16142a1d409782c304c2ca53705841882a024e0b1fab041d4ec163f56149a9582c71f478e2147c9182c770472093d058e92825243bc20a909282c5f943b293905845087502520b0aad0b9487502420b1525056187ffc2dc61ee30fe14e81618020b4d0a94824a4780b0aad05b487502680b0c0115ac820642ad21d290ea04801639ea3f789ffcc753415860acd0b6687f0a77f314770f2e8547a67f30a5704ae8575a7bf3152105404b7e62a4a1eb10ed8824143c6129f98aa68ebe4129921f98538876c42b621609137cc72243ee13af9853882b0c3ffe168d05468b3e63ee2150d0fe1493e62f3a1e9d05564a3e640021d40987cc5eac3a8120f985468f1e27ef3146b16608dde6135617ab0ad587eac2bf60a0718f44f5e610f624391abcc7eac18363d689cbcc220c2ae92979860087fac183615ab0fd5827ac2f562f689d3cc56ac3fd52a798fff87234291a3c79853882b0c3ffe090d0f068a1e63ee21fc30a6985c4c3a552fb98f0687f0a6f7335b90a38888e412621feb1a54856ac2bf631e89adcc27ac2fd615ab0e358201c3ff631e89f5cc29c415861fff0ec582e2c1826161305a9858ac10161f710fe18543414a928b9860082d3456b216a105b48a7a4132927398e9a82854296a33398b6187ffc3b1a30e8969cc7494169a163915ac8206428fa1729106c4f8e613461d630fe14d8e6169a15950eca8225453d1323984d187432447316710a38871c412622f28921cc30042ce217bb043d871ec2b561fab0e35827ac1836146b0a38871c411a21cd11aecc7fc412621d409cecc2d343e360b7b1a6c48766180217bb0e3d856ac38d609eb0f8d851ac38e208190be08750269b31c7d0a3e8ad6410320b6d106cc547415593f598600827ac3e3614710e508ad663a4a16390ff448d662b561fab04f585f6c183615951eb482a8428e121598aca8765428fa1c7d132cc24743ada0aac952cc300416f61f7b0ad587eac13561feb0ef5820ec75313059860085eec10f61c7b0ad587eac38d609eb0bed8306c28d63a9896ccc3004100e0a070f03856ac3f561c6b04f585f6c2f560a1b1d4cc76543a823d69168c48a663fd63c998ad582dea59331fff04468c86466c2094c944cc304c3c160834904cc30042bf617fb0ffd856ac10d61c6b04d5830ec2fd63160968cc7f0438e135198600877ac107629198a3882a842b29211985bd87dec2b561fab0bdd8201c17f6) (ReplayFast.packedGroup 6 0x34e504f5857ac17d615ab05d5821ac2f762ec30e4d8305456b22da384b482ab26b470c5b05ad874e417f129a3851d871ac153521a38bff8209c2fce16af0aaf875dc14ba34a29951c5ffc3a2e0a9704ae85e5a69470b4d0bff82f7c3e6e1cef056f875dc2c3e0b9d1391cf5e415593b238ad587c6a56471f1b1991c56ac16b523238bff82d2c2f9629229a91c200411821f410adc4a48e153a16429891c5ffc17ca1fdd0f2a4b88e6586149d04164988e3ffe16b7047a8245a64471fff046f823d4132d2c238fff857bc11ea14969c11c30043f8208210abc4808e16a608d306098744c396614b31e614af0e2b1e09c90b7b48f0e188a16b89ee1c26ac2f5615ab0fd5827ac18363d690a384870e157a0aa29f61c586411b12ec38600859c41722085104788ee1265872cc30ea648b0e2c561fc29e61c28643a312cc38af4827b415d124c38495884127187081913d48c30e4b4a1c9a9061c56ac2f753f439af4892025e871cd51ba1c71f44e871d3b05d585dea568735e90afd4cd0e2b5617da91a1c59c43a4a1e890ac482d924a8728290aa64e50e169a16c30bfe877f467813e438ad98304c396536438b618730c298634e90efe87d8c10f60aa31a21c7eac140d2443860087494169a33031441857ec3bf617fb0ffd856ac1756086b0e3587cec2f760aeb0e5d8726c2fd6081915ac8547439420aad0bfe82ca411da240316418552428e12c838a5a859c4176a20e504da4a20e398634e9040185ff42f7615ab048d87c6c560716a9040c4cc0e520623038afd85fec2b56086b04d585eec4005290385a685b0c298634e90fb1878742f761fbb0ad582eac3e361d7b1d0085af268070b530fb84900e2ce216c30ffa83034136920038e4d8f6127ffb1db304ac4bff614e20b530ae98f0d43ee12bfd8a9e82db4103123fd85d58226a7bfb152504098784c182609130fb9824ac677921fd85b685aa27dfb27050fbd4bbf62a661d3306098584c2f661c73117ec54e43d713cfd860987dca59fb1fc30b2287e9249fb1cc30a61877f461fb1d830551483f6169a1cc30a618c7a42ffa08070556856ac163a1f1b15ac4b5f6157a14bd0fb4495f63f86397d95f48762a52fb15250edc851cc38e60c130b09858ac11e633bc953ec2d345fca0aac913ec54f4297a17bc963ec5494135216c51c3ec5494188a09c905748fef62a660b3306098244c2c5614f319dec84143f4923bd8bff82f7c104e16af056f8bb947d7a325d1f6e8f5a27d7b0c010e9285b0c3aca20bc9d5ec30043a4a16c30bff894f417be08270b5782b7c2a92325d105ec578c17c60aa304038281c3c0e15ab0fd5871ac13d617ab050d8f7124a7b0c010b38874943fc6283d12ee855843ac217c70f13855243c721f1105b587dac2b561fab0bdd8ed92507b16710e9285b0c3b0a0b850e57876bc2a921e3905b28736c2b5617bb1c2a858ba4bbb1d251cf68bb9429861549156e4fb7618360a1b0fd5871ac10f633a4956ec7494169a16c3192e8737415ba152d0491878e446ba17bd0ebc82dec2b561efb0fc14ed762f7621d90ad58fd6246bb1d2505a685b0c73da3a5d0e6e82b743d9e17bd0aa487dec60ba265d8fd5877aa74bb1d250aa48c976487228c4912ec5ffc48ba1d770b2e851da48bb17ff0f2e855742c3d305d8b38851c438e21d310a988234452f21ff095cec3004169a09eb05f5856ac10d609ab0e4d8ad641032219d8ab4875a452092e9d8400875343ffe1e4d044685a34151a2ea51f8e82f743f4614990aaa821b4413b1ec105f24fc7610020a710a928753415861fc30f15824ac3a561613048985c4c11261db30f0987ecc149614d30fb88542461da1ddd041685cf45fda1fa504ac82ac428d21da9043482a0412a21c8497f6c54942e4a16c50a9c88fb257db24810e3e4cfb63f56087a91f6c5bf475da0a510a7a4d7b610e227c90bdd4e7b6169a16c30abe8215c5dca1cc29776c206416520aac9376c200c39853aed840082a042e2a14690b2c854643d721d510a58872c42e4130ed840087534293215550f60871b417c93b6d8400829c42a4a1d4d056187ffc10261f13042982d4c2ba616330ad98782c10961d4b0ae5858ac395627cd05c587e2c2c261713056982acc10161ecb0b95873cc4c5a30ad0fb8879142a1222ad0fe182a343b8a1f3d0bb187e942c6a09590bf682c8416f2082d0e3482a043bba2f8c9156c753417ba14990aaa87e8c15721c6d0f7e4c2b6100215250ea682b0c3ffe168d0ae28f0d47c5a1fc304a282f74293215550f60871b415021d2112ea4f8b63a9a1f3d1fe685d8a4c5b0a710ea682b0c3ffe1e0d048688a9475f21fc30fb887cf42ec63c351fe6c58d412b20a75169a49f3614e20ac30fff8df546d9a088d0f2687834121a22a50fe187dc43e7a1763043a8f0d26d9b0801053882b0c3ffe398d1f6285a34151a3af90fb887f0c5d4a0bdd17c682a042b523b4c9ba6c78144e9b16c50fd24ed366aea34351d268202c18160a0b0b058584c12261d130b89823cc13961ed30455826cc52693a4d8ea68555412aa340d04ea87e8c2e42086d0a5882f942a121ef3048985b4a5f1b08010ae4852643d6609b30e8985c4c3da6160b0a8485b042aa9398d8400829c42a4a0ac30fff8a3d42b8a0b250b9285b143b8a22a50fb885a0c3f861e4d05ee8e7d42aaa095504ea82f546aea390d05008294429821e310a8485ac415a6250d8b098794a721b08010ea685ffc150227f51a0687e8c10da082d05f2830742de6169d0b0985d2a681b1d4d0f95822ac12261d130f7987acc17ca1c6d0a4c49fd63a9a1f990a3487c64105a1eb304368744c11561fa29cfac20043a9a0c0b05058582c12261d130b89828cc3da608ab04d9854243f4614990a3682ae452e928f585388549415861fff145a87dc4121a1e450f2682a343f860bdd163a8d5d662ea16130b45853d252eb0ac105144c5d62f260ad305598202c2e5615090a4c855543f4609c1055c8754258eb152510da8542415a616d30f698274c2c2609130e8985c4c11e6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17750bf74b76e18020b4d057287b9411a929db85f08566443b734db0ecd4fb6e2e6a0be10a4887ef42b320b590f0c4cb6e131a0b88916dc5cd417c214d4966dc74ec69b70bab0bb582a4271b7177b05d58766c41b70be10acc4fd6e6bd2159a97adcbe6c100d375b93cd8be6c76b716710e9285b0c3fd60c5b04038a86c154608190a4d87eac2db60b6506128789416721ff10b68871e264b7173505f08ec4a78b70b0d19524b16e3e36089b0ad582eac2d361d9b0f0c87a627f3717bb17cdc56ac3e36081893cdc256c1756089b040c4ce6e127a1d350e3e4f66e3a6a17e5049e8bd0a4b370a710fff822342d1a341b16fc4fa6e111a094c974dc29c43b6215b10528822243ee1329b91c285dea45371d4d0561859f43cfa1e42924dc582416a1389b85568a26e2f76087b0ad587eac16f60a071240821f276370b5b06024ac6e2fa21f70998dc75343ede1eef04164b46e3a9a0a7d0b6f820b2723708130f098c46e182609130fa987ffc2ca61d8b1d0dc9cac2a992a1b8b38874942c9209490ff84b06e3c3215989a0dc29443ee1241b8e9282dac11d615ab04358201c3db6296a9bf5c27642bb208f69df5c29c42a4a09e9059985ccc12261d130a798554c3f4a0a090ed8487ae169a1d5d05568830c2cf526eb85288ebae3fa20a809575c5a6c3f363ec29175cc3ac49d53ceb862d82d6c3a7217f89275c54942bb209c919614c3ae2a66173306098744c10260b530aa98a1aa56d71fc50bfc4cdae2a4a1fff0522824343ec2150892b5c20047356152494b5c920416c9316b8ad582daa42d70c1304254f9ae3a1a164c9735c54e42d71366b8400829c43b621e911935c5f2c14560c130b898204c16a61d531435c76c44aa615b09035c5494290a08850e8b4deae29fa1fc293d5c74942e8a16d10abc4ceae100215250b29820cc2a661db11cd5c27a43dd20ac11b95486ae100215250b15824ac3a560c13048985c4c2ca608330a998784c29a61db10ad8827a43dd20ac112a98dcae2bb216289395c87e412993b2b8fff85f2c4616082a9195c2a4439222c910ea0853445ec1392b8ba387cd47c55312b8a388e5544ec13e2b8600859c4169a15610be38789c170e0a9105b587dac2b561fab0bdd8526c5dd9302b860085eec38f615ab0e3582dac3e36146b19e5c2a4439221fe91182820626b971f1b0a4d82a6c2b561fab0e35825ac3fd615db040387dac2db60a3b124082a443922147d0e3e8b244494225a09865c2d3476ba2d5505568920438fa0b6d0eb68206453461d949ea5c71ac14752d4b8b818d52e3ffe088d0e8a859d2529709eb060d8281c176224810551854c4184a1ff10ba28cdca449717bb0e3d856ac38d625349225c22342ce9384b85a685b0c39ba0add0fde4fe2e71622ad097c5c21ac3936081893c5c30042ce2156105c382a4415a21f6b132e871c24b171d250bff8271c2dce1e5f0aaf87d7c3cee159706278207c7cc60acf0aa482b4415ea3b5d15ce871c2511709ab0bd5851ac2b561fab0e3582dec140e1c7b1fe04cc2e3c1a3be89185c304c1226178b0aa682534121a1e0d1885c29c415861fff05a9858ac7831260b9d91826aa74170bab0ed54a82e3a4a0ac30b618250c2a861ee904418740c3efa0a570fab87f0c2d4614fd05ab82b44168a1e290abc8796c12b615ab05d587fac100e0adb1eb489204154636f3861282d924de71d0304ba4ebce76e61ffe9579c2b0c3ffe084b05258304c12261d8b04958bdca51e70c130489858ac2f162f738aa6825343c1a24289db9c553454f2094c99b9c74942f76087b0ad587eac39b60c1b14b9cf5a416c931738a928753c290a17169739c29c415861fff04258292c182609130ec587d4c125624738aa682534121a1e0d1e0c481ce3ffe151f047a82a5a6f671fff0f068ccca776715350fff4aece100221b317908286429c208e104598a0cc12260ba91c12486ce5ba615249f59c5ffc2a660b4b0574827a42f921c9c9959c73842aa922b39c9485b0a79670b4d04038281c2b561fab05bd821ec5442147c9f99cd10c49012f338ab682ab26e6735d30ea649cce14e20b531f298bff266670afd0fd148cce2b5615fa9e99c2a043ee235338508877445ff939338a9982d2c65861c9d0af44f8ce105a1c9d1b19c212c18260b4a9d19c5494148a16510fd285ac4586716b90fbc854e248671e531c19c584c38e528338a9287a4c396614730e7083114163228d3050c854e4116609130fd94b74e188a0b189ae9c9e4c17c925d38e9287ffc3b1a08030e61877ec1756095b0e5d856ec2af22ae90fda85d143e192cd38be48a34c15d217790a9c4a34e3a9a17c90f5c826b42bd12f538538875343ffe0b510486830242aaa0be50436856b42a8525538400829c43ca2165105408f94e3ba21f709729c75345c4615e89329c7ffc5b4a169e9529c7ffc2e0e08f504934f14e14e21525056187ffc75f2090d0f0687dc43f860bc50ee885a224f271c6d0ad6857a257271e0d0fd14ce4e4326152491c9c7f14144a1ff1059c85b442cf139938400875342e92349290c9c22143e0a0c569749c2d443b61369385a6826d42b6a156d05688780a452715250a7e859143f45349384008753416920ae9052b4c24e49022b049049c56ac2a753f13842d82eac180d371385568cfb4140d3b139ba18235256271fab055d4cc4e3a4a0abd0b1285ef416ca08fb043587b6a522716c30eab82cdc156e1dd71212874d42fb6083b0ad587eac100e1f7b1240851f438fa0abd11504c04e38d61e069009c56ac2f763c8497f1c2d342d861cdd056e8227c484a1d35041d88f543f7935e38b0c853624bc717db0ad585eec100e24811e424fb8e51721f1b0e4d856ac10d61feb05f58f5a444713ce38f03871ac143534e38b3885f6c187615ab043587fac17d61ff1046885ec24ec7162f19b14ed8e2ffe21a30b0f4cd8e169a17470eb3821bc3bae0a1f048f851dc2b3a085d13914f98e2ffe155f0f3b82574103d3a638f1e82a8a54c70c0105a68790412821de7050b82a9c134e) (ReplayFast.packedGroup 6 0x9a9163e82ba412721dad0b7c89d3e2dda082c9da7cb53c2d3e33bb15828da1c2f752d4f8ea687ffc78f214e10a848e93c38fa1edd0a4c854d43b5a37249d27c20044a1e3f8b1cfb8315a789f16ed1aa54b13e3eee1cf514278eaf43a2d284f8400856c43b620a510540820c414ed278f8ec18530c2bf61dfb05fd856ac17561fab0bdd825ec3ef62b050e3e8fa3e472a153c9747c7ffc7d72154c9347c2d34100e0a070ad587eac16f6087b1e54871f2491f08010538829843cc21f189047c75342c56092b06098244c2a660a4b107b827a42bd215870ed48fc924a1f0b7b0fbd856ac3f5617bb040382fec76ee085e9307c7ffc129a2c990ec58fedc18b228989607c7ffc2e06088d0ea682b0c3ffe09a3047e8d15a5fef0801053885f2c14560c130b898204c16a61d530fb8897de3b6239f78ad88a7de14a2370498fbc5c0c105921f7856187f0c2c560c130b6585f2c55ef09fd0aa14cbde2bd21dc90400875342bd209e90ae4876a42b522676907bc784c16660a4b1bbbc57a43b9232769dbbc73d463d12b778ea682b0c2bba1ea3041687c0c2c8525778400830043d9215c90f3c82a043da20c210ea0499de7eae082c9d3bc2af429b12a779fde8549264ef1d4d106b820b278ef0a8d0bb14b1de105a1fc305258244c125528778ea68762c46ae178a9fdbc29c42a4a1d8b0fc58304c2e260b530e798f6de694a1f7096dbc29c42a4a0ac30fff82a24178a21b792be859327d6f33d504ad4bade17c20a9105b5853ac2b561c6b0bdd8201c29f624811aeb492de180216710e928a4dc546e35d70ba285eec38f61ff10ad5871ac16d6146b0548872444a6f09e10a8887502526f1feb1e4c884de18360a1b0fd5871ac10f61e071aeb4a8de66e62821101b8f5a43fd60a1b0ad5871ac16f630378f038ac12406f1d2519b982d9450421cdb0f6d856ac10d60807047d8ac125baf241b05484d75e50422b0492ebcf7a410f539d78b4d87e6c6bc531d78a688750243af088d0b264fb5e1356146b0ad5871ac16f61c7b1410871f245af1d4d0a9985ccc18261d130425830ac4536082c906bc9d5c10013f578f2582a042e260b1293abc57a413d215c90fd482a0246af0c1304898212c1666082b04168b95c13d131578ea685f2c67562e578ff68250a6caf0a710ea682b0c3ffe15f50efa8317c3abe34578b26820b442d61d8a942bc75342ffe3e32902bce26c16993f979885859325f2f33e90b264de5e1586162b0e5585d8c3f8533978ee287f0a472f17ff1c994f65e2c76093b0ad5821ac16f6160715f64c65e184a0aa290cbcce4c40d61f76974bcefa42c9936978600857043b820978954bc30043a4a0b4d061c82d14562e14c90564878dc166e0ab71e0b87a625e2f0b4d0b61855f42efa1678958bc2d342d8635170b6e8e36c7095351785f08f85a4a2f0b0b0445822d412e9311785568247415293e17950b85b9c3ade1f5f1e7d8889a542f29e71cf38285c602d3c178acd8766c2b560bab040385dec52f530179ef3856ac2a760b7b046a8ce6c490216070fca821ac12753de78b1d8201c490225e78fca8ec4a73cf36671d734a79e18020b4d0f72827bc5bb63b131fa1854ea75cf0c011073876643e521d4104d585eac2b561fab0a9d878ec530d20e7860082d342d86159b0ecd82e6c2b560bab0fd5826ac100e177b0aad8750467361ed10f94892042afa15789b33c3004108222671c338d21c7d0d226785a685b0c2afa177d0f118c19a70cf339b13a28ec4a60cf1d2513d38ce6c38ca1d6512d349e9e2ef61f7b05d587eac12b61d3b041d8929c2cf125a79b93859e42da228a71653856ac2c36163b0edd8f61c530e1d3b05d587f6c3d292ca78bed854ec494f24250b5a87352514f16711e9387fc47e4f24251793ccd0c3fd537278f2d8556c2b561fab0b1d82cec530d3d278b3885b442d6a1ff10e6a8824c3fd531278628876c2424f1e5b1991820125c4f16530aa98304c3a26084b0b998b94a444f1d2515fd8909c3aca3d3a9213c7494630e17e512a38ce6c51160b7b0bbd87dec11f615ab05d587eac10d61feb0b4d87cec2f76080705758546c3b361cbb0a4d87b6c16ca3d851e63852d4718d3cc78b618f66c51760b0d05514e31e2ce21d250b6185f843fc209d10ff887894144a0aa30f0c82c343d3217b5060182aa24a8f0c010b388749438ca1de312408201c180e0a070b038781c2b560bab0fd5821ac38d617db0a9d8786c177617ab049d8286c530e17e10ff0875043fe21e951ec3c30043ffe1d8d05508528465b529878fca82352630f3a8715dd8fa1e490208071b43c56ac2fb624249d43c59c43a4a16c30bf28d21c5376339a9a43c30042ce21d2505a6871944902080706038281c2c0e1e070ad582eac3f56086b0e358796c2a760b7b0bad85eac14b6087b049d8286c3f7a1f950baa823542e1a0ab50b5a85f843fe215790b3c8750411520b39055682cc42ed21e1d06024afee2ce21d250b6187fd4141a17e50baa854ec3a76173b0ad582eac38d6169b0bb585dec2f36339b0eb28fb6a79f716710b618cdec56f63b7b0ffa83034141a0c4f0bf282b4415ea317a9dbdcf5ec72f52b7b857a8bf8a66f7154f057a8d9ea7af71d250eb28f5a44532339a9cbdc2bd45cf5297b92408ce6a62f717550ada8ac4c16752e7b983d8a1ea6cf70b4d0b61855f416fa177d0bf282b44176a16790f5d871ac3ab5287b92408beea60f70a070fd58d4645b312fbb99cd87dec3f563bbb9a8c8a9625777339b19ddc7dec3f56083b12124b6ee484a3ba10e38496ee1096311b05254a6ee16f6177b047d856ac1756086b0ff58201c2a0e1edb1e2d82d9415461e25145d87f843fe128bb99898e0ec17561e9b0ecd8b06a6e770c0105a682b943dca1c6f049e8c96a7a7716710b6182f842e6a1c7d05bd85dec2b560bab0ff5874ec54361ff505068535264770be10b9a871f4587714fb0e35853ac1521383b8e9285b0c15b6177b05b28738c2f7937db8a7d871ac29d53bdb9ee08fe2c67b71fab043d8ff027bb7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b138f8c0aaeec31fff0bdd8201c560a24a10b4f82a3c2a6a088d05268f1e43c2217d10b4457586b9821c7d05a69918418ae34350fbb97184d4c215ab0bdd8201c98823fc10fed828ec17561c6b0a8d82a6c10321fe9169c82db46f3e16a8b530c30043e3617db0ff4876542b2a16a11f82571861356146b0ad5871ac38f639d8b230c7ffc7af23fd52620856547b86085f0a8a85744412140618e9285b0c39ea61a10b638271c2dce0a370baf8288cb9823dfd0a3e871f4d34215ab04f585f6c2bf640a10eca8730c3cee1eb51a1a8565c2a921c70b4d0c26ac2f7634e91fa293102c3430801053890a8418c216610f308741c188e0c272e60884142c561e2b06098584c39661db33a6050a862d866c210b238719c39ae15af0b118f7f4b98270a10bdb8d0d4757a0896b850c51f438fa64212050c3004169a1f1b0bed879ec10321fe912128565416da151d0b508ab042a7973218a5087502a64308a705938d0d4154d7d218600859c4a4420b910428827c42be208f10f0b9648639ea69218b6187ffc3b1a3acf0a3e871f46c8615fb0efd856ac175617bb0403872ec2b762b051ca1876d414c61f0ca910de0842b5e175f0fef9708639ea6c219d67851f46c8615fb3210c56ac2f766180bc10c30042ce22105153b8f7f42c561e2b0495854ac3a560c130b098244c3a2617130b298734c39660af30ff98762c3b66090b0a4585c2c149614b30a69822d48d821df105f882e042a4e1cf51d67851f483823642b0e0c2db4395141c185a6857ec2ff615ab04358576c18766d010aca51b0610020a7131a0859843cc20c470b638249c39ea74c12e60c2dec2b5609ab2fa05d3062d86147d0e3e874f43dba1e5912478561c130e0abd0f1e828f479660aa2afa0c2dec3ef615ab0fd595d062f764a40b3a0c2dac2fb60c010eca85654142a1d410a5087242c68316710e9285b0cf5024181332085eec2b561cdb05bd857ec28fa4e410e7a8d90c39861d8505c28735c1006680105b2539062f5e72411ebc9f102cc837d810bd785adce882724131205290610764c40b920c2bd4f88152418be8856c2c4834c411fea9f10618ae15b10be88217a9883308506005d1063ffe09ab0bd58fb5c511615ab0fd587b742c1e0b7b0503851f473b22b050e9e892843eee169f0547883dc2d1a15350f088293412b20a350a748315429317d818e7a986043ffe1f7b1d6787eac17f614c315aa8240c2e9e1d2f051894606391a0974b0c0dec0428f941818b61828dc2a4614df0e7a9340428fa7b012a4083002f5030c01053885b0c3ee208093a80828dc2a4614df0e7a9340428fa7b012a40c5eec38f615ab0e35827ac2fb615fb0a358730c10060c4f14358565c3b2a1595050a87ad43a820aa104385ec06169a34e90afd85fec2b56086b0aed830ec2b2a36393680c247429294d01af0082d32ea03167105a685b0c7ebe317f0e7a8c3fc3b0a0b850bc28735c2c4652012f00c2dec3ef615ab0fd585eec3df6083b05fd8ad5429861f830e8e85652a4031d250a3e871f43a7a1edd280085eec2b561cdb0afd82d94398608033400c263c50d61549044b5400669d215fb0efd85fec2b560bab0435826ac16b6097b0e4d830ec49fe092f18ff85edc7b0a3e8e98ffc2d344bde0af7060c828f45c420aad0487878742a3a0a590bfc826a42e9d24ff85a685f94187a3116987fc2d34759e147d0e3e8d90c2bf617fb0ad5821ac2f76157b0403830ec494216bd048e8565262ff16c30bd785adc6fbe147d0e3e874f43dba2a3f1bdf821ec3f560a070551858f43c7a169f0b07897bc60562c4e9bdfc59c43a4a273f04038781c2b561c6b05b58736c2fb60a1b0ff88e764589e38bf0b4f897bc1832160f171082a3c14b23f3f04d482d94104a0bce9c5fc2d342fca268f048e87a527e7f25ef0b0782a641521273f8ea682d342d861fff05518ff046bae083d0b0785a7c155a15350a708f1e439da15550a4c871b410592a3f950d8306c14361fab0e35821ec3c0e303f104f8b13a607f3fc11aeb8583c4bde169e9befc59c42d860b7b0bbd87dec11f615ab05d587eac10d61feb062d8201c12b61edb0ff882a8c54361d251d378315c50d61db10ea7831443e8a0a0305b2859e4104a0b389fafc59c43a4a16c30e918208c663e2b1f0b5b8ce7c16f6177b0fbd823ec2b560bab0fd5821ac13561feb0bdd8236c29361edb0ff88f6143fd208190f128de7c3a9e1cc5143582d947ad20c569bcfc3004169a1d2905948f012673f147d0e3e852f43dba219f04038abbc2b56302b1cec4867e10020b4d0fff8827c605635d705568ff042d3e16ad0b078f1e42a6a14e10aaa882742931209f900f856ac73b2087b138fc7eac18362a1a958fcc47c1699331f8e9282d3473262c4f1e77851942cca381f188fc73d4759e147d0e3e852f46c8615fb0bfd856ac10d617bb061d82ab43ada1d949c0fcffbc16f6301f8ad58807e3fd62a1a9ff7c51f438fa1d3d055e87b74151e2aef1cf7897bc2d3e2937150d497be795e1ffe9cf7c20041832160f0f2c8ff042c22337305408ba6c18ad2aef8f03871ac14362a1a9e77c2d34635e0c1910378583c4ede147d0e3e8a9bc297a0a3d1b8949dbe2ce21d2505bd87dec11f615ab0fd5821ac3fd61edb0ff88789416ca0b450ea78a1ac18ae3a6f857a8eeea54df147d1fe0874f4157a17bb0547856ac3cb20b6b06088724240df1cf51d67851f43a7a0abd1b21857ec2b5617bb04038ff044f1e08f70a7b826a414b131af8b618246441ee28af1167873d4400a3acf0a3e8738c585d3caf9e3c853842a6a155517c68dcca515f08010ea682d342d8608070503856ac3f560b7b0afd821ec28fa1c7d0e9e87d8c157a14bd055685ab42ada082d11cb85d0c13da15c9054782a042c2209589617c7494169a22cf0e7a89e3c759e147d0a5e8d90c2bf61dfb05fd856ac17561fab062d85eec12b608db0b6d82ce472860aad05b285ab4398a257711cb4eb3e7d523f65108c8a26a459f08011da782bd410be25f7062b4e33e3a9a) (ReplayFast.packedGroup 6 0x1c6b04d587fac29d66ad0b624db6243a494c498561854cc2e660c130e89858ac1856154304a182c0c3e061fc3047e88b5aff131d253ff885b0adf131d4d05618550c12861cfd0a7e82c0c3e062c76b5c4c244c14954b898ea682d4c3ea60c13048985f2c14967988b6c4c71943cca1d65120d85242cb1317cf0f378d062f313154304a1873f43e06082cb8c4c76a4105951898ff6820b2c3130bfd053c506262ce21d250b6182194104a0c250ff887fac143615ab0e358796c3c0e0a7905fe82a8ac5131d2505a685ffc2e5a17c70ef382b7c2bbe1fe30f1c983c2f1130a71056199c243ffd4889853882d4c2ba616890fb85022614e20ac30fff8762c1656164d0fd199c26291a1c8d143c5ec263a4a1d650ff19f1c296131db10628855e2a61340113d9858c26100208130ad982a042b521658a684c2acc2d661613048987f2c13962af6ac84c7d1478b5690985388549415861fff0a8687824fc131fc30e8c8771414314e098568874943fc608030b7a82ed429761cbb0b5d87aec2b560bab0435871ac18b615eb0efd82c6c3ab61fb10fa1872a43cf21df9059c52026188a1fa4b804c594c2a66600984f4949c42bd17ff185f18578c15456ff18e9282d942cf215f9059c59fc6120e51710a835efc61726165317495afc612061742a5f8c29c4158620f7197b9d3c4122615330e998bbf42d660c130b0987a8c293217b30e39830245cd571f185388549410960a4b06098244c3ee61f531bb45dbc6122620f6ab78c20243ee166f184258292c3c960c13048985c4c2ca61f5305898a1aa85e314a126785f3c613c215ab05b582a4299e309e10ea05d3c614e215250561883dc411e09130fe187d4c29e61dc51edb583c63a4a0b4d0b618737415ba08a30a5182e5c10fa15491fc55edc6169a09ab0a35856ac38d60b7b0e3d82ab42f3a0c3d0e3e5b5c614e21fff0b298762c2c9a1db10ad8829444df169718538876c450d6249aa8b8c56ac175609ab0ff585dacd5a16e7185618268c3b46166cab38ca6142a49667185388549415861fc30e8682d8c12121fa4a938d9f44100162718ff6827a284e314df3e38c315c2f5e15270f0b8577c107e2028b238c304c12260b530b159a1c62f165d30a438c30042ce21d250b7a8200c15a23f790e61857ec3bf61ffb0ad582eac38d61feb0f9d8256c397617eb1eb487ec42a621d310ff8852d43a8217451c1182ed28b6315fb05fd966c62b561fab04d587fac3ed66ad0b0d8c29c416a6088b335887dc2dd6316513b5853ac63f560bfabb58d0d443b6156b18b0487432cd631fff0be894602f5631cc10ed856ac6116216f5129e52ac62f8e1de71fc58e12ac563162b2158c5e2c89617cb18fff8212c14960c1304898762c125644b18aa68253414e20ac30fff85234391a2cf8b058c730c3b6a1dfb05d5872eade63093d0e3e89d0c45b5573185388782412121498bd98c272443655b3184468567ad6630a71056187ffc420a2472b198c292c5ce609131261574c63ffe210514fc534c614e21fff04098784c182609130ec587d4c9263154d04a6944c6121a2b24b098c22c4c7a14131853882b0c3ffe15f50efa82932ec632e9b12cd88892cc63173511f49e8c6efa21d250aa48ff247f162b050bdd821ec2b561fab05b58306cd5a174318f7a9f644eb216431845a859d2886315c9058c5e0c6759e53510a3e95744560970318f7a9c942a06315250fff8278ca7a21fa51e7e8212a9fa320130bed5df4628d62cc12e6859f462b621db10a9082b0415016bd1849e8f4ec647573d191f49c942a7a32bd50ea658f462dea3abca1e8df0443a997dd18bba854babba353511d67851f47f8255d195a18d90acba31d4d0ee4857a43d5a0b18b4e8ca4dc93a36ad138e8c2dac29d615ab0e3585eec100e14fb158253b4616f61f7b0ad587eac2f76149b226856b466d2e1d40b568c30042ce22a1b1e8282a44392225370ff857346135617ab0ad587eac16f60a0715825134656b2379f040c5634618021fe50b94929443d2950d1860088674169940d18fff854d4111a0a4cb7a8cec8454361feb060d8286c2b561fab0e3582dec10f61e071fe054d46c4a216c2b1a8c58f4765143519219826e2faa30b4d04d5851ac7dae15ab0e3582dec2bf61c7b0a3e8730caca214c2b8a8c2d34398614c339c8820ec3f561f7b0a3e871f4aca31e1d17995994629a21c78a328c300456b208190e94929462d421d40b928c5b0cd0a262518bdd821ec2b561fab05bd857ec140e54518a3e871f4398614c32c28c218c7651685185a699a442b56080723c882fec2ff61fab043587dec18762158abc8c76544cb21594a3c8c730c298627a939c88fbf428f9739185a687654a5221594a1c8d264418017d91860085eec10f62359182c5d646180266910ad587fac100e3d693748926462ff61ffb104c821ac38d60c3b0bf58a462dd230b4d0b618730c852214c2b348c2d342fb615fb0eca85654398614c32948c5db43a3a0aaca148c7ff417fa3ae8ae48c753413922c7d11cb828643d5a21b2a248c5ffcf4221ddf0fe38209c17ce17e70b9b82abc2d5e14ef0aaf8737c2fbe21051efe873d42c561d2b060985c4c2ca614d33f08880142ffe23bd0bcb8a1ac3c9e08030e61857ec2ff615ab043585eec18764c40a888da9842b5617bb23085f8462ffe200511de85e5c686a1d7737b0918465b8a4c40bd08dc844105e096f2e10857bae4236411054282cbcb8420baebe08c5bb413da16f8b608c20043b6215b10f288ebaac82367e10a578597cb84209deb408c200413d215e905d482f24150140118e5982acc18261613040982d4c3ca6286ab3f0c200414e265e10b4887a4413221ce70ff38585c420a1cf50b158304c2ca609b11d5e8749acbc30c013e90901842a4e09270bd78537c3c2e16b70fef884147bfa162b0f15824ac1826161304898762c3ba6148b0b85822d4bac20af5042f8315c686a1f772e309bd8473b215ab0ff58a86cfec21f7b0a7d87eac38d6149b0a758cf2afec3147d3bb0871f2dec3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53510ad58263c2bf626eca73cc54943ffe34e90afd82fec2b561fab0ff58201cd3421f6b0b1787fbc13ee61313c188a86c49420a9705f782a4439220b0f0f82854d416c20c113edc8d0d4d4b21fff23dc8edb418261d8b3b2c8df528f7315250a5287a94420a14990f158823c2c2614e91ffe5f6e610260a130f098304c2c26091305c98734c396614730ab987dcc15e61ff305458762c2d960b2b0ee9876cc12161dcb055587d4c12562105395c5aae6759e5f410b175cae63ffe1c7d0a3e8d3a42bf60bfb0ad587eac3fd6080734d087dac2c5e09f73c188a86c49420bef054887244161e1535359882d841822262d174e59ce62ce20b4d0b61977443fea0a0d06279fa64de6208030f688730c2bf61dfb05fd85fec2b560bab0fd5821ac2f7609db0e5d87dec18764c411201871f43ada0914a71cc74942d861739246c8271c2dce15230f1c92762947339d90ad587becd0721fab0fbd871f428fa34e90efd85fec1756086b0a8d8726ce0b1683985a68526c17f61fe90a618ad54163a1f82afecc30042f763f9b0ad582dac3e360b7b0afd87fa428fa28830fac87704112163d985b5853ac2b561c6b0bdd853ec5c4175d984d5851ac2b561c6b05bd857ec38f63394a4ecc30043a4a0b4d040f9f544b982147d34d0856ac2fb615fb33a099a442b2a1d950a61851943f76147b048e828541756086b0ea085d6c13f6165b0b5082a843a7258d985fc87e0ad1b32921060052366cd32479939e8989643a4a1e3929a89e0c4759e1c7d0a3e87b746c8615fb05fd856ac3f561feb040387dac494258a9202c984c454361e1f054b854943ffe0c490fd782fbc13ee0b0f0aeb828bc2ace1fef060f82d1c2a6a5658bb2cc7dd42fdd565985488724416c20c1117909a96639660c130b158841476d962598e92878e4a6a23acf0e3e851f46c861dfb0bfd82eac10d6151b0e4d851dce0b30b4d040c8b4e443f940598600859c42ac21d61044853e666faa4d312bccc762cb852178aa3ccc30042ce20b9132cc5ae662a4a14a50f52884147bfa162b0e958304c2e2616533accc534c50d555998f2882a02cb330c010b388749410a208f10f1c9a482e3330bbd040187dec9d621cc2bf4cc59c42d861ff506068313c100660b0b34cc74948d330c392ee85ea6618020b4d057285b943b1e0a950401830ec4b4a1cc2ae4cc2d342d86157d0aa78bc5c734a1cc2a24cc29c48dd24e193b8c8304c16a615d30fb8902663ffe17ef0be8872349e331e110b445dc66100215250b29875cc3ee61d8b3df8856c43f4a0a013e8c949042fdd7d19853887ffc3ee217530b098314c3c6259190a9a8ebcab2334119348cc54943ffe2ea504a28523491514119856187ffc3a8a17a310eb5386610020a710a92874943a9a0ac30bff87ffc164a1dc50ae29c7c43ee20b530ba987d4c29a60c130b098244c2e2616530a99872ccf7e20c530f09874ac2b620a0105609c0243f861e3105748cb0c3f32082d0b1785d1c3ace161f32e8826b43d5a09f72044878e43c1a6bd105f7557a6a4521524b2f4c54943a9a0c451c3e907a454ee1da9197b826b4105941e98a928b1f413920c450a9c87e943d723833047951ba62a4a09a90b629f3a2d5d308030e618e6943cf152e98400876c44dd615b0be74c20042a4a50e9060982e4c2ca615330fb9876c415d21fa50e5c82b0416a150e9853882d4c2f6616730fb882f44506a093918759e7243e720ae8bdb4c292c10567d68b5b4c74942a920af529b4d29a4152163699d958b9ccfad353d10aa1575a62f563f331445535a63a4a1d650a32859945436442919ed8306ad2d32f252620525a618020af5253482a44392215e13334852843e4215111a7185652ccd30c010b3887504d8d209891ee1529a616d61f6b0ad587eac13565740be34c20ecb8d31fab0fb55b1a618023b690b385d1a618020b4d057285b943d2978698e9282bd415a21c710af5877ac17561fab0f358256c3ed61c79054885d14102167a98a928251417ba1fa2add4c71c47d6e1c78a5d4d56a42f960c2b05158304c3a261713040985ccc3aa66008aad4c75342a8609430fbe851b439fa09030af48b89c2eae4c490ed8856c411ae0c510ae88849c3cf166a999918796a8d53093d29545eaa654360a90ad54c75341586084b0b159eb22a5530be110ed8266285531d250f32892047eb61e98a654c292ca7a220f6aa54c749438ca24811f8985362b15337eb0a925a2a63a761754a454c29c43ffe3fb70fb88593416a60c130f45874329e530b6b1e825dca67a0a1ff0ab94c29c4ad621db0a394c20043a9a1e13052582a041052082ca994da3242a496329856187ffc2f96082b3fa48304c1226162b0bc5957243f85792985b5853ac2b561c6b0bdd8201c29f6434915825f8a6b9a246290ad582dac16f66ad11e718ac128c531feb04039ab446fb62b04a514c29c4f9921524a914c7e947bfa1f730a79970a61826091305a98254c50d554298a9287b64f39144298e928201c3c0e15ab0e358736c14366029950d82d92805315250fff825143c8a1d0d1fcb5df263a9a174d0a81887da8f931d4d056182d4c3ea614d306098244c2e2617cb0525874ac128615433ae4c53f48d9155c98a8685932cb931d250b1e96422f39315250b6292d22d3931d2524e4c5524176171c9860982c2c111608b50f3a5fb2614564ec90b898754a9d93524117fb5db263a4a1fe30f2e85d0a8d931cfd3d64c7f0c2a06082cb564c79143ee14ac98a92854142e0a1dcf1a028553af99317cb3a648304c3c8a3402ba64c54943ffe082b3fa48244c10923744b464c5b14df124b8904158d06412263744bfa4c29c42a4a17cb04158304c12260b530a798d0646ed15b49841085aa2d6933b050ff452d263f4a3dfd0a798cc94d821434985a685674a2915d4985b5853ac2b561c6b0a7d995262f760807124082d3410fa1c7d050e9452610ba0aacb0a4c5eec10f61c7b0ad587eac38d6764985b58306ccc93146b3568519263a4a1c650f32875945bad4a4985bd853ec2b56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8b0a678304c1616088b045a99d54d52a15ab232a59d56169a1d690556948542bf617fb0ad5821ac13561c9b38625f556169a1fff354a856ac13566d953e52825349a621d8b060982c2c111608b52a2a8533c8caa50d10eb482064155a1c9b12d2948528cab1d2505a685b0c3fd21c9b043585feca42a0aad05c19db2410061dfd18cb8f3aaa8ab08010a928241418621e7504d882484b52970558538859c4169a45450e4d821ac2ff65215260a82ab45f021cbd0b0c8e75c39b24815056287624182214cf0ff88c394ade16d958400854943ffe16e30a5287a943b4a17a510828f7f42c561e2b06098584c2ca61d8b0ee99034478f217d11e1a826c414225a958fa082a02d52b15250fff87c6c16f615fb0ff487aa4ce2a16e30a52884142c561e2b04958304c2c2609130ec58774c2916170b2068822d478f24c150be88f0d43c220b0eb38ac54943a9a0b4d056187ffcf94a094d0ec582e2c182616130bd9859cc1616088b0b1585cac116a4c15058794854155a1ced0a8e875a4105a17bd0a6787b74120a0c310b62827e415f209b10541824e4117237b30fe1548563a9a16ad0bfe820b42e8609031aa553056169a166904b48533c155a0c310bfe9afc412e948158e92859a43f8a14d8b00ac3114a85140158b628f7f2ffcb08130f099bf96182609130ec587d4c12565d30a3f2c5494120a0c310ad85af962a4a0ac30fd29cb94672d63e58f6c82a3a87cb0c010b38875043b821f110ec485c42abcb6ee52b725979610021d4d0a7e87e8c52fa15dd15bb87d04105a16ed05408588413f16ee58e9287ffc3fc65a64ab72c7ffc5dca3d79107e96992b5cb0861050087e8295cb236905035cb962a4a1fff0b5187b8ca2ca1e0d2c72821142c8a094505c7827dc3c52375aac72c7ffce6ca4b651739855343b160b8b06098584c1616088b0b9591e943a9a25850416822d45a9617eea5b2d19943ffd7365854b87ffc92ca154d2698975963b16178b06098244c16a6095322b2c76c42b626ba50bf75a596291215b0a4b2c2dd4ca8a2072a8b2d791417dd616585ba9431282cb15250fff9ce94152e566504f191e92accb1fff39329199616ea50c52d32cf76c2a3d6a65a524871f294cb1f99050c5c9963ffe4c6505a98304c3b16094d044685fba98cb586506098762ccc6217ef1d7982fbab0cb084b0b159a1c412260b3304159ee94ff4b1d4d29e88b94cf6d2094304f499e9628da5188a3d2d84c42a3d7ba58a8f96e962dea5b44b5d2c2004bd4a0a70b9d2c200414e215250fff9e4942fde1f752d9293a94294a1ea510828f7f42c561d2b060985c4c2ca614d30ad8876c4bd4b524114fb87dc29d4b080105388e46cf94a15b10ed89490410620a81052882b043ee244992f925f2963ffe165304a98304c12260b5331585929610020a710ad8876c4a482083105408294415821f71270c97c9616a6175306098584c2a661e3305748cb0c14d15b2584009ae6472366d2506098594c2b621db1041895662da4b1fff05a9858ac50d60953048990ac2f24b1fff0bf787dd4186215b10b298254c1826091305a9858ac2f1621052258558961002152533a28a9dc7bfa482506098594c28e61f7321e287e943ca221050540878ac1752161305748facc3ce614b921e852096100215250b39858ac420a55e90fd2823cc29e616130489871cc12a643c50f28852c415020ba90574852e415f143c5840085ac43fa20a8105e482ba411f216b8b2e2c20043a9a0b530ba987d4c1826161304898594c2a6614730f398784c3f6642c516698a15c472e09ed0b7682f2415021fd10b58852e43df142c58ea6857a413d268110be494d12e98b1ffd0556553162a6a0beeb262ddf4493a144c58a9287c143c0a0a9724388533ae18b50d1040c5431611625b44b062c760c2ff140c58e92857ec17f615ab0fd587fac2db62972b3a2ca9dc7bfa6810bda2c93e416995b4585a698f442f3a1e9d139154d16162617a90b898792c10595d45b7f887d0ada8b3a770551535162ce21d25043288e4aca8b3f7928a25151618020b4d0ff48206412d21e69148254516bc8a5a44b0a2c730c29860b1d19c2579162e6a61493f14539162e6a6ad0bb22c8414ac8b0ac30fff855346616094cad22d911418023ba91fb2883f42f7a15fb3542856ac100e38c30b948910c3a816445860082d342d8643852f42856ac2f7620fd0efd85fec1756086b0a8d872ec12f61c9b040c9134416da153d0b54877f414c617c1041087ed2870b1d250b6188c0c3c7a14c3107e85eec10f615ab0fd587c6c39b60c1b05038206415461c990471980a2bd0b15fb2342877f439857685baec97212ad0b1671324285b0a8d0b0b4d0f8d879ec57f96a8585a68d3a4155a17fb0a8e821ac39361fe8ae42c59c42d866d05218299a64c90b0b850bc28748c18020b4d0b179aae4c302147d0bdd87eec2b560bab0bed857ec2eb609fb0eca8565429860a15048e875042d420aa12c6c50c162d861ca3271c99ce2da0b0c010b619d7e48bf20b4d0b619f0143a4617b7250285ce4947217bb0fdd97f642b560bab0f8d82dec3af61fe90a3e854742d795a058fd9829cc45f94a05b0bc8263c100644d118618730af80b4e3929a89e0c4759e1c7d0a3e8d90c2bf61dfb05fd85fec2b560bab0fd5821ac3fd608070f358546c12b61f6b0e4d8a86c72860a9125fc91344e0b14bf98600856dcbbf20bc10ee087b444ba55df985a682044c38227aabafcc30042d8666f922fcc728c9c720c4f3f4c8200c3da21cc30ea0857ec2ff615ab043585eec18763639040f59be6b5f215af39e88787ab5f372f906239cf44168d72f98a92973e42bb20af739e8827dab9f374f905429cf44145d74f9a27c852bce7a20c1ea27cda3e439ae73d10aeb5a3e6169a16c329bc9cde42e7248d90b119aae486f2162f0e3e85eec2b5617db0f3d87654484a1d6d0a9e5cde6c2f24378a9bcc219ce7a21566a1bcc54943ffe6ab90e3e851f43dba1d3d1a74857ec2b5669a10fd7984c49cf20c49054b585e62f76) (ReplayFast.packedGroup 6 0x1dbd04038281c2b561fab0f8d85eac10f6151f05f798cc476566b8d1bea85e2c3f1609130b89873cc2a4a15d732d6851dc5eb63d8515ac913448a8a09f7286882e3c161e0c4513a68533a81db6b69057a9730416c21c7d0f6e87952aedb1fff36b6851bc2a6a1e0d1bea82e2c2c2609930405829542caa0bdd0e705b5b63a4a1e392b365d5b614e21fff0fb89e22416a60c130f458762c7cd5716d8a928740c3b8a4a2904a15f9b63a061fc2af36c7ffc2c9a16750a86999c2acdb7a6d0e92599b6103250d115ac5e9b6e8da5a6d8e32879943aca2481120d8281c3c0e1fab0e3585eac14364e44ba36ddf44d3a1546d8f9e878d2c8db27110547511b6490208070503856ac3f5617ab3530541b63ffe17af047a8225aff5b1d25061c824f47b2e25e6bbd6c204c2a263dfd06098744c2a66147311cb821cc59a553ad8fed82eac3a761cbb057d9b6b66d261754a6d6c5f6c41862dc4aad6c2bd4484965ad8a9282214ff4979ad849e826646536339aa4d6d3124858971ada9e891f22a35b1cf53b42586b62dea7684a0d6c71cc2c261fcaaf56c20646f3e1fe8a756c5e94d73176ad860982d4c2c565d30a356c2d6c2eb615ab05d587c6c3b563404a956c7d4c2f16092b381a5f2b6127a6a64ae56c7494168a1e2913cd855e41406375aa256c5cd4b15978ad8aec8795ab15b614921a45a2b63ad20aaca456c29c416a635f117fe582b63ffe0b530a698304c2e261d8b0e95884141299672d97c585fea8e5b0b110ff85ecb63ffe154d1c8d95e62965b15250582824142d1d632d8600874942f761fbb043d871ec7f3615ab05d587eac38d60b6b0f8d8736c2ad60c1b0a3587fa454361f1105b2822842eb243e4ab16ce764603e462dae3082a442ed61f6b0a759752417561fab0e358546c293614fb1ec29c162e85b166b0f35856ac175609ab0bdd8226c89a1482d8e929df341292302b2016ce7642b5609ab05489773489a177cda3e6856acdec239d8a3e6c30042ce209ab0ff585eec3a821ff10a889134411225dcdae348526adb9b1f1b1a428526aeb9b0b450f1492c22cb9b1e5d2f225173616a609130bc5924c2d39b1e1f23a6858bc3bae61cd8a92903342bae1faf054b8759c168e0a2f060f87fbc2ace0bef043785d1c160a09050f8298cc4171e14cf112e851dcd96a17ef1bea8762c18260b0b0445822d444966754a866c8ccc2f7560cd8f76820b2819b54c50fff5fd3610021d4d056187734179a17c30ae39ad328e9b15670ff78307c96996b4db75a82a02969b0b4705f7828bc8f1a0a970b1787ebc3ffe15d70eb3827dc3bae086f0ba3854d42a4a1fff319893ad4686a225d0a3b85fbc6faa088d3e528762c17161f8b06098584c2e260b530ae982c2c1116162b056982acc3d96172b0e79822d4a8aa14cf282682c3c3db22635204c8fedaa09b16690ff487c6c2b5609ab0ff585a6c3f3617bb150d9c1528f1b15d739c65ee362a4a15d905745ae362a66648d05995ce36152e1faf0fff854d472365d8daeb28df52db1b1fab043d9ed12eb1b1525056187ffcf51a1dc3061387f7c3f2e09e30a4288a6c2f96082b05158304c1226171305a985e2c3aa63a1abd46c54943ffe15d70fd78547c152e0b47060f87fbc13ee09e30a428e46c7656488cb246c304c12260b530b1585e2cd661488d840082b0c3ffe37d50ec582e2c2f160c130b098244c10a60b5304f98782c2c5617930b798202c3d9609531435876c489aa607517a98280411c216c1174d8966c2aaa1e0d0fe19cad42a0615630f8a858d2fc1b152504fe82514bf694e0d856187ffc3f860a8d1bcb51836145e0b47390682a5ad41b1cfd0a7e96aa2e41b08010538854943ffe1fef2ffa87a4413221ee70ff38585c16ce09e30a42826c42ca609532806c304c1226162b0bc595912bfeb1faf0a9287ffc2bae151f0f0f8307c13ee0bef04f185214c6623b2b2efa851dc9d6a3434aefac20042a4a1d4d056187ffc11d26db51bea8762c1716178b0fc58304c2c2609130b8982d4c2ba616330f99856cc2f66162b0e5585e4c15661c730b798202c3d96172b04a9873ccb6ea1f25055287b6414325f750ba08230411321ddd05ee820b4b5521fc3059e8f1dabeeb08010540828842c42273304d885944c0ea6874adbac200414e2152530ba831143f4a69750540828842c423c5304d8859443ee22db705ee853f43f456975840087d043f922c3304d8585d610020a710a9282b0c3ffe6075343a828043e8217410a6082304136215550b8c85264ae621e0d050c82c943ee272b50fe1878443e7a095905e88540c38d16875840082a045ea6162104d8581d63bba0bdd2d549cad2bf6b0a7105618550c128609fd0f6182f74113214e10fb882d44136217d105e88260a876b152505ee8251416316db58a9287ffc10261e1306098244c3b1617cb0fa9824ac2a9a094d375a8ebe43fbe1485114d5bad69a621f1ea75ac204c3c260c1304898762c3ea6092b35985aad62a4a0b0518b95cad63a9a09430f2188a6c135a09fcae5ac72642f796cb5b098952d4d06a0806aa5ac2d34d86a6a3506169ccd42a520a3d05f487c6c29361c9b0ad587eac10d61feb0abd87dec2ff62a1b0bde85d0c5f021d830b5e5ccd63a4a16c3241a856ac2dd617bb0abd87fa429361c9b0fd5821ac3ef617fb0ba1940d43b060aa314ea87f1455d635a30e8882c442e6176358b298254c182609130b1585e2cec896a3585a687fa43e361c9b0ad5821ac2f7617fb26ea5b0d63a4a16c30401877f415461d8306128f3acd06b15ab241ac7c6c3fd17035a25887ffaa06b1d2505a685b0c39867dd50ba182fa43b060b83044d82a8c155a0bab0fa2820f414f615070a76872d465497dd585a68200c16524dd598f285d0aebab4ad50a92557562a4a1fff0aeb87ebc152e0b4705178787c183e1fef0ab383124ca8a0b750bf79791417de088d0a9a98cc4faaa58d5256ac52943d4a1da50bd2884147bfa162b0e958304c2e261653326ac534c89ab15b135d2876c2b1ab1fff3e52825348fca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9b04039b512e787085f2561874942fde166f0efb87cd48d314dc38f9a9da12eb872a1b05489470c392145c38fff9ecb416ea08f50fba9bb0c10bd51c38600859c43dc215e11e0887502dd874ac311f4820dcf5861f350b379c942f587086f0ba38759caf794ac38e928597410de17470eb38775c3c7257bcb661c7cd49c714cc38400829c42a4a0ac30ec585e2c18260913040982d4c2ba616330ad98782c2b96162b0e558254c16661f710fe182f146a660a810f2882f242d6232c3057482f441112262d05345350e2a4a0c4504e49f90c182615330e5987dcc472e0ae90fd287774454a2bb2bf21c29c42a4a0ac3040982d4c2c6617b30425858ac3ee21fc305e28e1f454ee65e924128d4cc49d60a68b621c549415861fff0f26878343f860b3d0e41827142ec548438a9282b0c3ffe0b8d054687f0c2c8a0afd04ee87e8aef071cfd04dc55e0e39fa1eb8b3c1c2434612147838ea685ffc12aa35850b2a52e0e106a0a3526c1877b42ac67d8384169760e3c8609ad04a15360e15861fff0fe19d9143c1a0b8b0b0985bcc101609550b2a8277417c941838fff825343b166e8386098945a9d073b0515ac5da0e14e20ac30fff85a344d097a838ea682b0c3ffe51fd0aa185bb4105a1ead264187f0c3c1a2292a641c2b0c16c60b031a99854e46a4617a0ac41c753415861fff0f0697c0c3d4609dd13a78550abe075b0304005bc0e10020ac30fff8790ce56a1ea30f0696c0ed0ea17410a6085552e6071d4d1d7994ab43b160b8b04898304c2c260a930fc987bcc2e161c8b0b1582b4c1016172b045a9300cec0609430f21826b45a96082cbb01c20043a9a0ac30fff8740c2e064bfd0fe1820b42a861e0d04ee856b42aaa1741343a5300e2a4a1d4d056187ffcdffa61b10e8185c0c3f86082d0f06859144b0940038ea68212cc19a47fcb7fec20042ca209b119b5858842f4147fd8585822d464515bfd8f0687a8c14a94bfd8ea682b0c3a06170321fec7f0c11fa082caefed9b7410960a4b0f258304c122617130b2987d4c16266bbca4fec594cc91a0952a8fec7534eb920ac2a0fed9bc4e7797efdaa7e82d92bdfb4d313f0e8ecac6faa6b8d1a1a8762c1716178b06098584c122616330b1585e4c186616f304058254cbefa1db0aa7ec74942d8615790e3c8280c632e0b38a47ec7ffc2a6a169ea87ec54942ffe17970a4285f7abefb15250ea694f44c6d265ad2aee8250a8efb0b4d05ce8297415596b7d856187ffc2a9a3e3904a658df62ffe0935059a93ad4293d6d7d8aca9bd8414761c6b273e595f6d5a2547ca2bec7e743b7a09bd0ade8267440ad717d92408201c140e15ab0fd587c6c10f644d0a73ec2a6cbd59767d8fff8585c11ea1d26a33ec594c2aa61d5317138304c3a261713042585ccc145653d12b6e5b1f6158617a305d182952a8fb15350a4f591f62ffe161ea23ec30042a361d9b0acc87a643b820aa8a83ec7fac18360a1b0ad587eac38d60b7b043d8c0daaf7b1fff33dedd964c97947bd8b628571497e21f70b5dec7ffc3eea44d4b9ded4f44f57953bd8ea6857a413d217c938c4576f614e217cb05158304c2e26081305a98754ccd7a15b0b4dec311445d609c92af4820b415d21ec50bbc99714135a6eb10fb855af677664f98b35ec2f44a5d21f70bd5ec75341586326b33788250c2a861cfd0a7e820b43fda150310d587f0ae97b16030594853b2c97b15250e92980f49e7a151f0ff19973417de3bb3275a9bcf43b4a61ccb79edcf74f3394f3d8a92874943ffe084304f185214947a2481209e87c74869244ad0bdd82fbc2b563bb30f2d93ad46faa3b2b0bc595e642a86091305c79d6343efa09533ae6504f6bc8a0bef1dd993ad46faa178b2bcc8244c171e758d04a98c49cb9594a3d8a928201c140e15ab0fd587c6c2f56087b21a4820643fd23d85226891514a1a209f705c782c3cc02a14ceb01ec549428ee1f0539ee94f7410960a4b0f258304c122617130b2987d4c16264564b9eedd7542fdd53ddb6ee824d4ffca17353cce82fbadbbb78dd29e899b742fdd55dd84ec96774105a1fed12b55677610021d4d056185d3411fa0bad0a3687f0c5ea61ee905818280414d156ddb80e827a2cdbb1d4d05619fb242a8609430b818740c105a08fd0fe1858ac12561d2b06098244c2e2616530f0999352f1bb1d250a8f87f8cd6ba08130f098304c122616530ec587d4c3b620a710fff85fbca4821f710b048875ad6bb799d05f791574f68a1e9d0bdd821ecf6e26d5d8ad587eac16d60c1b272259576127a22daa2aec5494efa25e5d04ec85764161e09f731ec824f47a7668d8af2ec5fbced0a4a5d04fb82f84127a7fad1ecb872d43f2a6f30a52ec200490ba1db10ad8913548fca5241041882a043ca20ac1052887304893264a5348c8808a90bb15250b298794c12a6155306098584c12261d130f9982c2c11160ab304c5853cc2f161733045a900a43f4a37770ea693674789e082ca6cec75343b5a65d1253282ba28b3b60ad226a5e67677665d8caccec24d4a63a4eb538cec7cd4b639519d860082d34de3a08190ff48a2e4a53a15ab04d585c6c8a8a50d10ea087da41042171d04ca54a763a4a09eb0a5d826ec38e23d690f248292418366c690fd5822ec7b49589d85689bc7489a209ab0bd5856ac3f5609eb060d9ec72de3b1f1b0e4d856ac10d61feb05f59ec767ad21c70ad8ec21bc2bae5d8d218e5cc763a6a631ca98ec7cd4c63b173505f750c76c23a0a96be8ec21ec6af23b5cb68ec7c6c29361c9b0ad587eac10d617bb040387dec2ff627a9115985ef2c23b173511f49b872fc3b084b37f28292adc3b15d70eeb82fbcb3da63311d959ae34803a1f1d0ea682b0cb03a3bf90bf78550c12863af30e8185c0c3b16082d0609823f44585581d8af4827a4f74a701d8ea68550ccf4a0942a00ecdf543b160b8b0bc58304c2c26091305858222c2c561ecb0ea682b0c8f4a65ad0a3b9cb943f8608b50bf78740c6a961e43395a873f4105979ed85b48ad62b3db1d250ab287f8c4902) (ReplayFast.packedGroup 6 0x460b2f0587cd42a3d5e0ba7059b82e3e6a1d66a705de3cc3e6a17473305d85948639460b8f9a8247af4171d2505a685b0c8016157d0ebe8789c142e162d0611820fc3fc617430efd82fec17561fab04bd87dec3c7245b10a9e871f2c0171ef521c85002e3a4a57f30f0b87f8c3ace77f3a5f987492afe71d2539f98549c3fc61d250ba392fce3c727030b9f9d37ccbde553f3b1b987492c7e71525045985acc29e64d9d0fd2537ce47d275f38fff9c7cc2a6a45f38e928552440526d6d381885a7ae3e71d250fff8547c3fc67a312a6257bce3a4a4b733bd69e3cc3c721d250ea68552440526d6d381890dcc2d3e0b7523399ae346faa24eb0af485e2c50ae091304d696812f1e715250a528841454ee162b0495854ac49d615e906098244c3a2628570e59851cc3f6614b31469972442a714b738e928547c3fc64164b1b9c7f8ce06143738a929cecc188a09c93bd688fa43a4a70310aa49b5b42d3e467305e78fe2c7f927d910e3e851f44e221edd1eb082a3c6a325c692b2c519ce2a4a0ac3163e991cc2a661d33153b8304c2c2609c50f99858ac15660a1921da87f0ac8e708010a9287534858a0ae9127582ea450ae0a810f568238429321cb3055985acc18261613048985ecc11e60a73166987e92e7671d2511f49c0c42c1e15492ed9d9accd6d16db39fe48ef6a9b671d2505a685b0c39ba0add0ef38577c3fc651b305de5c6ce39ea0c56a8d9c2dec3ef615ab0fd587fac7ad23bbaa759c74943aca307b124059ace3dc24968a359d75a47af23fd526205aace3e3a1f9d0b2e95ccc16ea1c95365982bd43f2d6cb3857a82c9c10ae0b97141085eec10f61c7b0f4b856ac3f561c6b05b58306c28d66b5322c994ab4ede20b16ab99c7494c4660a7d050b820fc10ae1f350f1c874949c6615490fcf87ffc2eea49ad0ee78c17413d61deb0ad587eac3fd61f6b22c993914141e0a9f107b854d4122652aca719c26ac2f5615ab0fd5827ac18363d690fff8c1743f3e5b930ee7588ce18021671321982e442f221de705938d7b45041643385a685b0cb5a61cdd056e85b743dbe15df05cb874942a9247d304d5856ac13d61fff182e9974a8fa70c010e9287cd43c7215493ae987fac2b560b6b04f58724452f24dd38f90851c2eba71fff2ce99974e3d9e49ad3ce9c5dd43b3d59d38a928749415861d792ba98fe2c2bd61deb043e82eac3f561e65223e87dac101e5153054856b4e3a9a0ac3141085eec10f61c7b0ad587eac38d60b6b04f58306c28d667530b3e879f43f2e1fdf0b218f5a4aea617cb06158573c18261d13040985cccd02157539895859c2cea73d79062b94d4c126a6b538fff9254c2a6a1696a9a9c54943a4a0ac334a985a5c3e6a1e39150d9164c15220b1705b09694cc2a569538e9a9254e3a4a1e3935685454e16c2615386228272441ee15e9177e8244c54ee14fd045985acc12567e08ad29d0b14935a15330e9982ccc2e660c130b098244c3a26084b0b15872ac2e56178b06158753415861fff27c9820b439fa48430b218793416062fb8a7c9c2b0c3ffe6c430f8182a346f561642adc9c5dd493596b938f9a9b5b4b9824a690e3e851f428de1edd0e9e8f1229b271f7505cf5d64e2bf615ab0bdd931028b271d25041c9d70ab32724fd0b615a64e9b5a2504a4c9c8fa4c3257193987590044acc561938e929aa4c2c8e1c670b6b830bc395e1daf0bd787f8c2c5e165d37115aa4e3a4a0b4d0b619744c2e5a1f2d0e6e82b74114617c70ef38577c3fc60a1f0b2e85ef416f61f7b0a7d856ac3f561c6b04d587fac107614eb0f9a90c4cad7a0c0105ba8a86cd6271c910548856543b2a0bc1399050c4e113e1cf512125744e3a4a0b4d0b619404c115a14ad0abe875f42e461e27050b858b41846083f0ff18247c2cba1f35250982dd461d640112b318283cf95a56bd054f5284e168672138afd877ec17f615ab05d587eac13561feb04bd87dac3ef644138e3e8a86c9c8a1c9105489470c2a7950138b38874942d8675e30ffa82834138e16e70f1b875bc29be1fe3040f859743e6a4de3187590044acc617f7379895af42e3d4de385ba9da12ebc71d2528f187f8c3d6e1def0f0b8549c2a3e457d34115478e10020a710ea682d34cac61f1d2eb1859743f3a099d0f5b877bc3c2e1527055685eec10f61c7b0ad587eac38d60b6b060d851ac96c666f11875857a413d217c905e4820b43f520a8104098784c182609130b2987d4c3b6215b10b28872e43ee214892af452d8ec6c6169f0e9a9f58ac6c70855247e9388afac76ad10b4f5758e3ffe086f0ba38775c3ace67bcb2b1c3004169a62232dd18532415921dd731318c3ac8022566304ab95af42fae766385f09e6b2acc715250ea683114139224eb2af49f18c2bd27d23142b5898e3ffe42638fba820daf8c70a710a9295894cb8a1ec50fb885944af460ae90a99874cc1666173306098584c12261d130bd9871cc29e615531d1955e8e2ef214f90b5c890cc2d615ba3860090e8c2c8217470f9a873d491b143a38600859c4e346094105c88214411e21d6714b29268c3a6a5920b4d1c2f84ff5949a3ab5e85d9ae34748a32f51871bcad7a6d230fff57a8e2a4a1fff042a8dcec3dee0c4504e49aa8c3eea166eb551c7534cde230eb200888bacabd2331b0af4826b49b3a1f3304598304c122616530f099b044b40948a3bf119028caf7a1d3536b65028e2a4a1d4d26919748ccde230eb200895af42bee692306228272445d61d792af4857a4105a7d2384d69148aba470b7526e15b48e2a6a4e22a691c7ffc17de1535271195af28a475a0526ce8244c116569238538854943a9a1ccf0afb9a6f485897e23a5119188cdc471cf526e15388e3ffe45c30f0682434a44546238fff9ce942a6a7cad05f75288e126a1f3539d25488e171a6fc2b111c7adc3bde1e170a939a08ad847162b0495874ac182609130b898594c3c267598b411c547c3e6a336536b6923f49f32169ebfe1c7ffc11ea41fcb7e1c7ffc99864d4304a682dd43eea083739e156f0e2d86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15490f1c9fdacadd65beb3e0d546ee3a4a0b4d0b6185ffcf0b652bb045685c8c3e461e27050b82f7c3fc6091f0f7a85974d25552bba515874943fc644babe5dc59c42d861d8505c28591c38ce1caf2fc5512eefe761f3504378207c2c5e16f5050f8759c2e8e5b44bf9dd1f6c47d262892b9d830bcf6b5573b8b38854942d864d3b0b2e87bd49c361e053aad9dfcc3b0a0b850b238719cdf154d3b8b7a87494f076081f0aa4904eca6a20b0f0eb385d1c7f163fc91388504ee2f3a7b450bdd87eec10f61c7b0ad582eac3f561c6b05b5827ac12361e5b0f758306c28d654db386d90b6c392214712ba982c443a221f30bc1dc59c43a4a16c30ec282e14131e154905b28736c2db615ab0fd585eec17f67b45137651f6e2ce21d250b6182e64b3b617f10ec282e1438ce0c2f0e57855243c720b650e6d856ac2f767b452d585676ec5120b4d25ad859743d3a179d3dad82ab42f76087b0ad587eac16d609eb048d8796c1836081f386d85bd4a9b63d69216dc30043a4a1e390a38872443e422c50aa6dc30042ce21d250ab087584a23615490a485c36e180216710e9282e442f221f9104c08769c395215490f3c8750c3f617b5b84b38763cda361d24a5adc749486b60967368d8763a86b7152524ad9386c3c0a5a2b3aadc7494138e16e7062782b3c2a927e5ab4addd2ac189d495ba70d82e3c3ace1747040f91312fcb70c0105a687bd4d8b615ab04f5857ec29861cc305c187ff4155a1c7b0e35851ac28e21c710e988c75ad8b70b4d0bdd9802c29861cc305c19d312f0b715250bff877bc29be15270ea785f7c2f5e15df0f0b820fc9c36151f0ed287814e7360bcebdcdc74943aca29371eb452e6e8b962820b9cdc74942a921e390f9a8fe2c40523fc9278d8215491fa499b1bea82dd48b962821172a5266e3b160c13314d8a0844e220a8f354d82dac3ed615ab0fd5826ac3fd61deb057a95d4ad5370a910e4882d8418223b6cb14dc30042ce217bb043d871ec2b561fab0e3582dac13d60c1b0a3582a44392233a105b0830443a823b6d0b7091cb4151d4f1b8b38874948be6169f1410884dc496e17bb0412856ac9e521ff0b18dc74942ffe1f370ff187adada3715493a8d5346e13d61c70ba8dc3004169a0ae504f2876043c5a4e08b48dc74942ffe1e39056f5446e3a4a17ff0f1c8209afc371d250bff878e417bd4e1b860082d3494566b6b0a6485b24150e15810bab87adc3bae165d0f7a92baaf8371d250b6195fac3fd6081b050d856ac17561c6b04f58736c2bf61eeb0f0382d9429861cc30551821e43b061f310fd855fae2ce21d250ff885d149bd55beb8e92854c4dbd60b5b0ad5827ac39b615fb2d7587ec2dbd7153105fc537ae2ce216c30ff887d4438f21e5b04ad856ac175616eb0403857ac3bf61fb10a618730c3e620bfd187e55bae3a4a1f4505fe9031439855aeb85b2821e439854aeb8e92855243c721f353bb550bae2ce21d890ac48724428e2265d0fb5553ae2ce21ff10ff5856ac2cd60b6b2475c2044152170eb8e928f4142e8a241aa075c75543b297f6b8e928219483121f512dd45ddaeb6d67868abb5d0f44719e2857050c99742b6d70ad116dd5adae2ce21d2523358751c12ce0c2f0eb7877bc3b1e086f0b2e87bd42a921e390f9a9d1a42fb6083b061d856ac3f56086b0ff587dac17d61c910e38851c4131235a0a335d4aac29be15270ea785ebc2bbe1e17041f8547c3a4a15490f1c87cd47f923f8b101482bd414e215250fff9172c504227113af9917cc38fa0a8f0f6e8217c5caa088d35c6982b4f556094d29568762c17161f8b04898304c2c2617130f7982f2c2ba615b30f05858ac3956080b0e799faac164a15c50ee2897bc3ee17eab8a9282b0c3f4a3fb704a287844786a3e2d0fe15eaae2a4a1fff0b71852943d4a4490a955c74943fc654ab06278207c2cba1ef53a55c2b44fd3154ab8b389c2ac3be217c70f1385d1c2cba5a2ab855c59c42d86672b0ec282e1438ce1caf0ed7858bc2cba7f8ab395dd4ac171e091f050f8759cc2627b45043d87eac18363d690b7a9172ada5717bb04039ba42ea57165d0f7a964acb4560a173495564ae3e6a4db2b495c30042ce20b4d0b61855f42a9e1cc30afd87fec2b561c6b04d587fac2fd63d693765568ae3e6a77f2b515c7cd4e7a14a2b8bff82f7c104e17e70f9b85abc39de155f056f8793c2fbe161f2215c7bd48f960c010b38874943aca7f8904038281c3c0e15ab0fd5871ac13d617ab050d9bb2a8f976bcb11de9172ceb956bcb8e92851942cca09651eb48cdcc818a0a1b3ae58c04cdd2175cb85a68767418ba0aaca2e5c30042ce217bb043d871ec2b561fab0e35827ac1836146b3765c51c438e21f510a688d762cd97152505a685ffc2e721d05062282724d4961f1d107b857a412262a770fa9822cc2d6614a52ba582f7c104e17e70f9b85abc39de155f056f85f7c2c3e1ef50ece831744e45574bbda587adc8e97165d0eeb5ed2e3a4a564b040f8247c143e162f04378759c2a3e17473da285eec10f615ab0fd582dac18363d69372582e642fb20a190e8c82d841522093533055b92e14e2152523de82c3aac97165d0ef78537c2a4e17af35595a92e3a4a17ff2c258271c2dce1e370eb78797c2abe1f5f0a6f87f8c103e1f350f1c986b2b09717ff2dc58719c2dae0c2f0b5796ac42f5d7f8b8f7a97e2e3e6a6f8b8e92855243c72439105b29c54441861cdaadc5c5ffc871617e70f9b873bcc26217dea1c5c2d34f316172d0f9685f1c2bbe0a1f0f9a87bd49b65798b860087494169a488b388587e04165a1eb70ff19deb4f1e61dd70f7a87cd43c726c8b2a4587df4398615fb0bfd856ac10d615db061d9722e292a1594b645cb1f48ce629130beb5522eb40a2efd0489893ac2bd263f3142b5222e18021d2505a682b942dca09ef0ef787f8c92161d250b61821bc3dea0a950bed820ec187615ab0fd5821ac100e1f7b0bfd8730cb2161d0f0bec871f428fa086310e15642e58fa599304675242e3e6a086eb885de82c126a) (ReplayFast.packedGroup 6 0x3f8b23168c32c28fa1dc10616854742d521fe911fe8546afaaf33651eb48ff147cc94d578a928749415c61d6512408201c140e15ab0fd587c6c2f56087b22688753c10321fe922a283114a1a20a8f05e7858142d8a3dfd0fd2853cc12260953362b82dd460f63364b62bdb04484e14c578e9285ffc44ba511705ef8209c2fce1f370b57873bc2abe0adf0ebb90e5c15c615653fc48201c140e15ab0fd587c6c2f56087b353082dd43dea6f170bcb50e5e3a4a0a3936cb5765e4b4a6d2ab6cbc3004169a17ff214b85e5c3dea74313ec894c5c2b561feb3a338f5a4398614c339c887f6c18760a3b05d5821ac38d6151b05f582a6c38e208190be087db42d514297b64b82dd4b92f200528885b25e2a4a1fff2c4b85b8c294a1ea50ed291242b12f6f61384b88014de2d70978f8d8726c2b56086b040385fec76ed6f178a9285ffc10321fe92f5691514a1a21e4f04e792cb4c02a148ea98bc30043e3617db3348820643fd21d950aca871ec104216a1147c5e45e10321fe9348bc2ca4d15949178bed966c410755117860087494169a16c30ff193f9c29921cc90b6b878dc166e0ab704968595c2c720be90f8d8226c29361c9b0ad582eac3f56086b0403825ec3ef617fb0e3e851f4ffce163d055187d8c39ea14c2bff3c5b0c2a7a08633db353f9e18021d2505a696d9c3a8e09670617875bc11de09ef0ec0821043c5a08770b1c9479adbcf16c3054a85f6c10760c3b22f3c56ac3f56086b040387dec2ff65450a8f3dd1a42fb61fdb041d830ec147615ab05d587eac10d61c6b0b7587fac2e360b5b04038546c2db61f7b05f585fec1536147d15ac820642d5270e70f7a8f5a438e214790e615c39e2d864767055187d8c39c62d7d0ba182ee43f721ff911a185cc28ecf0bfd3db3c73d439855b678e9282d342d8656670e6e82b742f8e1de70516855dc177a163905bd85dec3ef615ab05d587eac1356151b0a4d820ec10321cf52f33c30042b2a1d95232896d22accf1d2505a685b0cf0ce157d0ebe85c8c3e461e27050b858b4184617770b1c9c84ced9174679eb49802aa8cf08970f7a9f2ea88cf2b2305fc5e19e3a4a606704e385b9c3cee163928d65819e180216710e929ee9c1722085104f8823c4154e16392c905ee9e974e1cf535155ae9e39ea7250a5d3c74942c8e17b70b1c9718439ea5684aed3c74942ffe08e9383d9da9c2c8e1c670b6b830bc395e16af0ed785ebc3fc6162f0b2e97a9e3e6a1d252753c78e4a35976a78a92874942ffe1fff289382b8c2aca1d65318d95c9c17be08270bf3873bc2abe0adf0bcb85f7c3e0a7f890b0f8201c140e15ab0fd585eac10f675cb3b93824d49b2617ff25fd5dc9e39ea6740ab93c74943fc61def0a6f8549c18ae15df0f0b820fc6726151f22be87cd466ca6d6d0b4f923f493fa391b1bea8762c1826085f05a99aef2a24f15250bff9671c3d6e1def0a6f8549c2fbe0c570aef8785c107e33930a8f9109c294a1ea510828f7f42c561d2b060985c4c2ca614d335de8217a884f23e931e387c74504220f70bdd821ec38f609130ad587eac38d61f530bc5824ac16d60c1b0a358cd94b33a6ad10b4f923f4d66163c799b29667410be1fff3a3685a7c91fa088d24fe8e46c8b3979c7b6b685a5ab38f16710a92874942d8617ff0fff93d1c3fea0c0d04e385b9c3c6e1d6f0f2f8557c3ebe15970f829711c103e0c4f0b2e873d4100626ed3f4c857ec3bf60c510ad582eac13561cbb04da85f942e3e099f0fba876c493fa09350f1c972129e8f0c010b38854942ffe61470f2082e443f2208510bf382604164e1f052e238759c3b4e165d0e7a8200cd5d226ed0efd82eac2a361cbb0e5483054176961478bff87ffcccf65b873b239391e9b261796bb23c5494169a16c331239511c39ba0add05cb87c14b88e7906b123c7ffc10ae1f750fcf5711e2a4a1739062297e1c93255447b7c39011c3ffe68472c23dd964152d68478fff9811c3eea166f35155811e392e6a2aa023c7ffc84c61516afc3c2724f1e56f878e92859743c721dd7054b821bc2e8e57bcadc3c5ffc9b0e17970a8b8725c10ae0b9736c385974152d6d87b51582a5a9b0f15250bff87c14860e14a50f5288414d73275d5153b8f7f42c561e2b0495854ac1826161304898744c2ca61cb33804879cc3f660a4b0a59876c42b621f1d049c831442ba2576b0ecf93c1ce10e68870b0f85d1ce8f568878bff97c1c173d7087860082d34299216c9357485d5abe0f1f353d4c9cf429e0f1d2505a685b0c2afa1d7d0bbe972643b9e08c30432857ec66461ff8a183c2d342d8617ff38c9925ece20e1cdd056e82b7cf20f164f050f859743e6a7198b883c5ffc8bf60bdf0f9b873bc3c9e161f3dfd87c74eb9617bb0fdd821ec28f615ab05d587eac10d61e5b042d8306c1336165b0b0c859c43a4a17ff040182e7c9af632f70af4827a4291e1ec90f5482f649a8a27ab239682362eff717ff049a82cd4d662149ebdfdc5ffcebf6093525fdc2cd4c6fa149f24fe90fee6faa1d8b060982d4c9bf76bbd05cf5d7ee4dda200526d69d64a8bf70b4d0b6195bec115a14ad0abe875f42c5a0c23048f9f86c3e861f350b2e9c84aadf70c010a9287494169a16c32cce9a5ec2cba7a9939e88532439920ac90b6485d5cd5d21e39040189bb418a215fb0efd82fec3b6215ab05d587eac12a60b5b04038256c3ef60913053c851f429e60845043287d143f4a5bc305518755c3ec616c50bfc8235a9af715330b998304c3a26081305a98554cd779697b8eeb9d1ea92f70c010bff829042c8217c704138789c2e8e165d288d87cd4e4a1667b85ba969ec39ea1746ad3dd89ec39ea17ff0b0f8247c84f5627b8e7a8287a84f7447b2e3d5f1eee8f60a96ae3dd31ec39ea747aa63ddc6cc152d747b8e92821bc3c7264bca23dc73d43bad787b8e9282d942ff233230e6d5c1ee18020b4d0bff822c4cd9651bb0a64873242d920a870a5385b5c3c6e0b370f9b82adc3f0217570f5b98c6c3bae15250f7a859749c361e05046b916ee3a4a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ab0fd5857ec140e14c32cc982e7c120609cf061882234db2a4182a877c5ffcfc221e13048994e3c173d6f6f8bff88974eb9634350bdd821ec38f64eb50ad587eac38d6149f059a9d92286df09352eb75f5be2aba5c96aeb7c5ffc2c3e616f3ae585eec10f61c7b0ad587eac38d60b6b060d851acd55d616fa5348fde49b5a6aaf12eb931029cdf15250e9285ffc2db25aaf04098284c3c26151306098584c12261d1305c98594c39a61cb30fb987a2c3b1616cb05958522c3ea6092b0f8588414116a57b70f82856842c3e77fb041c82f64181e148f31d79a64cebf6149f0f27898d4d01d63af853885ffceb9617bb0ad585f6ce35e263511929a03c3ee20b5104d885f44173d71af853885ffc3ffe149f0bf285a542a2a0b9f0446979b456361e74a357c74942ffe42aead57cd0d4af6d6aaf8bff87ffc126a657ca957c7c6c2bf6402ea157d5edccd9e5caf841c8303ad95f664f0622827245cd554af860087494169a1fe3349782b942dca0c2f0eb7823bc13de1e392485934bade5f2b930fff53cbe3a4a16c30a32859947ad240c50ff58286c29861cc30ad5871ac16f61e070e3e9614428f94d2faa97964bc10dd552f8b2e821baca5f1c911e828f24428e1592f8e7a9b79ad25f0b4d0b61960bc39ba0add04518528c2f8e1de72b1785974143d562fb13d968bacc5f1fff3568854d4113d5a2fb48d85ef416f61f7b0a7d856ac3f561c6b04d587fac107614eb06008a86c143e1f353589560bedc9e165d37e78271c2dce1f5f2f53500be10326cf70ff457f3e106217a0b7e7c2d342d86434f0abe875f43e461e27050b858b418461f3521e7873d4168543cf8afd877ec17f615ab05d587eac13561feb04bd87dac3ef669cfbf0d9104a939f343504098304c3e6a414f3f67c7ffcdada1535058f53b3e14e21f710be892222cd9f09192ed351b3e3e3620c336e656b3e10021525056185f442b8a16890ee982f4c2fa61fd30b098244c3a2617130ef9878ac12660bb30e8587aac172a1fc32a3687cf412421d1504ac85d8c15061c68b3a7d6b941001474f84008304414421c910540975242e8214c1380750d3e3a4a1f3522a78591c38ce4ea6baa7c7c1c164e79c6b2a7c51943921454f91f49ae9af29f0921041a5653e2a4a09d90aec85c3c764215f6b0a7c27243a31414f8ec5904c2fc9f34e505935793eec6a09b0b727de13c3ace5c4ebb27cf1dc3ffd564fac2387ffacc9f1525056183114d01e09c92c07876e4138a0a190fe187a8cf6615c4f8b179313ad89f09c50fe15313e123e081f0ba387ffc841e5846bc27d543cf91e23e9048f8559c2c5e081f112e8787c3ace17470ff791e3c126a41f73e0751e3e3f5e0b470a3b98e3c11624d0f309854e3e125671f6b1c7c28bc2e8e1d670aeb8307c152e0c010fff97914ffca17ef05f7947dc111a6d9524fe822d4a55a69cd04898722ca8aa14cf1a60957542f761c7b1fcd856ac38d609290f8d851ac76822b58be47c7494fe1e1e470aa38299c3cce1e6f04b782dbc15de16ef0fdb879742c7261313f7b8525afe1f1d250b178efe4123e1d670ba38207c2bae0c1f051787fbc168e15670f0f851dc2c7261312dfb5743e3c2a09e10faa5343e2dea76f6ba87d84c43e0d550f860f828bc103e15d72307858bc3ace1faf048f85d1c3fde0b470ab38787cc41e420f054b9ff946869460f849a858bc2e8e1d67048f88fa4b81e7c0eb107df1ec841f08b12dd25f03e981e40ccae07c306cdb1a41f6a607d93143d3a7b453db885eec62d64e44ac07cdd342a49680f8a92874149011700f8f6e85552a01f3a010f8d8226c29362f810ad582eac3f5609ab0bdd8766c3ed62d00adfbd92f4152d6bf78f8d8526c2b561fab0bdd8c11287ef79ed05565f7de80b2792904635b7de2a4a5ead15ac82064131e50d1058283114802a174ea4fbc7eb42fb971f7908294ab2a3ef0b0b37f285c2a83ef507d20665fbde3f5e162f0aeb828bcc97976f78b38827c42be20b271a729b47413d617eb15ac820642b561c6b0bdd87fecd9ef614505a6533de2ffe5137049a963dca1ee1f35056f563de2ffe225d0fbb825742fbd50f78bff95ddc3e6a0bdf0f9b8557c8eed4f778e94879a43a8157778bff87cd439dd47778a92874942ffe7fb70571855943aca1f35041385f9c2d5e17df0ebb9fe24100e0a070ad587eac13d61f1b0bd5821ec8a8a5ead040c87fa4291e1e4f0f6494344188a09cf0b62858147bfa1fa50fb9823cc39e60c130b0985c4c16a6084b0b1582acc3f160b353bfd8527c16ea44b7339b85e5c29c214710ae8922b2ff6f17ff349b9dedc3e6a16aebbdbd6edcaf6f1d250bff878e414721d76addbc5ffc3e6a08270bf3875dc39ea17ff3a5b936dc166a149ea6dbc54942ffe49fd275a92adc6faa1d8b060982d4c7ef223bd2e5b85e5c160a1e4f1376857ec2ff615ab043585eec39366f16ad5bdd4dcba6e5eaca55bc54943b4a21050e9585c4c29a65cb78bff88ef49bf61796ba5bc5ffc3ffe23bd2723512de10020a710a9287e943ee608f306098584c16a6084b0b1582accce6e14e104708f4cace6f1d4d05618746429323b6d0eee82f7410b2082d0fe18720c9c195d378f8d8726c2b565d96ba9bc26ac2f5615ab0fd5857ec140e6e90b49bc5ffc3e6a17deb89bcf5e4b13951378e9285ffc98ae1eb70ef78537c2a4e1f770bef85ebc2bbe1e17041f825742c7272378a929355cb8c271d705ba9d1b4dec2169f247e8e7642b561feb04038a86cd3ae37d50ec582e2c1826161305599375c3a9e462d062282d84fbae1fab0a4d820648a8a1ec9054785264d5361edd2ea45f75e3ed61f7b354d991b29baf5ead27688526c4e221fab054787dacd53569d78a9287694f55571d785a691b5c2f7615ab048d87c6c2fb60b7b040c871f416da5e66a36bc2d34b8c239d90ad587facfaae54d72f5693b4415361c7d0a3e871ac14765790aa6bc753cd1ae0c57355a9ae64d04568d79eb49235e169a3f8b18659dd5c28fa0819048e82a6c7a961594bbabc3004169a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d4d0bffbee043ee2716d0f228782414321fa53484927dc3e31fb818a9287c24178ad3010bb1851c42daa15d10eba7ce0615ea1dd6d9c0c54943a4aca810babb1a042fae15492354ada0412ae09c90622829c42a4a0ac30fffa460429fa7b69048987d4c116616b30a7985e2cd01e08370446859343b46150d058c87dc42b8a0a18c8c0c54943a4a0ac30aa491aa412ae0c454d409eda4122614f3049587e9416c61fc2db40c54943a4a15d904ab855248d51c6818fff854d4c6d237d514149a83335031cfd4040820db55030ad10e3872a063bae8481057aa4a04581e0836c940c29c43a4a1fff3db48244c3ea6178b0495974c42a6a17d70aa4820dc111a164d0a8687dc415a21f096980871c3090308370e9282b0c3a061fc304958244cf6d20af5056887df43cf2095b0aa4a7c0341031cfd0a7ea02063a9a0ac30b818740c58ed9f0199ea871c3de031d250b328a86c2a921feb0a8b856ac686a1e5b04098784c16260a7906098244c2e2617570be5824ac3c9653d128fe8250ba603167104f5877ac2b561fab0ff587dacee51bd018a9287ffdea0209e30eebb34062ffef1010b0f7d4063ffe15357280754063a9ad1010561794062ffee9010b0f714062ffe63ff0fe37e40615861fff0be58a3cc1055e9018a928775de202088558807c406a95e151ed880d07fc2fddd1018f8182c0c87f9e101857a91acb42033b2b31b48ebcc12861d8b15f492ff33c031fff0e81852342c9a8e018ec585e2c182609130425b98061056a601a9e88250b8c031fff0b268762c1826088b2d54875d3d40308010538854943ffe17010f80829842cc21e6104b0858042a0243ff31ff8278de8020b471dd99b5b43e8d8c018a9a87d1be8035bff0b439bd84bc8a1f47263f9d8d4168e17a12e308e764588a15ab0b4d87e6c2c32d001057a85c1ba0031fff0a63822348fca094d0bc38762c18261e0b0b15828d49b061d3d0f9e920542b0d5bff8a9282214168e746d30ff87d1ac7ff54af049350ffe2a4a1fff35df85cfc124e09ff04f19cbfc110a69ff05a3567fed6fa0942b4ffc7ffce8da1f470a9a987fe298e41ff8fff8223455e6094d29e88762c2f160c130489858ac10567b6925fe8250ae5ff0b4d0b43951fc168e50ff3e8e9718473b22c450ad587fac7ad23f8b18659235c28fa091d36be543fe2a4a17070a429edfafeff0c013be893f448d9e1d950aca87fa4102a4a50bdbfc7ffcdec25e450fa39718473b215351622856ac3a7e76350b4d858ec3e7616190bca878fc2a7e4c7f0bd0856c4187e14bf0e5f85afc3d7e09bf0adf876fc3f7e1c7f0b3f825fc16fe08ff057f9730428fa14c70a5a874f4167e1475164c531fe2926500d0549551fe2a4a1fff0bc483124114a16a505d285c1c7f163fc937b0851f438fa3fc11388874f43dba09870ac3879647c86248eb5dfc54943ffe0843206f910fcce7e44bf2adf8521c2e0e0c492a57556fe2a4a1fff28df952bc18921f0705938725ced0951bf860085494169a1fff0aa08752429921cc9054387c9c294e0ad704eb858dc3a6e1cb70fc082cb42a2e0be90624820dc2cae1dd73b9f922fc2fad44bf8b6187c6c293645e70e4d522fe2a4a1f05285fc7ffc111a1535305693ad493fa4f3f9a1a9aef2ee7f6d3f1f938a86ace7f0c0105a6822c4e27e693f381882a1c294e15810fc082cb49e5e53deb69fd957c29867ddf2a9fc5b0c3ef60a070a3e98d4438f9693f8600900fc1699713f8600978fc18820a410b209d43abc7f1dd70600958fc12824798ab1fc21bced09663f8b388595c17d26f1d0f8d8526c393615ab0fd5821ac3fd61f6b05f587244152214710e848f242887f5fdf3faf9c0fc10de47993aaf5c0fe18020b4d3818900fe15ca16e536f357f7e18020b4d0aa082a1c294e15810fc082cb4c4c6151727978775ca7bf5adf26ef8f704fbbf1fab05ed820ecb9154ddfa4ef856ac2cd60b6b04f59e77e15221c7104688204293bf16c30aed852542b2a083b061d87eac10d61f7b0bfd851f438fa14c30fb190b7ab5bf17e52ad69b79c2fb614950ad58576a85bf16c30f9d8201c296a0aa30efe8598c14c61cc30efd90314175642eb0e5d953ac11a21db4a06fdcd7caebd7f5f8a9287ffca95e0c4930239593aaebf15250fff92d7ca95e0c49302382a5a96bf1f350eeb5cd7e11621f350eeb8759c10de63d0aeafc2b0c178617c31a0c5d57e10de174721075957e17f617fb0fd5821ac3ed61f7b061d82a4481d61c7ca0afc251c841d7e5f8fe7855bc68316e5f8b6187fac10360a1b0ad582eac38d6159b042d8781c3d323a771d315897e2ffe54af0fe382f9c2e6e14ef0e779c17c80bd645f8e9287f64d0bd785f8e92877648a89685f96c287fa290bf6caf0a925c17e2ffe1fff27cf9391a80bf17ff3dcf9de7c2f2d6f9fa3cf88ef29f3f17ff3bcfc8ef47af275cb0b0f51e7e7af275cabdcfc74941162741f3f4f824d4fb3e57b7041c9dc7afb3f17ff323e9f5bc3aee771f22cf9d72cc2dd459f8bdd821ec38f615ab0fd5871ac16d60c1b0a359164afd3f1525323e9ec7cb63e225d3ae587c142f76087b0a3d871ec2b561fab0435871ac16d61e5b0e6d857ec1836165b0a358a86c3a4a17ff3b8f9164c166a149f24fe9587c3b621e4f06288200c168a5d44bb8fc54942ffe0c0f0aec9361af63f16d9235756c7e2a4a17ff1002936b4a23e1d770f829547cebf64c410f2793ab4b43d551f8bff98df4166a149f24fe90fec2ffe75d505cf5447e2ffe7d6f059a8527cac3e1e4f137694334b56d561f8a9282c14d84621052b5e5687e2ffe17bb043d856ac3f5615fb05039664c173e09cf3e5291f92e83f17ff273790dbc2c3e6f6f2c0fc29c42a4a17ff0fff943bcc6fa0b351a1a8527c400a1d773b1a94bbcb56e52af0f27856ac160a08071dbb85fecce5a086b0f648726c3fd2454528688e814291e09cf060787b642d8a0c45225b87b8c420a162b0f15874ac182616130b898524c39a61dd30a699bff43ee2768305e893c62a5df17ff0fff85eec10f6) (ReplayFast.packedGroup 6 0x1d4d056187ffc97fa1d030b818550c3f86082d0f0699ea43d5a0a0f11498553d3c231e2905689bc741031ce118a928753415861fff0fc485a9468320b530ba987d4c29a61f3506098584c1226171305958522c2e160a4b0e95822d415ea3fd50aca85455d8221d030b818f1e46349ec11922587ffb58231fff4a088d0642a6ab411be5894f45420194118fa98534c1226171305259eda5f2821d2b25fe66046169a2b59348b8206390231d250bff878e42c3db0118fa99ae24e359901185109e53bc0230b4d055685b0c44fa0aa2fff0d1df4bd59bfe184f5966c43bd59fe1f3f0926b3dfc3746d149b8a0842f761c7b0ad5871ac16d66648f3f0c2004df124c490be587f2c105616e906098584c12261e21040987ccc2f66162b0559871cc29e60a810fa09217bfbc3147713b195793bbc315490f9a92ac3dbc31fff0a9a857db9bc31fff0a9a8733bebc31fff0a9a878bbabc308010ea687d9411ca14e535c9617862a4a99e10adb85c143eed99e18a92822143a0a1d4ee4f0c5ffc2fbe3ebd312f6c786a95e15dee8f0c234439a26c68f0f0c73441769a1e184f5877ac2b561fab0bdd8201c3ef6282112408ff039dc31f35637063b863e6adae0fb70d52bc2a4db6e18a92a2b8541021d030592bb3838dc33d791fea8a08575c34eb31f3276b863a4a7b090aa48ff2595c380e11ded62b862a4a0ac30fff85dd541021d033db48244c29e6092b167e6f386a95e083eee70c54e42ca209b8f670c29c42a867b690be587f2c1856091306098584c3a2617730bd98212c2b9617930e3985ccc2a72df6104dc87ae5fec20bc90be2879c42aa1a0e1a2cf8a084bb6580e1a2cf8a083fec308130f99b5d83bec31d4d0fff820b4130617c90bbabdd863d7241ad0aa175d863a9a1fed0af682004a77a16e904e482f2418320a81051098c2356c31f350bf772d863d6e631b23a59aefb66c3936125afa0d8326c315250fff82b8c13c69260c1b0c54943a4aea610e32879943aca631b0ff1892043bc6241b04428301c3c0e0bab0e3585d6c13f60a1b5330829c42ce21fff041b85e0c111a17f9046b8220d1c02f9410b2682534122615350fa9853cc2fae1c911e8287fc43e120b110fb88755c1212580ed330c54942bb209d904ab8755c85521ebd2a547a9862a4ad261044287c143d6e82610a8b74987b8c292618f5b8775c2cba1cf535df609863bae165d0f7a9aefbb8c31d4d50608545c3bae88210481a6a851d4253d145d0b0185b0c234353fe19df249752082cec30c7ffc10261e1306098244c3ee61e8b0ec587d4c12565d310a9a999c380c315250fff857654b42095706098594c3d161d8b0be58550c3efabba10ed88d0d5de0246a90beb854d49a61bba1853887ffc2c1276830e86854d412998ba1856187ffd1282c9a152d08304c2ca61d8b0b268758ced061fc30f15824ac2c2609130ee58784c686a7fc33be494ba41305a5a185618204c2c5634350fe19ff0c1606175746908235b934391a106098204cb552343525d46468615861fff0a998762c2f96164d0eb187f0c125609130f098d0d4cb598ea1856187ffc10960a4b3f0e8304c122615350f458762c1256c8c1174b66a8614e21525056187ffc3d86df2104d185e8c2a1a1e0d3db485f5c12261f530a7987dc5b14215430f8e94f44ecc6084b0f258255c182617130aec8594c16261fa51a1a9a593b1430a710a9285f2c14560c130b898204c3aa634350ad88d9acbb7a14890bab8235d1a421fa4ef90c7535d2420c13040982d4c109615cb0b158d0d4a7a27fc3336e85d5de64215430615976f43a2608d704c185ccd1a426270f990c29c43a9a1fff0fbe823f5aa02082d046b87fb51a42467d143bae4842b6226f90b26634862a4a1d250aec8276412ae1d5705a287f14f0f66e5f150d6e4868cfa3beb6910876c3d24315250ea682b0c3ffe16530fb98762c2f96164d0aa6822342d1a15350bebbd0842a861f7d0ad1853f411fa17575110820b462ae1f031a1a82685de0208d7050991aa42c2609570629857643c621fa504d8b4886158a0c516ae085fe34443080105258792c122617130fa982c4c686a6d7119d58f7e42b61f421853894f44113a0c4b05258792c2c2609130b898772c3ea60b1304c187dc4686a52e8c410c29c42a4a1fff4700ae505f28209130fa9853cc17e6150b0ac587cacba6215350beb82e55e982cec10b26822342d1a1f710aa2a5704182616530be58790c12861f7d0a7e87c74a7a217573b318792c12ae17130aec82c4c3f4a3435056294ba43b6215b1046b831442ba20bf96ae0d9aa43cf195c18400875341026085304258d0d4a7a27fc304a187f2c18560a2b2ede8584c3a261713061985ccc3aa61db10ad8878c42a421ee912b5823f43f5a5670e760c20043a9a0ac30fff85e3413461da30f2185f2c3f960c2b05158304c2c261d130b898204c109617930aa585ccc3aa6343529e89a5c43b620ac1174d85b042cda1ee9041682fb4103a1e34fa60c2b0c3ffe1fc3054685935918253d104a185f2c14560c130b898204c3aa6e0c0e460c212c3c960c130b898594c1626e0c19a1a95ca341830a710e9282b0c3ffeb3814700ae505f28209130fa9822cc2d6614f30e6585aacba6215350beb855248d52f3815720ada0412ae1f7d48a087f0c151a164d72a094f44293a084b06258592c182616130e89851cc2d96148b0439820ddf7021f710b049217c13f9e54184a185f2c1826088b50207e5061496e600dca0c58ac12560c13048985f2c1496a600c4a0c2b0c3ffe088d4f00886db228314fd0bab82b443cf21e5b04ad856ac17561feb0af59ec735c8315250e928753415861fff3db48790c122617cb0ac987d4c116616b30bb9853cc2f161ccb049587cac2d560c132e988222c10961d4b0a9a94f442faeb6810aa491aa412aea0410f61825143f4ae8410fd1859342bba0ad50b4687b54105a0c1d0ed485ea42f89e841856187ffc2f1a1da30a8698ca414321f19221882b8340830ac30fff87f0c151a164d041b829c42a4a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16130b8982d4c2ba616330f99856cc2f66162b0e5585e4c15a60ab30e3985bcc10161ecb0b95873cd01e21f8f2e308e7649da22c450ad5851f438fa1df7040389284911ac1712dba603c7ad62561effb8c257414edbf7184cf8239c3f3e0a770e9785494dec2d7715bb8c52143d2dd7718a9287ffd6f62152505a687ffd7ce215ab0f8d85f6c16f61e95060a828543d2e0aad0a9a8df5493fa3b2b275a8762c17161f8b06098584c2e260b530ae9858cc3e6615b30bd9858ac2f260ab30e3985bcc10161ecb0b95873cd02e217ab2eb487eac3bee0a07244696dd44902271160b8c7b643e1d817186009e7b43a81be718a9287ffc1356080712408b1143d2e1df70a9a8df5498fe49fd17398ecac9d6a1d8b05c587e2c911a0c130b0985c4c16a615d30b1987ccc2b6617b30b15872ac2f260ad30559871cc2de6080b0f6585cac39e65b756b5887b643f1e1f0f276889c4388e3083b051d87eac38d61f7b054d8b4e3d0e315250442a3ec43d2eafb15838d07f4686a08130f0982c4c182609130b8985f2c12561e4b29e8a72c35f631fff0a9a97bf31f6315250fffadec618921e96ebd8c74942a920c010b38bcec43c820b910bc8827c42be20a1704c0823c501620bb0f9d8c267c106edb30e9d8c23a412ba663ef1d8c20dc123e099f0a9287ffd796208b10624852157a021d670b17851dc776649fd173993ad4765637d5263f8762c17160c130b0982d4c2f66162b0e5585e4c15a61c730b798202c3d96172b325eb5ac4171e0ac32efa9bc0cb10609f70fe1acac4160614ceeb58c29c42a4a1d4d05619bff43ee27a8304a18790d252214fd041687f0c15da0bc53b276cac63a4aacb10f1482d148692f8b10bdd8ec8c3bd1bcb18e97a22c43d2d9cb184a1947f42a85acb1d86887c6c113615ab05d5826ac3fd6095b38be8a86d7162460cfc58c59a45681b8b18e92878a4168a500f162d878f476b588b18473a8cc3e163a33105cb6c2c6512a099f19b2874bc106e166f6b98602c62bd61deb50f082eac3f561e6b0fb5923ab9e6308370b378cd94133e8730eb98c239d9261973185a6820643fd20b2916d161cc611ce28956d986ecc6142ae1e0ed98c74bd46619b318e598bc83d6630c010bdd871ec2b561c6b0f8d851ac3fd24f77040c68cc62ffe08b1649882b7c3b3e1fff0bba8287c2a6a1d257498855dc2c72d53184aeb77843a49e5318a9285695ef21c5318a4982a4c1826091305a98d064a559e9318a92822153121c9318a92bad44110a17050a82bd8c32263d3910ea6784c615a2813121a4ac743026316710e9285b0c2f76087b66a8856ac3f560a0314a57d8c7b1a257b70600859c5486217770a3b856dc3b6efc31141085eec10f61c7b0ad587eac38d60b6b04f58306c28d63d692ba9872544655fc318e928552415ea3fd5182e8f5e413d615ab04d587cd49881d431856187f0c3a064e0cd218c30043a4a0b4d0b61a0f442afa177d0b16874b418461e23048f8773c2a9e095d0aa487cd47f169bd10f8d8226c29361c9b0ad582eac3f56086b04d587fac12b6097b0fb582facd39e1c9105488799467425ad0cde8d2b2456b2081904d5876ac2cd21e290ad582eac8d0a1d7b0b5e87ef307a316710e9285b0d55a20b8f0a67ac744869217bb043d856ac3f5609eb0e6d8306c140e3d69124082b441762cd510a988280c3fe20aa30ba28dbcb63a30c010b38874944496981115ce87c6c1136149b0ad582eac3f5609ab0ff58316c100e095b0b6d9c5f47ad20ad105d8854c43a621ff10ea085d143a527efcd568c749412baccd10b47855243e6a3f8b10148c0acb8c22b9d5c68999b379a31d25057a8f5e4573a1549182e7334615ea7136c668c892d30222b9d0f8d8526c2b561fab0ff587dec7ad2b8d18f9a8d72bb1a317ff05ef8587c3aee1e4f04e795eddfea1b0d1860087fa4103280d10ab4874a4500180d1bc8b82d33fea30b4d057a82b447af221a3378e9e45b9ea31fff05ba85dd43f3edb512bdbaed4414ee095d3e8e962743f1dbb518bff82e7bb6a317ff7ef08587bd6a317ff0fffbc54416ea177505cf87e7c2fde1d2555b0855243c723d791fea880a450423e64f6a8c250c97fa1542e6a8c30042ce217bb043d871ec2b561fab0e35827ac3cb60c1b0a3582ec42a621d310ff8875043a5227aaf8a8c5ffdd622e65105cf85fbc3a4a0b4d55b082bd42a921e391ebc8ff547f1620291410856543b2ad6518a3e8247453d1e6519dd9a9c45312257b77ec8bde445ce64eb51d9594ab475e6091305c582a4c2e161c8b0fa58584cce9e08b5040585cadc72215250ea682b0c2ffe1fff0e8185c0c97fa1fc304168550c3c1a67a9714887ab42b5a1f1d114982114154a155505b0a81443aee09b738ceb840340a317ff6fc88303c3c9e0af54f0877e46e33a1d250aa491924c65a402d2b167de462a4a1d4d0b528d06416a617530fa98304c2c26091305a585f2c1656148b0b858292c116ae39169c8c5c0dc522082cf1c8c5ffc1286929116a582a73fb2315250e92875342ffe1fff0b0f851dc2a92088d70c887e2468320b530ba987d4c1826161304898762c2f96148b0b858292c189a08b51e3c8b52c3a067d82f0c8c54943a9a2e73275a8ecaca55a3af3263f947dc12261d8b05c587e2cce9e08b50e458304c2c26171316a5872ac2e561cf30416a4a4497fae2910aa182a943e3a5b1d5e4864a46bb061d4cf148c2b0c3a064bfd0fe182774de5dbc918a9282b0c7f923f8b10148c0ac7f8227110a3e827dc161e1d3d0f6c9af94e5ca0b250fe18740c2ec59891ca088d0656821a89185a682b4438e24d1b0af5856ac17561f3b0a8d8256c397614b50abc82ed412da3b24f788cf5e45041af11857a8ff547af24c41223697183ae235d69040c9c5f4d7eda7118b15874ac182617130ec58534c68323af2f588c74942ffe0bdf0fcf8247d582217770b1c825747766ce1117398ecaca55a3af304898762c1716170b0e458304c2c26162b0b9587534116a0af574888250c3c8609ad16a58b46bd223) (ReplayFast.packedGroup 6 0xfba9920d9a36377530ac30bff82a742a8609430e8187f0c29fa1ea317a985e843b61e3a98600854943a4a0b4d0bffa7aa429921cc90a4382a1c3e4e14a70b6b878dc3e6e1dd75d448ecac5ce64eb524feb102475e616570ec5858e412ba0c1305a9a46a4290aa488c8d4c545c17d20af50f8d856ac3fd63d690f9a998fb3d5317ff795487f1c104e0be70bf385abc39de155f5d448ecac5ce64eb524feb102475e6a0090ec5a8cc41826e4890bcb7caa6180216710a9287495ba5216410630855843ac21df105f882c1c2f8e1e270f4085d1d75123b2b173993ad493fac4091d7994e3c3d0e1d8b0489858e412ba0c130b858722c16a6af290a4285c142a0a1f070fc387cd42a9240591c9587dac3ad26b48d794c74943a9a08b5524487c1c15ea3a150f9a855244f162d4b05b585dac3ed614eb362485ce4105a15ab05d587eac38d616ad0bdd8201c2a36149b0a7d8ff045605dd298a9287494169a16c36744823a42c72b5895894822b42e461f2305138285c76562e73275a927f588123af351988762ddc920856d894c30042ce215250e92b10a412820b910bc8857c43a0e1de70bc0873c43ace3b2b173993ad493fac4091d79825743b160c1305a9a08a4290a17050a8282c9c3b4e17a724e4ac8a613d60beb0ad5821ac2f761c9b4c08608a63a4aa489059382bd410e22a630f9a8552413d61deb05cc856ac3f56096b0fb58f55388530b4d0b61a00a42e5a08a30a518771d4662a7f11d958b9cc9d6a49fd62048ebcc172e94890ec5600a618020b4d70e482b942dca09470617875bc3b021e2d04378ecac5ce64eb524feb102475e6095d0ec58304c16a61d2562e4a9224392e0af504ca87cd42a9217db0fed820ec18760a3b0ad582eac3f56086b0e358201c2a360beb054d89205550208191ee085aa38b9315250a4285c14392e1d8f057a826542fb60c3b0ad5821ac3fd60beb1eb4aaa03c39316710a9285b0d41921ff50406830342d8e081f1d958b9cc9d6a49fd62048ebcd4e22c53129c78762c12260c130b858722c16a6f2c90a4285c142a0a258af964c22d4167ea4890acb99d3c15ea1f35061f85cfc3a7e14bf0e5f85afc3d7e09bf0adf876fc2f7e147f053f879fc3afe1f7f0e7f85bfc3a9a0ac30fff822345a9608bf041682ffd252215ff0e818bee43e7da0c9f8a48311c2c5e3b2b173993ad493fac4091d79a9c44a71e095d0ec582e2c12260c130b0985c2c39160b53040585cac116a8d495244b2d263a9a0ac30fff8225c3e6a6b6905b08b52c105a92910e8192ff43f8615430f06827742b5a1554c6a4c54943ffe1ca50a4285c142a0a9131044b8263c2e9e0af505688892c573a08710446857448305f1498a92ab924168ea3311d958b9cc9d6a49fd62048ebcc152e1d8b7724c52152911ae4984aebd924298ea308fb24c5495f2022af376c4a1124134a1ca50a4285c1462e61707275a8ebcd4e22538f05c58244c2c26170b0e4582acc2e569131045a820043a9a1fff0f9aa9024111a2d4b058b859d4105a0b150eee82a048e5208e10a4c6112757123af3538894e3c171609130b0985c2c39160993040585cac116a15250ea682b0c3ffe2d4b0416a4a4522621d0325fe87f0c2a861e0d05d185514128a15ad0aaa82d843e6a6f61232487384ac5a0b4124166ae2610020a7105308598412c216010ea682b0c3ffe088d04a68762c18261e0b0b1592e0bdb13a3310e9287cd42a92202975006d62610020a710a9285a443d2209910ec88219c2cce1ce704f38205c2ace095d70c4852142e0a1d2766688569bc3131f6740c49793c3a4d81898fffaf344174e088304468253470520974e744f6a250d12d8895d4485a4410ce16670e738279d6511868985138205d7513e931620476a26154e15770f3b85ddc2f6e087759447ca277a021476d944c5495b112b8897c808abcd391208850b8285415ec62206ace44f1225f1124eb524fe8ebcdd2621d8b0e8ba52261826e48985a9a9226e6066bbce244c22c5cca2f889a0ff8729b71131f675184762262a4a16870442987fb51130ad70557952bc175df089860085ffc1482f6e1041378226a95e1deed044c7495c262b1d10eb2851942cca337321a47bc2697fa397d04a673c2628ca166519b97dc2614e21fff0be5820ac1826091305a985e2d1611fb09aeb49917db6131f1b1fa19afdbd61317df5584c5bd593c1cb098f7a9be7b1613094d33c185533661354af046f74c263e6aa0e0c984d52bc3fbde309aa578277b461315250fff8278d8811fd09dc8485ffc173e099f66847b426abca3d7921a473426af6e1d2f0ecf8217c3a4a1fe3053b879743f3e6bbf0b7a87a5b721315250fff83125a211e9098f1b8557d921354af0a6f624263a4a54af0b1c87ddba21317ff041ba7024173da1098bffa9824ff12080705038bd6c2b561fab0f8d85eac10f61fe92f56943443c9e4b2d630469826b03e5b1ee304c54942ffe080705038bd6c2b561fab0f6487c6c2f56087b0ff491514c8be50d10a478303c139e1ed9062285b14896d9c09aa578217bd81397310f8d8526c2b561fab04d58201c3ef6717d1388690263c52d710e204c210d9e62d808fc04c281c46d2717cec04c5ffc398ed7f105cf6a0262fb60a3b0ad5871ac135617bb054dbff83c0130a19044c68027466250fce004c30042fb6083b051d856ac3f561c6b04d587fac3ed60a9b150d8cf2bafe31d250f1c8767d97e1a7f18a9285215e16187f185bd853ec2b561c6b04d587fac29d6662ee5f8c59bdc7621f356bd8ba1c4106ee3f1ffb8bf7c57ee1c3f1950d8e9e473b1fdf18fcfbb7c37be31d290f6889e6c3cf1edf184cf829dc11ce15256af8addc543e1d5f18bdd87eec10f615ab05d587eac16d60b7b0eed8306c3a5e0c0105a6a7bc45436147d0e4882475c3e314a10a4a687c62a4a1fff5bd8874bd3de2baf10f4b67bc618021d250e32879943aca248123248906c140e2f5b0e4887eac3b8214a1187c6ebc62a4a1fff0a9a8df5498fe49fd17398ecac9d6a1d8b05c587e2c1826)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15250e92bcf64110a1e39060f87ffd38721f1d141085eec10f615ab0fd582dac183681390a9aa78e3027315250aec87fdc3e6a459ecf1cc29c42a4a1fff691c8765c3e6a459f150d82a4439224d310ffb82d841822fc391a1a9c024a612168d06099342416a66ac90f8c748e67ad21fff0f9a8724418225b317e1cc7ffc129a33611112670e610021d250fff8eecd20721d970f9a855254fb2202936d9934c43fee159f04468b264129a0b1505c582a042c2608e10ae482acc2e319039a6988d0d42b3e08010fff822345932094d058a8762c2f160a8106098244c10a60b530f058254cec61a7d98a92874942bb209d90ffb8223cbad26f510e32879943acafba8f9ecc54943a4a09770b1ca4764290a0c1f04ae8eecc10021fff0acf87cd58012088d164c825342a2a0b150ec582e2c2f161e953fa68304c2c2609130af28214c16a61e0b04058254c3caa17413b18647663b2e159f060f82575cdb23bb37b84abb641106bcd10b676bb662ffe1fff04a182a743e9609130bc58fa6bcdb315250b8285414149e8cd10b676eb662a4a17ff7f2c822c4290a0905058287c15e112dde9770ca0b642c6eb30904af60b662ffe1fff7bac9aad42fbe17af0f5b82f3c432e16170fef8249c2bde15df0ef78785c29be083f4484923f42a3ed1092c7b87dd475e61d8b0609ac34444961f1b0a4d856ac3f5609ab0ff58201ce2fa1f35150d9afdcfbae160efbacc5ffdbab21ddf05ef85f9c3e6e16af0e778557c15be1e4f04e7875dcaf6e17ff112e8587c39ea625f3fc48201c140e15ab0fd587c6c10f680d0eeacc30043a4a0b4d0b61952bc29921cc90b6485b5c3c6e0b37055b8235c2eae16570b1c8797417d21f1b044d856ac17560b5b04038256d82b20aa306129831382b31d250fa298623fcb317ff74cc82dd5b4b21d490a4387c9c15ae16d704eb858dc3c6e0b370f9b872dc156e825911f4b2d83b4b317ff7e2ca9164150a0c4704338735c105e172f0b57856bd04b2c259aa5785ebb04b394590fff7f1662ffe1fff063082c1c390e0a470aa387b1c104e16277b70a51661086e4598bbab3cc348b317ff482c8777c17be0be70bf382abc39de095f0aaf82b7c2f2eeb090421b8a6320b315250fffb3664108608850b8285dd5a032fd9975ccbde6413ea156f69cc7de670f32d3990b638739c146e0b2f0bafa8c230f3309470b3387b5c3f9e1eef51847ae662d221d0704538519c15ce0c17518474e679ea21dc704f3854dc115e0a5f494c7f6666446262315299d9f43e2e1f975184736663a4abce158f0952bc18ae1def0f0b8537c3c72cee10a8f7e6663a4a4b9b1410915f59e11e9998400829c42ffe9e990440852042ae21d710f9382f9c3fcebe997f4cd52bc2c2dbe998421b7a667766e3a8cf4cc54943a4a17ff794c827d43d8e0ae70b1b85cbc2ade0a5f04af82d7d66120997044285c142cee084f0b1cb63a43fddf2999dd9bd26365331d410e949994325331edf53f878a662ffe1ddf0fe38209c2fce17370f9b82abc2d5e14ef0e778557d4011f499860085494169aba197844b77a5dc32ed190e8287815e632af190a64873242d9214a70b6b878dc166e0ab70fc087adc3bae1517318d85d5c11ae1ef50b2e916eb5e33c5015e70ac7859a0293092a578315c2bde1def0f0b8537c2f5e99e1758c82f3b3633ef1170807ac663a4a1e3947709ce6c2c1df3198bff82f7c2fce1f370b57873bc2abe0adf0bef8587c2f2e442b0f277b4662ffef91905efa34662fce1f370b57873bc2abe0adf0bef8587d96121796fc8cc74955c32c5015e70ac7859a0293092a57a242418ae15ef0ef78785c29be17af7e84b14c4ce9e8ee1267b8583bdc3317ff54446b8662dae1e37059b82adc3d6e1dd70a8b8595cc6361e5d0f7a858e4d77dba198a92874942ffe0843044285c142a0af4190ea48721c114e1cd70f6b828dc2a6e17370a5b8245c14ae0b570aeb8cfe42c72ccd0fa0cc74942ffefbe9680cb8ea414fa1627060b872dc2b5e1eef0baf87b7c3bbe0b770f0f87e5d6fd2094ee80cc74942ffe17650aa38799c13ae082f04b785dbc29de16ef0fd78525c3f6e158f5bf4c58e5b1d1d7e98ea682b0c2cfa1e7d046685b347f09fbe98e9285ffc150a0a470a3382b5c3f9e0b2f045782abc135e0bb70f4782d3c145e1f170b1cb3ba37bd354af0af7777a62ffe1d490b9b952bc2d6dcde984e6a37a63fae3af35388b14c4a71e1d8b05c587e2c12260c130b0985c4c3f260a530539825cc3de6170b0e4587d2c13960bcb05a9856cc16e6099305598202c2996172b0e79a3ba39dd3095d466863ba62a4a1d25045aa7da4122eeae9044285c142a0a0a5705ab87d5c2c72a088f574c749447d298e9052b876842a92a2e905abb63a42bada2e98a92b23a519d20aa50622966743cae202936d987c7454158ce9853882b0c3ffe16b90f5c8554429fa1e710fe1858c4291a26f2ec74c257599a198e9efb487c75c1d215d6e474c5494158608830f2185be429fa6c4ef074c74942a921f3505d0976ccf71a1e56efb4c2e843dd19f698a92874943ffe14855dd4823a43c7215d705f287cd4111abd6905abb8da516d21f1d14108550cfc1a459f0f2b62da63ffeb96978b4b51a43c1a72b4f1b4c2b0c3ffed669553487834fcd9bd698a92a55a4164a16450522831149d9ed4310e7085f5462459569856185ae43d7216510a7e9f9b4c361b9698b9cb59a5e2d2f2691a4991f951f521f56f8b4c74943aca14650b328a86c88521feb060d856ac3f560b7b043d935a438fa27110f2b87b74b1520b18eb34c549415860aa50b74aa9a43a060c430fe199ea41746154519596a9a62a4a72b50aa2986c3e4d315250561b51a4e56a41830b3a8250c3c8666b10f61830c439d21ea3174787e942baa1dd50b2c85f13a8d315250e9282b0c3a0608830fe187d5d1f521fa50b7490ed4158a0c430f2b9bcbc168a5d690f6e8906c8b261c91346c87fac182215570ad58596416f61d3d0fde63ea62a4a1d250aec827643cae155705a2975a43f8a) (ReplayFast.packedGroup 6 0xe3a905b37531614ce1e6f77827931610021f0106308741c290e0c4704a385b1d7e8aa8c5ef9c87493918bf80912406231642d61cb2f862c5ffc2d2208670e738279c17ce08177f9c603162a4a170511e16fd1610020a710b8082dc57689af45f3a287ffb9e8b0a8506238735c105e172f0a57b2513ce8b08f50bba8b08c4ca61d977ecc6ed17c7521f46eda2c5ffc2e6e095f0e6fa7aa4293d8b458bff85cdc2abe1cdf51988527bc68b0c610e438291c2a8e1ec705e3a2514118d9d458b38854942d861fff778287614170a17850fc28735c105e14af0ad785bc43a46c25904218278de28ac9458497a251704b2e3a8f8a2c7ffd228a17750e9764516108617357622826ac3b56146b0ad582eac38d617db05bd87bac10b6175b0ebd827ec38f643494d22858bb8c8b15250b8285414131eb0d10ba766916169a17e52ad687a54112e1d2f0a8aa1614a71e1731048985c2c116afbf90ba787fe43a3a1782f622c58bc12ba0c0105a6a8a14112e83850b4082d04102aaf850bdd87eec2b560bab0f8d85f6c3dd6175b04fd87fa43d2a171d0a8a874bc2e62178329c787fe41226174f0b85822d5f7f1af85860087495b70a083b051db11c43f561c6b0eb287dac153608190ee082a43b70b08010fff87a542a2a1d2f29c78244c3c26170b0e4582a04116a0831104860e1618021d416342bc6143e36149b054d856ac3f561c6b0fcd85eec2af61f7b051dba8150b0b0c0105a6852842d420895046c82ab42d7a0c3d0fde7c6163a4a0b4d040c87fa4f3daf6850ad585eec155a0c3d2c68820ec3f561f7b0e3e875951909f685848d8566c2fb658d10b54a9a16127a20dae342ea025750a465175026ea16169a1f1b044d856ac175617bb053d85f943d2a08950556830f4e979a2858e928552460560c017c4287505190a0a9b0e35828ecab598c85860082d3410321fe93cf682284155a1c913e3496343f10b09e12ad69f1a4152198858600854942e0a150504c785d3c4496ffe10f8d8226c2b560bab05ad8256d653215690e9882fe3de0b16710a9285b0c3ffeb0050ffa83034141a0a3704b78597c2ebe0a2364848210c13c688051f318207d300a1d35040fb38158a0a1f1b044d82a6c2b560bab0e3585eec3a760a3b0bf283004169a17550f4a830f4155a08952e87875038a0b0c01040c87fa42fcac1050ea085ca43b8217c10e9487d5416761fab055d85bed420b1e030bda70416180216810b5087a543fb6ac0505d5874ed5409ce0585a6826ac28d615ab0e3587c6c2fb6153b0e3d820643fd2aa05055685c75d40b17e50f4a6a816169a0c3d047685d53e40b152505a685c142a0a0c4f0567ac3444496089b055682eac187a1fe534546b01618020b4d0bed828ec2b561c6b04d585eec153643f70ea06101615861fc30e818c8a3b00b0af5740266017e552171ef402c74d4484a17e529d6620163ffe177504cf6c016100215250ea687ffda3f21f6504728539439ca0b6f057782404160214cd0f66af7a4108609e30fd782575d7f22c23047a8b7a3f7f3538f06188244c39163978f5fcc5494158617ff42fc8525c290aff390a378ecac6faa1d8b05c585e2c182616130489858ac10161f4b054e8550c1286a5f90fe18558c4031a5f9856196ff43ffd85f98fff829bd79a2538f0fa78244c1106088d0e45859d3e3f31fd50bcc820d3a3f3d0f905bab3be57df2ed0966808210c40e5bef98fff82575edf2dde9577cc5dd43fadcef98fffb94e5c611f6f98a9287ffd55f2084304f1823d42eeabaf97ef0881cb75f33365787c85e7d92621d1ed57cd52bc2a3e33653e8e83004169accd11feaaeb84a33a1cd11f71b47843a8209ab0ed585eac7b8615ab05d587eac12361f1b0e6d82dec3bb60a07040c87fa454fa248106168547446865cb50b547c3e63a6a4eb33fbf743e62a4a1fff415cbdde415c616e304f1852943d4a1da50bd2b340412ba1f3522487dde788f2e3096ef4952bd9a02095d7f9c85a7c9d6a633124febf424a55ac53153888ebcc12261d8b05c585c2c39160c130b0982d4c3c16080b54bcba5e418ae1f357abc735e6116a0af532307d5e62a4a1d250aa48ff2440523f8b36d99bd84ce9e27110b0798f94e46de979c4bc9aef352f3152504d2aeb6312f315250ea682d343ffe1f350446822d4a8aa0bcf37b0b002504f239d92e30856ac588a1feb04038583c5436ca79041685ab4155a1d6915ac8526c3f561f7b3eeb89c44c7c9ca798ea687ffc6a9617ed0af68520c7ff216350f0691d3b04f30c0105a6892053de2464904038bd6c69821e950ad5823b43b82091b0f8dac3442d51c4798400875341086e07905a485d243e9208c9049b878043a021ccd04e6bfce57171e0798ea682b0def72175d0fae8237429ba1f4d05668270dee72ff390f8f7dee7af720855795475ee7fe720bef04ae87cd4a3ee7e1d3ff2b0ee3777315250e92852142e0a150537b085a5c2f1e1ccf15ce855247f1635cb406870ee62a4a1d4d0fff822d45d0a1d1f305682534a55a7ca50ec58244c18261fb305398722c105615f30f05858ac5a960b95041685ab5237214850b8285a5db1d2178ec8dcc2004169a0ac3494892ff411061d030e67854e43f8616a337b0af344155a754f0eb49aef456b2c2b90f8d8226c2936db090540856ac17561fab1a91826ac100e097b0fbd85e3ce2fae010d15cfacc5d811c2b9c80882003057315250fffa4c2413c6d7e9048987d4c2f16094d0aa6a52e5fe721c9eca5cc29c4a2621ffed25cc78043a021ccd04e6ae2e617ae49fd35c68ecad1bd1a8b98e92859a456d588b9acff8550be17317cb3238820aba17352ad0489820ad4173094350408550b017316397f9cc7494895adf39ad36979133e73093d05f08a61b5e731d35679cdb5b48afaefe0fb9cc21542a4a1d250fffb54e42f120c490b5282e94babe1d9705a985d4c3ea61e3906098584c12261cb304858784c2a6a0c1f040087cd440523fc9657087fdc3e3208e105408567c162a3218ea9cc7ffd4a72e5398bba8567b4a73)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe1054882dac2b56163b0fcaba0531b2b1d250aa4ad65610aed595c24a87e7b2b2b1fff764aa16542a6ae3a8c2cac5494153e1c770442b26542d2e84950e8f726563a4a1549101482bd43a3ee2950bc7a5a543e3a53d12e60976ccd6d21c7d61e29653c1096ede105b087b7418269b30cb4aff2542a4a3f8b4d8c8ff247faa3d7976f08a0842bb209c91388851f438fa36394ff08f5859bc1e295d5409172df3323fd534b47f256fc3af0b904a1a7b942a85ec95f94482fbb592b09350f9a85cd5f389f495860082d3429921cc9056485b24156eb094c24ae5045e12a53d104258792c182617130b2982c4c9e7df095d38ab4253612b0b2d697274256686a5dfcc84ac2bd42d2a1fdb041d830ec17561fab0435879ac3ed60beb3cef73c563a4a1d6561f87dc5618020b4d061683055c3e21e94d38ac204c3c260b1306098244c2e2617cb04958792ddaa1cb158fff85934e3921d8ad98ac753415861e750eba822d42e061d03058585c2c3e160c1304898744c1296092b0b2587f0cdce2082cca8ac30042ce217ff0520859042ac21d610ef882fc42f8e08270f13b58543d0df115c1f29a723622b08010bb0823042931e1158ea685ffc105a3633054e7f85618021671710a855843ac217c7288dba8543e0e96156b0adb124fbed96158a9287a1c110adf652a6d82dac2b5617bb141085d1bd42b15250a42b7d942e8e28210bdd856ac16d64058f10ac54954fca1de7348da8054172e1485050fa10542aee095d1c2582dec29f615ab0e35826ac3fd614eb272261057434a343512dd94f44bbfa1d9ef40ac300413561feb3568875042ed609e105d5874ec11a9a015dff2b00562aee0a1f04ae8adeb7fcb15250e92822157fc21549255887c743b3ed0b9050f8593c15eaaa80d3f2c30042ce215250e92b9794290a08850b8285415ebca9de505c885e44154e1da70bd3858e4939283e584f5ac8a42b5617bb21a467796af6ecde4f6f2c2bd497362dbae6f2fda959e721476faf2c7494164e206b0b1cbbc13cbcbf9e558f2697963a4a163904aeb7d93f3cb1d250f1cb7d943e3a7e1d785c8550c12869ee504736c7963a4a1e396fb287c759e727e1d785c8550c128617ef4f72c7ffc111aef08d772c3004169ae4c56fb28752429921cc9056485b24150e1f270a5385b5c13ae16370f1b87e04165abf65697285cd525c9d2e5d9b08595b25cb15250b6185fa43e36149b0ad587eac12d61feb05ad8201c3ed61f7b1240871f428fa553f049e858f412ae0aa304b182af439c61d570f6c8a86c39222c510b88828143e1208d7175285b143f4a3fb73b5687dcb7ecbe3a90beb77d9618020b4d4ab285d9415ca16e50ea38259c3dae0c2f0ab7875bdf6cae3a90e377ed9610aa1735043787a542fb6083b0ad587eac3fd608070fb587dec4902147d0e9e87ffc54361c910608859bc111a094d0ec58304c2be61e0b05ca828d32acb0c010b38a25942ac21d610ef882fc4160ee34574b2c5cd480b26c4938e862596180216715bd285a44172217910fc8827c42be208a70f3382b9df4ca08e950d2bd995c7521766fb32c21542e6a1d6758929d53ca64208e73e52b2193f4cb0aa70eb3a019410aa1d3512f1bfe94ea9e15250bf287a5411ce151529c78244c2e161c8b045abefe42f4ee0650f53b6194134e1ed90fff82234129a1e750ec585f441826260f0af982e53b0cb1d250fe2859a488ce2b58e432c7ffcd77a524105a9982b4668a2542f032c74945d6e1d6534d16019762521766ffd2c5cd4d39209eb0ef5856ac3f5617bb040387dec6125b7a5ead28219c39ae082f0b97b3d142e6adba54ea285edbb74ba1a50b17874959b4a08970aa483004ab5a0af549d2dada42fb60c3b2534827842b56086b0e48826ac17d64dd30ea073696686a25bb29e8977f43a5dd5a58b3885b0d6d4a09f50ffa83034141a1ce7051b825bc1446f6a50f3b8207d300ad8050acbaba94686aa1a584098784c16260c13048985c4c3b1617cb41e26ba964b7653d12efe8267bed4b08e977826da97604afaa50ff787ebc2baea8c57ce261a9611d2acc4fd52c29c41586b0a50474b5315598a15f505fa85fd429ce0c3704b8904c4109e1d8b05c585e2c1826161304898204c111617930b798202c12a6082b66688265d518a0b1f416287cd46caea40905fb87774be060a550ed88779416a1b0a58400829c42a4a0ac37512b54942bea1df50bfa8539c186e09710ae1859dc82621d8b05c585e2d1c020c130b098244c3c16084b04c98202c299609530599820acf6d2dd2504cb9273cff4a1db10aecaa314163e47830e6087383ba4b1d4d5a928d95c175a086d589282954163db525f76287533aa4b0801629282205518ab4c4e292c2d359c4a9125057a8ff547af21f350aca876549d665cc16b286c4963a6a25e32ad664497424aa8c50e3b68497518a1f353aa782f5cfc3a7fe529e88d0d4bbfa1d1ee712c20043a9a085571d4927f476566b8d05a485d243e9208c90f0087404399acde8f512c20043a9a1f6504728539439ca0a670f3787b35518a146f1bea8762c17161f8b06098584c2e261e0b0565858ac10161cf3053785494158617ff0fffa1014111a2c990f619b1f4106a08bd062cbc7e43f49b0258400875359d8ab9c561e287d9411ca14e50e7287f3414ce09010fd7aa31428de37d50ec582e2c182616130bd9858ac38e6080b0f9aa4f14292e0a6f0a92a1015f7f2a5f90b22b7384aed993c58e92903b42a922028e1e2ea315bb8983c584958792ca7a288b8eee2ed715698ae3a90e3b9f874a7a2d0b90e8f6d71610021d4d05a485d243e9208c90b93a92e3f38be3a905f76e71614e21d4d0561877d42fea0c370f37859dc82628e010ec585e2c182609130f058212cf6d21cfd0416bbb162fda15ed0fea73b1614e21d4d0561823a5a98aacc50afa82fd42fea0c3720988762c1716178b06098584c1226088b04258202c1056a8c5058fbf314105a82c596a587a7bf98b1d4d0e7e8550c2b5a1ead052a6b3161002b0050440bc315698b) (ReplayFast.packedGroup 6 0xaf55ff0aaa043b2a16950f2787c742a2a0b9f7a86c549415861fff505c85f2c182617b305858222c109615cb0b15822d5080a1ec30b22853f4111a2d4b69ca859d42a72df60e086c5ffdbd32149eff06c24d4166adb44ef06c5ffc2fbeab090bcbac8343aeeba0d6680873d4b1ee405f60049bd84ff124ae526206e8362ffe09356680873d4166a637d2c7ba8424293db20d8a9287c159a021d250bff873d480bec9e10eb29fe242f2e08070503856ac3f5617ab043d9d72cce820b350a4f942fd76a1840d85a6a37d5bbd2a80d4406872b5c111a80d85a6852b579c1880dfdfaa5fd4a95eadf50fbb8547c3e6acf390b4f923f4a3ee37d50ec58304c1116b7f5062bbdfd6a17e085edbfac2bd5afebef1166bc65fd63d6ef495318d879750feb447b35df7efd62a4ae3f50f5bbd254c6361e5d04749aefc2dea1517048282c15bab1e3f58e92952bd5bea219742f0855242a3e1f3576fac2bd5c529adf5fb52bfce491f98df58400854943a9a08435b7a87524169217490f6b852dda3ea1485044285c142a0a0917052b82d5d41121f56e8fac575c2a4a1fff0f9ab3ce417ae153535c6a1a955dca0a570f8e8a0842dd2459f3c566dbd618020b4d0fffab25529ea15410a6487324156e1f810596bd25539ea1dd704aeabb942fd215350f8d82a6c2fae15ab0e3585f942bb60a3b1950673d62a4a14850b82877a42a2e17570568bce04de3994f5860085494169ad175057285b9413ca09ef0ec0878b5a1ea0885043b821bc12bac5c8e87ac59bc2ce21d250fffbc5d42a6a086f0e37ad5d411628495043b82574e8d217db0fed820ec147615ab05d587eac38d61feb040382bac39760afb0fb585b6c3ef60a9b150d8920415221c911e82871f43fe20b550b1e87625eaea081905b287ee42f7217b4fabac27454209b5758b3887494392e1549057a85a542fb6083b061d856ac3f56086b0ff5b25d63ed60beb32977c5d7beca1f1d7e4a745d63a4ab4d50474b02d5bd320a9f05f78257577721d1f1742a99d4ea9e1549057ab33444052e1011dae9235b4ceb1d4d523a85e3d076aa7152efea82e42f961fcb0615828ac182616130e8985c4c2f660b0b04458212c38e616930ea9822d45a9654550416854e439fa35230bd082c5515aaf4d4d23ac30042a4a1d2505a685b0d918aa809515ca9024e85a6f61678a8e764b8c2170f0afb913442b564ed10f6c8226c293615db32a4851f417561fab04bd87dac2db60a910e4883045ee2a0aad0a9e824742d4616630f4a82d9417820ac5040882024eada17d12d67922b45e0a5240c1dac54942ffe1fff0b9cb12d4399e6f616004bec2504f215f71cec831142b560c5b0e9ca4ad56d6a0c130a4987a4c2ca61cb30a3987a2c3b1608cb0b26a48d525221e436c5a853f42ba208315dd085f75b0ca1db10b8785e843f92b3d4db5ac20043a9a08130bd9bb4d42a720b150f7682a05c22a0c290f28a4a4439fa1eb9053a871cc4a1a09b0c95ac20043a9a17cb0fe58304c2c2608130bd982c2c2c56ed350e39854e4116a0b150f76a55a415020829708a712d6186208836c5a9ba0c2f95d8b5c9488790dc22a14fd0e8a9000d8c020c130b2987a2c3b16bba104d8702d62a4a0b4d0b6187ffc10aaff390abe875f42efa091f04ae9245c2fca55ad0f4a8215c3f3e15150a42822357baad435060087495066a0a0f3e5682f843aca0a917eca87dac2d424e82c19ac5494188aed35060985f2d6269ed35853887ffc10260b530bd982c2c1116162b045a879d5080a2d4b061885f444aa6e1150a9c87dc4ef06150d17cb871cb626b1fff0a4987a4c2ca61cb30a3987a2c3b1608cb0b26ad8d41862088304d88790c29fabba0db1ac54942ffe1dcf491aa4a443c8614fd0e86aee842fba1db104d8857441062d8650bd08723c3db2b114c91ac29c43a9a17030621b84543d5a1dad2d02acf543b7209130f288582411660ae17004750d62a9ebdf179ea8283d706a0c130be5b7f53706b0c0105388749416a60b0b0445822d43cea15d1061885f443b9e1f71235687fe4100a0809776a77f5615861fff0f498594c39661e8b0ec585b2c2c9ac7d5395a8268c3c85c7d58ea68220c2e061dcf708a91ab43d5a1dad545cacf54391df3d5849e8aa5b67ab08010a9287b64ae621d0d141282b842e827ab0deeac30043a4a1d4d056187ffcbbfaf4d504418740c3b9e8ad50aa7af7c48d5aced50aa18b03d01021fc30a36821b42c561e2b06098584c3d161d8b0a45859343a1ab3150404857443ff20805776ac20942d426c68e76ac29c415861fff0be5820ac1826091305a982c2c1116162b0bc5822d43f86164d0f3a8543456358ad5d0408550c2f961fcb06158304c2c261d130bd982c2c11161c730b49854e4116a35232fe7879d3e9abe39504a16d3562a4a1d2505a682b0c2d861fff4aca821553f2a091f7f0aaa3143e3a14770442a55543aca14650b3285524543644293e3d82a5c3fd6343504d0a125560e215ab04098284c3c260b1305c78796c120e0c130b098244c2e2665c90b298762c2f960c530ee5824ac3c960aa304a18550c12c61f7d6a808260c3f861ced04d1887ac2c9a096d0b46855e43c620c5104d8655574aaa84950bf7695562ce215250e9285b0c3ffe0a975ff099fc4405217ef0446a495413ee15d9512a82e3c15a265c91fe482ec415460963532a8220c299e1d310a9883094e1d61ff136349f3c43fd5a6558a9282b0c3ffeb9417ca0a380412861fc3048985934128a1593045985acdd081925585f08b0ed78a9a2558a928576413929fe1462a6f156169a093d482a821f42c2a0a1d10f5631562a4a1d4d0aec82724188ab6e104a185f2c3f960c130b0985ecc1616088b0425871cc2a7208b516a595e0c1059905585f082a4416d6176b0ad582eac2c761d3b4f9c67e562a4acf39248b85ddc110a17e546cab9e5415eab594f3cac7ffc484a16950f8e85455ab2a08575ff0aaa042a9e1f9f0446b4e5460ba1dcee9cadbe241106e3958be58304c1616088b32187f656127a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d7059b87adc3bae1cf50f1cb2d8369dbdbad7f4cacc25651a9309612caf7a5c61254af0ef7874943c72151f0f9ab3ce42d3e1fff7bfa87dd410bde0ed8bffbfdb52edab28d0bf37fdb63a4a17ff0b6b82cdc3e6e0ab70f5b98c6c2cae1e5d0b1ca1fd32edb17ff6dd6a0db43bbe0bdf05f385abc29de1cef04af8737c2fbe57b70b0f85ffc3ffe1cf5312f82b8c9b26de0cc1b6d52bd501afe995984b096512121def5f56735b62ffed96d06308741c290e0c470b638771c3f8e0a270b839057c124dd96d8bffb25b417be0827468c725b63a4a16c34fd6ab9b439461d6f0f2f87d7c2b2e081f0a6f82bd43fc6165d36619a56b5cdbf86d05d7820fc11be1fdf0b0b8277c2bbe15ef0bd7877bc3c2e151f0a938315c15ea1d250f1c855243e6ad5ad1014b8a543a9ecee10a9287ffd68dadead4206874142dc614a50f5285e95de224490da36cd0642ea61f530b098244c2916170b6bfa7e1b63a4a1fe363d6b9eb510da1cf50b7a82a5b10db0b4d6036822b4142e091f042b85974c261c06dfdd682a5c2e8e086f0eb39083b3f5b16d70f1b82cdc156e1eb7318d8775c2a2e0af57dd679eb6185e1daf56d671eb6c5121f35050f7eeb62cba23e935df76eb62ffeb1e1056f7aeb63ffeff39058f854d4163ea97952f287fbb275b1c870aa38589c118e17356b567f6b610aaa978ded6c2575310a260b63227b6b610aaf2acd6d6c74942f5e162f0ff185974a8cdd5add8d6b66b491fa40cd0fff85974a7e615353aa7766b63a4acf390a8f82a5c3fc666315c969ed13635b1d25050b8785c164e1d670ff185974e061feadef4c82d9b7d5badf50fbb77ab712129d450fbb7bab6290ec500d756c5ffc13ae082f0bb7b6ab429ddd6ad8600859042f8e84ad046371ab63a4a80b90b437eab63ffecf39460076ab63ffe23e90a9aaaab7e55a146ee556d56b415ea3fc4f956c2005855a1c810e438229c146e8df4e156fb2b42eca15470f33825bd9e721faef656e12b43a8e1d6f4566632b62d2a2f275a56c59c42d2a083b061d87eac10d6c974c256c59c42a4a16c3561685214110a17050a82bd4b5865a1ff505068271c2dce1ef10acb8313c159e0c010e9282d342a9299cd040f8f98d8c5a4ed11a028892de40aa92d0f8d8526c3ad2f62d0ad587eac102a1f6b0ea082a443a621d550e3e87ef438ca1e1d1d8d70cb72a2af92d6e9682c9dfe71dd2d8600859c412baff3905c885e45ff49f52d8f4382a9c432e85e10f3b82b4428ee7b9b76f27e4b63aceff38dc96c71ec400217bb36ae821eb525b0b4d0a9d874ec167615ab05d587eac2f76089b0fed8746c3fd208197ff0963442d520aad040ab1f343d29f62d860082d342eaa1f55061e827855799c62d860087494169a09ab0ed5851ac2b560bab0e3582dac3e36153b0ab5871ec73b21fe9040c87595540a1c9105568228412d21710d616c59c42d8691cd0ffa83034141a09c70b73853c414461523040f85f95db9a095d6c02aa7359c0a1d2505a6acf342b56169b0fcd8576c2f76157b0b0cbef343a760bab0bb58226c3fb6177b0f4ab1f34155a14957b8a9953d0b09c7cd85a685c7456b1fbcd860082d342eaa5d0f061eaaf363a820aad044aab0143d29b3cd8e7587c6c2fb6153b0a5d873ec3d2a17552e87830f48ca2f574f6e6c79dd0b9af9cd141085eec2b56153b0a5d873ec2eaa36935ce66173615eab9ccfce6f6015739b1597424a8267b339b0be1166d99573539b1d2505f099574de621d3b0eb28d36b239ba1cd4a8aaa933439b0c010b38bdb35549a15610eb085d1c504217bb0ad582dac1121f6cd92f1beb35cd9a1d6746fa79b36180216710ab087585d2c9facdf566a1254398e08e736b67ab37959ab1250f8372b37c31a6d6cc566c29c4158617ff552685a143d0a098504238519c29ae0ad70fe7822bc155e09af770cba935a99acf390517753362a4a1d4d05a687ffc3c5ea9790517bd785a69a095d0a9782234129a1d8b0bc587e2c182609130b8982c2c1116084b0415873cc116a24a516a5820b42d5a9291044182d3cdec2c0090556bec2504f21d690e7b8e76456b21ed90ad58526c3c1e08070fd587dec4e21d34d85dbb85343e2e152f0a92875343ffe088d04a68762c2f161f8b47008304c12261713044185c0c1026163304258254c16667b690e79820b4686a53d11252851b42b6209d90f74820c414d1e14d8a92874943a9a1549057ab8a55a6121e8f0e7b857641392680f281887dcc29e6f76106098244c39fa084b0599be504105a1fed0b747a9363e6a0a2ed526c2d342d8617ff5dc685cb43e5a1cdd056e85b743b8e1de70a9b82b7d63c208437a26824d42e6ae3a9044f7d137909a089f6c04aa5e4143ee3a943f88e12c3e3a095d538a855dd4662d09505cb721363a4a085553c6929247096087d0f8e879943acae78d0abb8287c53b6080f4bc682e5d7fc20af555408767d44aa164ecbc6fc2543b3de78d84ae8287b4f1b15250a4282215802a0b96ddc6c30042ce215250bffb4a343c82094105c885e443a0e08a70bf38285c2f026e0b5946bca35131ae58d0a42822142e0a1505059382a9c3b4ef1150bd379637931a0aa70eb38a0842f7615ab04f5b0634164e0af53f277263612ba1d66c4c6c978d551a818d05538759dc31b55ad0593b0637092a08e6c0c6c759c2fca1e9505a6a5a342b5615db0403852544902171d23678ad632d1b0b4d0f8d87fa42e3a14950eed82eac3f760c0712408e763551b15250a42bfe94164df28ddf4c85d9b651b54af0f0b74a36100217ff6a4685c04290e09470fe38289d8a0208434646824d42e6abf44c646ed235bd321f46da46f3ce4168dd48d8bffa103417be17370f9b873bdbc1a0843323ebf835821a17e5248bb2c343aee614923be87a551e1a0c0105a6820643fd216a10b8e82ab4292a58d11d058776b1e1b1f1b2cd88526b6e1b1fff0446b12d32e1b0ac30fffa82e42f960c130585858ac116a84050f61822359da9cb0d8a9285ffc110a930d424a82e7b261b1d250bff85e5c2a92) (ReplayFast.packedGroup 6 0x1f670fffb47b42eeaef112e6094da4bb661c7d05b085a9c3dbabdbd1790a2314a7a1e47d853882b0c2bea1df505fa85fd4186e1e6f0eafb90f350fbf07d05638757d6479f07dd03e82004110214810ff3b96f340fb08010a9287ffda3da09e347deb5af4390208b7577caee331f7b08010a9287ffda3da09e30f808309d771a17750a637eef62fde1f3511f4b14f59e721f46d5dec74942ffe1691058387c9c10ce16670e738279c17ce08170f1ca56f37b7b15250fffb47b413c6a0b904e487f2c706680c4dadec74942c7295bd8ab3b96f63ffed1ed7cde85dd43ecdf9bd8a9287ffda3da084304f1abce5fd59c9bd8a928753415861fff68f68278dad7a15cd0ee685d743eba08dd0a6e82f0c295e1f4d05668270dee72af390f8f75af6100215250ea687ffda3da084304f1b14f43eca08e50a72820bc3cde0aef048082c05b67a8f3d0a4b8b08c290aff3d6e5e824d55d59dcbd8a9287ffda3da084304f1ada9450421f350bdd821ec2b561fab1bea82dac18361d8b05c59eaa454360c130b0982d8439220b530f05858ac1016165506088ebe41069ff3d8a9287ffda3da084304f1851bc3a6aaaacc79ec2bd5ae7aef11589275cf628de1d250fff87cd42a9220290a9abbc45abc1db3d8a9287ffc2f120c490ad282e94cb12149705a982bd43e6a0c13679c880a5c52a14930a9987fcc28de153505d0903b43e3a095d141087edc8b3e2bc30af4714f614e21525056187ffda3da09e34bee857d43bea0bf50bfa85cbc3abee43d591e823d4290a164d0ec585e2c1826091304098212c1666082b579c82c7c2a4a1fff68f68210c13c61f3575d6859dc2a6a34355b529fe94504215d922cf82fdb647b0997057aabce42a4a1fff68f68278c163ea9790a9287ffda3da084304f1bbc443e6a7ecf5bd285dd43d3de43d8a92875343ffed1ed04f185e24189215a504cb82bd43e6ae295679c8213c163e15350f4f85dd4189a1d8b05c585e2c1826161304898222c1096080b04158b52df98a082ccbeec54943a9a0ac30fffb47b413c6bedd0b3e879f412fa15af046685b355e721c9f62ee85e2410920c490b528569468321f9705a982bd43e6a0c13714a82e4c28e6232304a7826e43d720bc90aa8717762a4a1fff68f68278dfb5a1fff68f68eecde3ba17750bcf7c77614e215250fffb47b413c6229b0be5820ac182645ccdf6ec59c42a4a16c30fffb47b5c13a17e50e9aa6a75acba0b75057ab5a759e721d8505c285e143f0a16f10e9185edc112e1d2f06248521418021d2505a6b93742f761fbb1815856ac17561d650f8d85f6c16f61ddb0a3e8ad643d2a151d1f4279376169a90dd04d5876ac2b560bab40ae87c6c2fb6085b0eed875ec56b21e9542c2ad97321bb15250fffb47b413c6088d40aea6d74131effe1540487c6c11361e950ad582eac2a2aa95d0b1d874ec2e9e1f950618bd8b42c1acb14cdaec54943ffed1ed04f1b55743d2a1fdb051d82eac38d61d9b054da9a1456b2081922a282bdca1a2090f062285d3c3db2c4b52994755762a4a1fff68f68278c2a2a970d5b8685d3d52ba15ab0f8d999b352bb0b4d0b7587e6c16b615db0abda1614292a17310e8e87fe302bb0c0105a682dec3ef615ab0fd58576c2936083b18c28ad636cbb171d0a4a759771f3acf390600859c42a4a16c30fffb47b413c61d8505c285e142f6e095d2ad6af6b5501217db0fed830ec14761d2f04c7856ac1756086b0e3585dd413561f3b0bdd872ec17d60a9b1ec29e17c296a2b59040c82bdc121e50d1062287b642e9e5329044185b14e9921e43494887df429fabb3120018750418261ca10fb9851c42f121fa4c7cec59c42a4a16c30fffb47b41086d69d19b2b3ce43b0a1f850bdb8225c189214850a9282b0c3ffed1ed04f1876542fb61fdb051d856ac17561c6b04d5858ec2f761d9b0e9d82a6cbd5a098f534282bdc188a785f15ac82064121e1ea90f64943443db26df70ba785b14f3921fa53a6487dcc11e61cf306098584c2e2616730425858ac2e561f8b0fcabd8b42c1a65e5174b75a762a4a1fff68f68ca8c12ba0c49047a852142f6e99eccd4ec54943ffed1ed04218278c110ab89d679ca0a74112e506d424a874bb053b0c010e9282bd42a92cc9d1410a4e94ab59cc9d860085eec38f615ab0e3582dac2fb6146b05488724485e21694dc4ec7ffda3da3419644e85dd52139c89d8a9287ffda3da09e34a08a42763a5ecf38f04ec7cd58e3ad71d0a9287ffda3da084304f1b7a642a4a1fff68f68278c125eaa4ceb8ec54943ffed1ed04f1b34738e3b15250fffb47b413c6178906248569468320b530ba987d4c29a60c130b098244c2e261ff30be58522c2e160a4b0e95822d5ea3acd1d8bbaa09643a3df51d8a9287ffda3da09e34c8ea50456022c4090b4b824bddbea178ecc8ec54943ffed1ed04f1b44742d2ee53171f8744762a4a1fff68f68278d7c3a1c777298b10237c3b15250fffb47b413c6095d5788874bc125e153565a4758762ce215250b6187ffda3da09e304fa87fd4181a0a0d0e5185b1c39ce0a370f1b82cbc12de1d6f0b2f8797c2ebe1f5f0511b0074189216a50ad28d0642b2e0b530ba987d4c29a60c130b098244c2e260b4b0be582cac2916170b0525874ac116a081f7ff685c7d881282594898a5045c721c01dd6f6abfb42b2dffede8f68210c15ea17e50e9aaafb35fdb15250fffb47b4108609e3040f82bd577da09350e9aa6015c8b2171eddf6f47b41086c3ed0bf2aafb767da15ab0bdd8a085d009b3ede8f68210c2a7614bb0e7d9b6b387db15250fffb47b4108609e30b8fbb7b704b2de98d6f6c54943ffed1ed047a8521447d2081f0a9287ffda3da084304f1a67b5bd32171eccf6c54943ffed1ed04218278c10aa1d355616747b62a4a17ff0fffb35b41892ee197844b77a5dd5ae9090a9285ffdc1da1f057e768777c17be0be70bf387cdc2d5e14ef04af8737c15be17df7176b340439ea625f057187ffd549a1f755da878bb63a4a1565312f873d59a01fced8e92aa03569da))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d070ee3b1ab43e8dc723cc81a350c2d2209e75ade8729b364714870f93bd50b564715250fffac48c3f12084961918521c150e1f274c2170c8fba4699230b488741d3085dd23853883184160e511b0fb88534c2e261d2b0e63854943ffed1ed04f1a50442e8e1f357298a5453324789234c218771dec460b46c491c279dec461566d891c54943a4a17ff0fffb47b413c6abbd5b11831843a0e0c470b638771c3f8e1e3969467d88f320681fcdb11c5ffd4e86ba23054385b5c3c6e1f3746a1a470b744715250e9285ffc3ffed1ed04f1a640d2f8608270bf385abc2abe0adf0b0faa7f412ca0a657be1875dd6f860af545a285f94166a99031ebc8ff143b2a1d250bff87c74b95e152505a687ffda3da084304f1a640c1232fe0d0b4a854542c3a0aad0f36854942ffe1fff68f68278d32060b9f5448bd4343c9df7c38474a270b6f8717ff68e185e5b2f8716c36b0ebef0c294617c758fe7ef0fbb8608e979e1aaf0dd787e4c30b176af0f1a86d1c30593b1c0be78716714c81877c42e8ec8c30a9287ffda3da084304f1ac70bbb8716710a92874943ffed1ed04218278d320699c30b1ca170c3be2f1c30ba36170f3206a9fd0e33afb742c5d99c3cc81851dc3d0e17b757616270eaf6ea9fcf8e1e67b56387de9904637470f438688c2c8e1c5ffc150e80c2d0e1c5ffd3206cec30ebb879dc3d0e17b70abbabb0e154e81fce761c54942ffe1fff68f68278d092a0b9f0a9287ffda3da084304f1b5875558608556c046ab0e2a4a0b4d0b6187ffda3da084304f1a640d71861f35726188fa599861cdd056e85b743bcef44ce661c54943ffed1ed04218278ddb5ad342f261c749532061c670e57878e52fb9b8c38b38a640c3be217c70463b230ea23699ecc461c30042ffef289506182905de860826d061c5ffdbe8680c38b6b878dd46861f36efa1c5ffc2c3eef438a9287ffda3da084304f1858bd90220a1f6a2182fbb4e8715250b6185ffc3ffed1ed04f182c8c2e461f230f138285c17be23e9694674d0f32060bef0bb3aa00b46871d250fffb47b42a2e08f50f1c854943ffed1ed04f1aa9331a87d9437aa1c529c166e15250e9287ffda3da09e30f1cb52342eea0836eca1c5b0d2886e14305919f86c2a4a1fff68f68278df506d48cf0a1c5494169a16c30fffb47b4108609e365218737415ba16dd348db590ddbda089eeb21c287c3ffed1ed0e9a8767c2eea15250fffb47b4108609e34c81bd1339487c2430a9287ffda3da09e34c81a8cc550060beee121c21543a4a1e39398e854943ffed1ed04218278d3206edad0bbabeef3a887173576d66510e3a4a1e390a9287ffda3da09e3456685dd411cd98438600859c42a4a1d250fffa640c2f121f89062485a942b4a0ba51a0c82d4c2ea61f5304698534c1826161304898744c2e261cb30ec98242c3c2617f30e95b960c3c820b910bc88779c142e0981047882c9c3c721d670f9a82bd410e209eb0af5877ad43c215ab05d587eac2f7608070f3587dac3ef624811aeb923abcb070b4d0fffb47b543061f2d05cb9a46da30679d30a9287ffda3da09e34a088767ba3071577050fa640daa61a18385a6a640d950614ad042ba9a0c2eee8e83048f8257595598e838a9287ffda3da09e34c81b24c4153da6838fffb47b57506fa838bba87e7b750715250fffb47b413c694110fcf72a0e180215250e9282d343ffed1ed04f1aec0d8e06ef030a6482b243bae1e39057a87cd5e9069411041b7d20e2a4a1fff68f68210c13c61775042687e35b106b0b10beb7620e1002d1ed042a85f948d520b9546568255c2a2a4ca9041ab0ae43faa09110540821642b9217410e8c7bc0e3ffed1ed4c81a07f47bb615250fffb47b413c694110bf771c0f320615176d7e82a5b760715250fffb47b4108609e34c8195edd06061d170a8bbfce42d2eaf457bc8b2fc306070c0105a6bd40c29921cc90b2b8775c15ea1f3569d87d40f3206c9bd5c81854943ffed1ed04f1a640d46620beedc81c51ddfe7299038600854943a4a0b4d0bff87ffc2eca0ae50b728251c3a8e166704b387b5c3f9e0c2f0ab7875bc3ede08ef0e7787bbc13de1d815d0183124392e1e39043782bd5e405ba038e92878e42a4a1fff68f68278dd006bb8cf901c54942f1215a53f2f87cd42d2a17db041d830ec2b561fab043587fac100e0beb1240aaa043b1e8403043b825747b82b4ad484a6100e2a4a1fff68f68278d6022e8038bba859bb50070a710a928749415861fff68f6a07f42ee2168504c2856143f4e14d70be787cbc3d5eb5fd6cfe85e2418920ba50f8b82bd43c721f35714a880a43d1ed27d05db854bc2eeaef110a92875343ffed1ed04f19ada4bb660b610e7b82724c29e1cb30b598304c1226084b0539be504af0631f6dafec54943a4ad1ed0a42822142e0a1f1705dbadfa43d1dd9fd8fffb47b4fba2b1fcd4fec54943ffed1ed04f1a2b3363fb15250e9287ffda3da09e30f1ca2b3303fb1d4d507eb3bf4179a15c70f7388fa59379cefd8e92a5bf4158e14e7061baebf32dfb1d250ea6b6bf42f9a0c270ff3aebf63c72d6bced7ec20042a4a1fff427ea4bf589fa14810e9383125577992fd8400854943ffed1ed042187c042e0e2a530624854943a4a1fff68f68210c13c61e390f9ab3ce5f55abf44e27ec8fa5ad7984fd8400854943a4a1fff68f68210c13c61c81044385c9c122e26230624878e51be9a0fd845882bd447d21d4d57be82f342b8e1ee764de6bdf610020a710a9287ffda3daa87d0bc487e24109216a50ad282e95c8fae17d0b8087c0414c216610f3082584184e16010a8087cd44052e2957d568761da4fa16875cbe8a0848b3e098704e49853c39660ab306098584c10961c930e9982e845ca5b97d8fff97304bb66147d0a638261c3a7a088d30a7828d446c21cb2f0bec200414e21d4d533e82d24119217270f0087dc43e6a0b53714a8304c16ae0b930a39855442d71a67d8400829c5937a14810f48856443fce1f351014b8a542b4ea27d0e53b49f612ba7d1d7d849235b44fb) (ReplayFast.packedGroup 4 0x1fff68f6be18c11ea8a636731ad98c16be08574c21b650b9cc78a630573a610d64c5b663c531b998d3086fa62f331e640d14c60a5f540187fbbf4c71fff68f6be18c11ea8a636ca182e5dc4c58a638bffb58742abdb2638bff82b9d288617e6f131c7ffda3daf863047aa350d8e05bc638bffb47b4108699037c3187524390e08a70e6b828dc2a6e17370a5b8988d41fa15d6fc31c5ffdc0c61d490e438229c29ae1cd7051b854dc2e6e14b77b118575bc0c717ff7bd18551c3cce09d70be7820bc12de176f0a7785bbdec461faefbd1c5ffdd7460a8505238519c15ae0b2f43d1c22bc155e09af4c81aa00c145deba38a9285ffda3da81a30eef87f1c104e0be70bf387cdc2d5e095f0aaf8737db146179746d185694110a89c2c6d1c54943ffed1ed04f1a640d6246341958d195edd168a17ff4c818587c15ea0b350bf29245c76c61d94d8d1c54942ffe1fff68f68278d28220b9ec0d1f5875ed460b5d05e38579c3a6e14af0b6fbd88c183df6a3fd51829f42c4e0c170e5b856bc3dbef6230f0f7ea8fe5461ec70573858dc2e5e0a5f05afbd88c3fddf2a3ec51b128d05460897042b82c9c172ec702c151f528c188e08670e3385b5c395e1daf0e92878e53206d6bd0b177528f11460a27040ba610d1a85c4a38b38877c43c4e88a30f837628e2a4a1fff68f683124290ab122c451c30042a4a1d250fffb47b4108609e3559185694110afdad7b918290418c20b070f43858e52759f723cc81a6c8d8e46)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8a637e7182a14148e1467056ba1e8bf9c717ff0fffb47b5f0c617755e3182e7da6c6c4e3527182c1c2a8e16274eb16938f11c6b8e2e271c219c105e15af4eb16e38fa1c6c0e30a4387c9c13ae1cb754b16238e14fa08170b77a358ba1c71dc704f385dbc3dbea962e071f47b4108699037c31a298db6c6b76346b18799c5846a0fd0fd76dd8e3ffed1ed4c81be18c11ea8a63060b87e5d41fa1e1eedb1f47b4108699037c31a298c2d22767d507e8559ba6c79903453182d74178e15e70e9b852bc2dbea803060f6758f1ac6d1ed04218a255f0c58d63c531a958c188e16d70b97876bdd785a563cc81a298d52c61d070a438771c144ea80305a36a58f14c6e1630a53858dc166e0ab74c21b898bc2c7) (ReplayFast.packedGroup 0 0x2ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scIncC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 11 0 (by decide))⟩⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 4 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 14 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 84, 136, 145, 184, 206, 213, 214] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 214).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h72, h79, h84, h136, h145, h184, h206, h213, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b92 b103 b106 b107
