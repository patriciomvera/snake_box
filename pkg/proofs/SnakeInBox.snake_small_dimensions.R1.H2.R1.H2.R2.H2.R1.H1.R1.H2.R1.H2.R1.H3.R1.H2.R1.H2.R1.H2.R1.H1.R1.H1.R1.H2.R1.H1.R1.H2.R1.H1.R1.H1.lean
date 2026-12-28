import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 37935634358277) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 24740957888517)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 120900256599719085723467916) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48932092846101) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 121506840682651) (.fork (leaf 103914386186389) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884133) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 105015105904783) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 131404458746023)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 91882494582086001678942224) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 64324987412517) (leaf 64325255864341)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 65424633258023)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841255) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418967))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61029271330891)))) (.fork (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 132505178579145)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330785941) (leaf 134704470319253))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65427317907479))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 135804116164759) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 136903762043093) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 70925010329693) (leaf 70925010280529))))) (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 64328208785445)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 69826975031351) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 136905641238745)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023611969)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4292895) (leaf 4325663)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4227377)) (.fork (leaf 4292913) (.fork (leaf 4309297) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4538781) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506021) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4506031) (leaf 4407731))) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4555191))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061)))) (.fork (.fork (leaf 4538829) (leaf 4407763)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4506087) (leaf 4424169))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4407799) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 11677818926)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 13087703092) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 117659958689846) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32c89a54c7ffc2b5a2d5104d64a2a62ec62f290fff482a6175a08ed13944bca642523f91199449ca63ec616130fbe8a72266531dad0fff884a470121ead0b9587f4c2b9616ab1914484a63b5a15eb0ef5830cc2c661dcb04d58c8a663121fb49114c2eb43ac6302905b14d0a6186624298ab98212270532b4105414a0a663421e829814c5b0c15460c1c9fe4c7a643db12fc9866385b1c3a36089b061385f1c5ec123c9846d85b6c3a361e9b0ee38249c5bc129c98b0182a0a63930b8d04bb487263ade3ec984e1878c46d930b6304fc8eb26178e2ac98b8d831ea65931ddd0fb648b2615e209a50bb187b14138a24509c64c570c3f2528c984d2854943a4a32509fa4c7b143ec92f4986198782a6e930af104d285d8c2c8a1e450fb248d2615e209a50bb18e5243ffd254985d487db2729320490596858b4145a0909050987b1410921d7d0b2c8fa043b521fd09e24c58b412112c498ee687e4a689316330bd9491263b5a176305de85ef42f6920498578826942ec61fff0f5682b342d9a0a130484874942ffa1dd90b6488e042dd215b098c4c2ff43ed9218984d2876b42ec61fff0f5682b34142617fd0e9287764470209530eae8748a711317630fb187ffc2f9a0a2d050982c4c3a263b098f9187d4a56130c010fb0855842a813d09854d854ea5a1317070ec388e424a13171b065d4e426781216c69484c7a8c10061f529084c7ffc3f9a163e9704c242412e60a2d0e9985fac142532098fe9876ca44130ab104c04f0261136093a9604c260c7a821e829204c276c2a91380984d285d8c3ffe0cd305698284a5fe31f6305b18ec4459820a8295f8c29346aa133f18ed685ffc1696086b046a82d54123a0a3c94f8c2004134a1dad0bff87ffc3fca08150f738579c2dae09d70b878747c3ebe0adf0b6f8577c17be17df1758859dc1852277198d8889c276e3154b0ba587f4c12660c730fd98dec26ae30c0115408291c3d361f610ab085a6c2a812e718a8d8746c1335267184d2875c43ee215850ed8489c63ffe0b550aa582d2c48e31fd30b19831cc13d608ab1fd8c56b4476209ac9bd8c2bc43ee217710ec487d24121123b1857885d8c3ffe162d05168e6c612121ecd05094c6c6134a1763195887ffa5d6309a50bb187ffc696230b11958c334c15a60a131c58827aa6963211106398e2c63fa6154b05aa4c2c618020bad0fff8798468620b550aa582d2c2e961fd30b19824cc13d608ab0b75856b4135a0b610670855042d9e169b1ac887a6c187e0a471e18c2cf42c7a0c1c9a18c7ffc19c216cf05aa8552c1696174b0fe9858cc126609eb045585bac4ba215ad04d6859347aa125d1860087ffc16c20ce10aa085b3c16aa151b0f8d85a6c2a960b4b0ba58746c11361e9b0fe9858cc12661dc70b138291c13d608ab0b758c4045ec215ad04d68f5466b220c3e96a8c28b464a135518b4d8ec042a361f1b0e8d8226c3b8e162717b04d9463a3608da9328c7ffc185a082d1928c2bc42ec61fff0b6682b3448a309090509825cc3a6617ea9028c7a2444213f9185668284a5f231d5b0fad8746c3d360c2704138bd8247231f630fff874b46d41359184d285d8c108a3411061e8318c7d231f131748c294c142536918f89827324d231fd30b154ea4617260c249548c54a42b4932918e8d8331a45231fff0fe68dc444f0209ac9248c331c2d8e1d1b044d85e1c184e17c71f104dc463ffe1fcd0ada4ec462a361f1b0b4d8746c11361e9b0ee38589c148e3e209488c24243c5a0a129088c2bc4134a1fff0fe4820a412113a118b998552c67c1321185168284a442317b10b444f04614261fd304f54d046134a0845061e8755414c620118ba5824cc2dd52fe185d682b7414a927e18f5285f9277c309b90ad24af862c6608aa99f0c2d543aaa0c3d0b304b786175a2ce10fb149786151a20e09cf0c746c184d29e18ad282f24161a08e50bba87e4a6dc315a50b52824b417912ae185d682d8c3ac616c310e04b38616c61d630f918328c3a2608c3060e483862b4a09b91cb04bd86175a1f6305b18758c198616c311b0c83043a253d618fb18330c3b2609f492b0cb8843ec539618ad287ffc3cc22e6105e98b2825cc31f630fff8d1842f0e08470e8d8226c3b8e162715d04d1863ec61fff11508b68415060cc70b638746c11360c270be38ae862d1a158d0eaf88884187d2da186008bc843b8e1fff16508c686175a0b630eb185b0c458136a1857a87bd413260bcc9550c7d9465431525048448a863ffe30a11650c5634187d34a18b448550415b6089b0f8d4c28618023d210ee38bc863a36151b1390c2d842a813b218b788569414521e290b444f486175a1fff05b18758c3d3a0c1d065185a343abd3e219f6087d8a5c430cc70b638746c11360c270be38888616c61d6306618c70268431f630bc38211c3a36089b06638771c2c4e0a8305b18758c198636c099e0c7d8c198e16c70e8d8226c2f0e0c270be38f30263831f230e894870619460c1c9f60c758c4d8236c18aa98744a4d830bad05b18758c118622c1866e8307279830b631660c930469831e930e8949306175a0b630eb187a7441831723060e4fd062b5a2f418b66824226e83082d050949d063dba0c1c9da0c7f4c2e552b41867e8307266830c33056548d06172209089ea0c2eb43ec608fd057e8c20272830af104d285d8c3ffe0a7515c08552c16961fd30b19831cc2b9609eb045582ed4172215b50484828b410520a13056987b342b5927818b9587f4c2b952b818fff829d416a9238184d28589415d21dd89ac0c2eb43ec60c030501830743efa1d129f40c2694198a15a90b2c49a0618060c1c9d40c32442d112a8185d685cf43c7a0c1c9e40c2eb43ec609830f41833f42dfa3081860e8820610061d129f80c3004175a1e6904b48e00276031e9b05234ac062c6616729980c56943ec60a25045282f643a261dfd0b7e82a0a620315a50fb18274c3ba61d129b00c5bc42b4a1f630be287f1411ca16890e8983144140615389c00c30742a820a471000c7a6c2d35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010f3089c8276ab1fd30b19857cc13563d559aaa87db25aab158d0fff4d556107a289492aaced14620139558ee38589c148e2ff090aac5e1c108e1d1b044d8771c2c4e20a4952ac7a7418393255848c832942a713c559b6285eca58ab0b21064c4d156150e24558e8d8771a70ab0909142ac56442e623144902ac2694442a1db705c287d3a4f2b092d05018ec22572b16ab0fe987eaa472b0bb3061982e2a5b2b0cc50fcc4d656164a1f6492cac300417821dc118cac56943ffe1d2d04e182d8c178e171b063d85c1c3b0e1df91eb0827d43b8a0bcc9c4aca6942be528958fd482a62612b0bc90b4448256159a2fc504844bc563b5a1fa90ebc8787415312b15840082bc417a21dd104c085cc4121125158ed68c694153129158fff8c7243e7d21158fff8569c171a1e969b0acd5943a252615856685a4a742b3fe504d24a8562e4a0ca51a0a48856134a1d850fc287eda682b16890bdc824c413f128158400876b42e5235e49ff2c21143f0a16f69bf2c76b419320b190a8e829a267cb08310fb848f96134a09430b6285a4a6bcb08010ed682ca416321ef698f2c5bc42b4a1e310bf2833c43b8a22109d72c746c140d2ae58e898307445cb32050b134f396584a1f349672c746c2a3534e5844d87c1a49cb0c010ad287d8c19421f211d12858e4140615990fe28744a56cb1d610aa04cd96184a17e491b2c7a6c124d3d658f12824225acb15990f1c4d5962d1209270f4d85b6a52cb0a8318b2c5bf43a2521658ffe87ed27ccb15a50fb185e1c3f0e08470e8d85c6c113608bb04dd8589c6f521d1305018a61260cb0bad0a8d87c6c2d361d1b044d87a6c198e162705238c40470512da58edd879ec177208849cd2c5c6c12f529a58fe9831ca634b25250fee87db27d4b09a50ebe8271418b126a58fff8553c171a09b69952c7ffc3afe0b8d0ebb4b2963ffe0c3f05c6859da714b0c010410830843bf120a58fb182d8c3ac60ac318e049c96738a09ae9d92cb8943ec52b2585018744a664b0c010b78833443da20b09168449496424a1dac9c92c77342d1129258af98249478212125854c8597416312e258aa98754c1a1926258ef58e022744b0c010f90832842a7122258fb483362784b1d1b0bc34b096130634258b0385c6c158d38259a24822aa504b39e10ee34c0962e5609ac9012c7f4c3b66177097e2c2c94142537c584c085f4c14661fd30b1985cac3bd6380912d44d7162f9e15a904774e716185e15a90b774c7162de215a50f64827242fc936c595f0856b24d8b159d0f7c4eb16175a1f630b618330c61013cc58b7885694149209490bf24e3163ec60b630eb18c6841986155304238744c768b089b0b134ad163ec61d530aa9822327a8b16f10ad2874c41a121649062489f82628b0af1063987dcc68d209089b22c26942fa60a330fe9858cc10963c458ef588412588b1619055183212488b0c01049c85a843c71304584d2833142b520b191bc2c57cc3be61fd3061987a2c17163d858edc875e25b0b1f651ac2c7f4c1095258584c08e6163fa617d294c2c2a941271318585b18758c19862e8584518744a6d0b0a03040187862750b0c270b138746c11361dc70423888a2690b1567049c858e4180609189842c269415d2162515824bc16175a0b59046c856743ed12b0584d2833142b520b191682c57cc17e61fd30b19827ac149621059c0487d927c0b0b8b0619877ca6c0b17ff052b85af42e6d2a0598808260a640b089b042348816141e16a305474b01619c2082e9a02c2f3c480b0ce105bb4e01619c21ece9402c5bc43ec61d450ba2887225ff30ce104fb4dfe619c20a6693fcc338414ad3bf98600833843f9e0a2f1aa8879842a8135f98b17833842ded39f984e182d8a53f308010578826943b5a17630fff85f4c166609b3063987dcc13e6170b0ae585aac2f56176b04f58786c72721f2b0555830cc3a6615730f0582b2c3ad6081b0b258e2e4477209090f62821247f720a130516874942ffa09530fb287ed43bb2155d059085fe43eda17e904c0855f465b13fb98ed6875f42cb21d350b49825e4113a174291dcc2004134a1dad0bb187ffc2c5a15251a348b2e4142609c50ebe859643a6a1ec1044e826043a4228a8965cc76b42ffa2d3904a94e2e615e21dad0bb187ffc159a16cd146488ec4142609090bfe8254c68d22d398fda87764101a3c689c9cc2bc42ec61fff12d4890e43f9a1ead056685b3451920a13048485ff412a61df51a34490e610020af104d285d8c3ffe2f5910c4858b4145a23b104848284c45921d7d196c826042dd21d8d0bd087654503217210619826c4189609850b1287d9265b308010ed4859641a160b0b0499874cc16e609cb042485b043a692f598578826942ec61fff10cc854943b4a16250e928a32412121523050987ab43afa30590e9a854d4156a1eb5192c4a96618660bb2992cc20043b5a0955058a85c543eda098105f485d7260b308010ed685b2c3d9609cb0b19824cc3a661ef305b98286c161608490b49859643e3a09791b0c4866610020af104d2876b42ec61fff1cb4824242d9a1ec50f56828b414261d7d1ef48a06418660c4b0fb2898642d961ecb04e5858cc12661d330f7982dcc14360b0b042485a4c2cb21f1d063c8d86615820c68930cc20043b5a1d350a9a82c542e2a1eb50fb68260417d21dd8940cc7acc2ae61e0b05658206c109216590e9a85a4c138209790fe84f7a6134a30e90424855cc3ae60b730bb9830cc2c6609330e998312c16d60d0b0f658586c3eca16590e9a85a4c170a0c9d0ba14c3a6134a1dad0ab8857443ba21f650625830cc2de61e0b040d859642d261f1d06344e5a63b5a17630fff858b468d21ead05668284c2ffa09530eec87ed478d3080505ae8748a68d31fff0b1685b2270d3080b0b858ff2260d308010ed087e8413012fa986388aea26f5315a50b7e87f1411b12ba98ad28268c114a0a850bf285714177125a98fff826b42c5a34a898d4c7d8c2f0e08471a108746c11361dc70b138758c16c61f231a604b2a63fba) (ReplayFast.packedGroup 6 0x1d9890c1c30042de215a50fb1857142cd237030b8d82cec19760cd90bac820443e8a1d99060183064150639090b4c4dc0e175a1e3b056385a642dba0a829181c25d42d223ce49681cd394164d35039fba830724a0715cd1c644e40e3b5a1f710ed987ecc10e61fd30499874cc2d56174b0f7587db42bba08d50aae8318a48070a470f4d85a6c7d693003843d8800e3a363ffd8a8d8fad25ffb1efd0f3a8260a4ffb1dad0bb1876f42f7a093491fec2bc43ffe1fcd0b168a0f44ce139fd8bc68c6a253fb0af10fb885dc42ba20b4904844dbf64a120ac6937ec2004567a31bd0bb84cbf63b5a17630ec182e0c10c534fd98fa87ffa49fb1d8904184e3f62fea1db0947ec2c5419a930fd866382b1c2d8e1d1b0b8d8226c3b760c7b0be3827e412c60aa30bdc4d5f612661fb292becc9f41839397d90be8a5f611aa35bd066a485f63ffe154b05a587f4c2c660c730455884f264fb178704238746c11360cc70b138c4042d05287d8f3d87a1260fb1dad0fff87db42d5609ab0fe9858cc2ce60a751c9e48ef63b5a1edf0fef87db26b7b08010fb885dc42d8231bd8e9082602437b2cbd0fff4faf6175a0cc705638746c2e361787063d8307416d23f74965ec59d4567a303d0aa582d2c2e961fd30b19824cc18e608ab0fd9884f2567b17d3051988cf63fa616330b398e4f26a7b16910f7e83362727b1fff0ed985cac427b3bcd0ad64f8f61802151b0e9d87aec2a82159912224c8f62de215a50b14824a42d11343d8600855045ce209e0941ec57441211303d840087ffc2cea23b497eec56943f360a5b0e8d82a6c184e1efb18764f7761692177096eec5ce43e721e2e92eec2f0416b139dd86008266c563a20ec90eec30042de215a505d687d8c167a0c1d0bc387e1c108e0c470e8d85c6c11360a9b04cd87e6c11760cfb050382d1c198e0a3b04dd825ec194e173b04038589c3f7609e1048c82f042f8215c11bce87f142b8a17c519768744c1772168905818228c745a15c90fa94c176175a09bd060e8f0943a8d379d8b78856647b3a168906288b47412713d9d8b78856943ec6094904128744c6d0a09390b2885a0c3daa17350afe4ea7619620980954ec80746639329d8edd879ec17720c84964ec211c768a351c924ec5bc42b4a17c50b44831442c7215390f2c82564160632ec958ec570413c1331d84d287ce42b522524968ec2c0c2aa1351d8b78856943ec617870fc38211c3a36171b044d833ec1376173b0bf28d8042b3216390f1c831441406168904128744a403b15f30bf987f4c126617d3063987ecc765933ed9976876643eb13ded84d287ffc158a16cd04888212253db1fff0b16856443d5a15d50eda4dbb62d121d130f91824b43ea532ed8b78856942aa20c510b4485f142fca17d905ac4c3b6620217e49076c3004133608bb04f082f0419b13b6d861d879ec3c321e8491b6c76b42ec61fff0b3a8a9b460da16e31e968318c14c6155d0fa18235474db2cd50eb54a9b63b5a306d063b8f4b418c60a630eae85574735a08d49836c2bc42ec61fff1ad68ccb4129a154d041b82ab4475b172b1f7a8b6b63fa616aa9ad6c2bc42c123a4c9cd6c5d2c3e9609330e9987ecc3fe61f7104bc82262755b09a5044a894b42f520899054c857a418ca38ad8edc855e2515b08eb0f7587f4c3a6617d30639821cc765b1f71158a85dc2665b1fff0b3a8a7327a5b16eb049985d2c5259252d840085b041129292d8fff829d44fe9212d84d283114108a1db69b16c7fcc3a661f4a9d16c30042b4a0a850b4285c9419421e189a16c552c2e961fd30499826cc3f661db10bb84bf362b4a1dc50498877e2779b37b104d64af363ffe08eb16fa82baa7b9b0c2316e6c7ffc3f9a085506064e7363f9a0c0c94e6c87346f6a27f490e6c26943b5a1fff0622821142f0a2e4d0ad6826b42d9a0acd15a6823542aba274d127a87f4c2ad608eb0fa187e8a4e9b159706708315a569b17630aa58752c2e961fd30619824cc13d61d6b0b758284c3e863ff49726c22ac2c660b4b13fa4e93610020af10ed687ffc11020c810ef087f844b1a09ad0b95822ac3fa616330b5582d2c15d625b50fb68577411aa155d1dfa8318a4b1b1dad0bb187ffc691a15dd0bee8fc325d1b151b0f8d85a6c3a36089b0f4d8331c2c4e0a471e404d2363b5a17630fff8bfd45a1a25b51f86c7db42d5609ab0fe9858cc2e561deb0ad68f436159a32109686c76b42ec61fff0aa58752c1696174b0fe9830cc2c6609330b55827ac159608ab0b7587db42b5a0b150566824d414261d1d1ffac294c3f452ff593fa8efd46f6927f58aca8235277eb09a50622821142b4e3df586708319a5beb1fd30b19822ac2b5a09ad18fac5b34159a24f49f7ac20043b5a172b045587f4c2c6617d305a58eed279eb17630bff8314c3ff924f5857885d8c3ffe0c7304f58a4427eeb1dc30efc4bdd67f6a1ffe9bbac2e5411a927758bb187ffc2d5609ab0fe9858cc2e561deb133a495d62ec61fff0aa582d2c3fa6163304f5822ac4ceb15ad04d682b346e8132758400876b43ffe0815060a8757c16aa0b4b0b19822ac7f6b15ad1328826b26f6b17631b1a87ffa776b25b50fb685774476b08d5066a87e542e2a098092dac2c542fba0cd494dac2c54726931b59d9085f92436b36b5046a4fad6180209611eea4dad640220c62935ac309c124e1d1b0f4d8756c2db63b2106784d2d6134a09ef062287eda516b163305a54c2d615e217630fff85aac13561fd30b1985cac2ce61deb1e9ac56b4135a16cd05668a442726b09a50bb187ffc2da617dd066a8d8d62a960b4b0ba587f4c2c66093304f5822ac2dd615ad04d68318c159a2e90901ac76342b1a16f697eac546c3e36169b0e8d8226c3d360cc71caa4f7562ec2154096eac55046bab17c112ca4975618ea1ffe9ceac91543cf529d596ca8269263ab0c010ee085f0413e92ed5857885bc43ffe0ccd0b668552412121d490b444b35618661d4a9a6ac76b413d63b550ef54a3562c4e089b0f8d8dd527eab0c0104708ad926eab))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39eb0ac68a7aa73d72ca90ed64a7ae3b5a3be30f8e8298a7dd709a50fff859d450963ceb042287e146896165e9e75c26943ffe2f6b0b69830f43eca3be305258a2d44b692f6b8ed68597c689627cb044f85e34635223c915708771c178e1d1b0b8d87aec3b761e7b0613831ec60d617d30a9987f4c3a66154b0ed58a1ac4b96386b949687db250d72c8b0ed64c1ae10021dad1e1582f74107a1f6d0b5587aac3fa60c330b59876cc2be6160b0ec5855ac2b661f0b0fc587dac2ee21f7105a18788c166209d1169582c643af20ce90a90855bc10621db104e187d0417f20ae90bcc85ee43b5e092f1b00827e25a5708010ad28746415820a0504c0820c42bde1e210fdc85a8c3db20bb90ed785c9415093c2b8ed68b52c3fa616ab12e587db4607a15951b45877a42bd2342c93e5c76b44716254b16a587f4c2d5624cb0fb68972e162a0cd50ea585d2c3e960c330499874cc3d660b8b0fd987fcc5e2a1f71054c821a4106124cb84008c0f4172a174b0fa58da2c12661d330ef487ecc3fe609810fb882b0415312d4b8ed98552c52f9254b8400876b417ba083d0fb685aac3fa61db30aa585dc43ee20ab104c085b04132a0b549a25ce12c18ed244b8f8e82a627097164d13c54a12e3ffe0a8d0ac6876342cbe0c7713c5cd5446ea93b8b8bc887ed257172ef30ed64ce2e6c162b0891c5c76b42fa615330fe9874cc2a961dab18c5cba2c3eda083d147e4ba2e17ba37749b45c32646c5a08d49d45cb42c6e661e831e408f22e504a38c49645c20f417ba1f6c9245c5ba41301388b8558822c444e5308b8b4485a943a253f0b8a8d87c6c3a36089b06638589c5811330b8fff831d43f9a0aac9685c802c3ec5350b857e8db024a171d9d0fb44e42e15c21da69485c58b41559310b8ec78293c472628149705c8e5416f1360b85d68546c2d3629130e8d87a6c198e1dc7052387a0c16c61d63066e8a9524017178704238746c11360cc70ee38589c67e71e8304c182d8c3ac61e931b60497ce175a1f6305b18758c3d860ac311b04bbce18ba165d050249bce10021f710bb882f44753922f3840083264153209e90bd48260271e7160b0f0587f4c186617d3063982ecc765927738fb187ffc3a5a37330f418260c718a1dc705e38746c2e361787061385c1c3b0e2c091d6285bd43b260bcc9939c56742ed12273941e8260278e70a771d96875ba68e70a470f4d85a6c56112873845885dc260e724550a8d481ce185a160c9fd9c3004175a1f630fff874b43a26152d0b018764c3efa0cdd0b6e82b7463aa15410bb4822845f9a088d05dc82dd42d0a3d450b7a48ace2c4e089b0f8d8ac22696717e504fc87c942f7128b386638746c11b6323c9f99c2ba413b12f339b2885a226e6733c117e48924464f92b3395f88ac2266672633066748cce3b5a09eb0ef587f4c2c6615f304d58894c19320a9904b387ba44a91263384738dd2444a616330525488ce69a639d31619c2ea415313433840082bc43b5a17630ef085f8412ce2f53064c82a643dd20ba90fb685aac3fa6160b04758e54a4ba715d111044e74e3b5a17630af985fcc3fa609330b55827ac2dd60a1305318318c3c860c230fb64d34e2ec60a1304f587f4c2ad608eb1fa9c7d0c14c52f538bb1857cc3be617f30fe9830cc126609eb0f0585bac14263953862c8a54e2e260a6298a9c2a64175208010ed682a6419321da90f7485ba457252253851982fcc13560a9905d48f64a70a70b111f524a14e10020c0104d4876a42bf209810a98828842a812b93940987db267270a030f1c48e4e5a0a09a49ec9c76b470261f6c9ac9c5f6c10f617690efc4a64e145a095298c9ca354620121938fb68284c5d2709ab0b19877aa4d271dad0b958d78c115532939fa482422452715d90ff44f24e2f5227e30fb64d24e113a08690faa8a24e164209809849c242415921f649f89c765411a92f138ed487844762527138a8d8dd5276270a99042c8cc4e5e921df29189c5f947a270cfb1689cb3946ea93513853a826b24a2717e51c89c746c19f529138a8d85a6c3a361e9b06638291c550209829d09c76b42be617f30fe9824cc2d5616eb197e87db270273fe304004a04e3b5609810e99854ca7fc70a99064c876a44fc71de904c04ef8e3b5a1e9f0fcf8dd2410960a4b1af1c7f4c2c6616ab05f982bac43c71f6d064c8bb8e3aba0c629b71c2bc43b5a17630fff825342a9a0bbf0b3f85ab43eda38e396d685caa51c7257d05d64c38e180216f10aa882a441142309493b1c200413021da9056082abc135e39030ad74d58e768225638bb1827ac3c36095305094858e2c660a329f31c26942b9e1f850abb4998e68520bb29d31c2bc42ec615450fcc824ba78c71ffb06038746c15360cc70f138a81260c708a50e894818e742a212d0b174be8e175a1f6304218290c13f12ba38b34877e2674709d10fb848e8e3daa1f349ed1c2eb411b20cd90ecc82da44d0129a39580826aa63471771190485e2a7d470c010b48825d413060ac70b638271c2e36089b0f4d832ec2b36165b1a9e855443ad21f2104f04bc8e11b236fd04c149c8e2d56233d04d54ac8e16d217589991c3004175a1615048a8557c3dfa23029c91c5bc43ec6169104ba8260c198e0ac70e8d85c6c11b61607191e85d34119a08b49a11c3184130124238aa88271c3d36165a9811c766416b12023946a8744a7f870a750fff4bf0e18020bad0b0a824543e692bc3860085bc43ec637551a1e85f04196a1f350ba687b52638709cd0ad64870e3b5a17630fff82984567a3ac39cbe82ecc2f661fb30439830cc2c6609330e99875ac1156174b0f75856b419aa0a630f8985c743e85334384ba85a4411693d438b48823625a87314318804d50e11b231011cf0822ea528730030f7c4c50e2c4e089b0f8d8fad25c8717590fec85f924c87169b1faa4e90e17620a849521c7d8c2a361f1b0e8d8226c198e1627104082a0a5087171b058d8fad240873ffd0e8d8331c175a163b045d85a64183216dd1f5a87a0c3e361e51044d82d642e76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c8f063987f4c3b66160b13c7c26e46eb6080104d2856946eaa17770fc287dc415821f4105e8821647d1f08ef1f8d82aba6d1f080104d282114187a0cd50f6082a62791f15a5168787f4c3b66152b04dc8dd6c5e1e37550bbb4bc3e15e209a50fff87e143ee215d104848273452152d0f8578826942b4a1fff0559826cc2e1615cb0bb5826e46eb63ff70f78858b4155a09ad0ab28dd542eee317b05d9830cc3a5609cc9ffbc2bc412123cf705da82654157e3fb704d287ffc2da60845061e856b45e260ccd055787bf42d2209831e3182b1c3daa171b0b03822d279ef09a50fff85e4458ee1fcd04da82afc7aee337705918bedc15fe0845061e886d266ef09a50b128fcca7aef080104d287ffc3f4a16650ab285cb47e6637550bbb8574447fa342d05d982d5418660cc112144b1de134a1fff0ada826b4132a16d3055f8fede15fe2fb78bc68c76a6f6f3bb70ade8d75a776f33971aeb4aede6a6e286b175b896dc18e631b71a1b496de666e24b704f58c6de2e2a1fd30aa5833525d6f1dad0b95822ac3fa616330be982d2c796f303d066a82c543ed924b784008ccdc13d61deb0fe9858cc2be61e4b0aa5828cc526e0980999bc2bc42ec61fff1c048f4d26a6f09ab185a858cc4c4929378400826943b5a0cd5046a87e5416420c990f8c85594113a1f6d185a82252686f08010ed6831cc2ce61fd30b19857cc2a960a3304d58260450d60cd5046a87e541642347a9aebc200464ae2f7b1c6b8db5c76ae0c73156b859ca6daf080104f5877ac55af1fd30b198552c146609ab04c08a1ac7e2538d792ab8ed5c13d61deb0fe9858cc2a9609ab19ab4ed5e3ffe38091fd84cd5e50d62d571eabc7c5419a92d578ed68a1ac70d525578ed6831cc2ce61fd30b198552c1356286b066a8a4b43e2a1f6c992bc20043b5a172b045587f4c2c6617d30b5582d2c50d60cd5046a8a4b43b2a3b978fb687c54130133978400826943b5a17630ede82ef42f7a08130e8b854dc2b3e1fbf0fd6829b415c609e304ba854fc4cce0a010b8a8a59c15fe2d170f95822ac18661633056585ecc4ffa2b178fa08e12c2eee1f850fb84b45e10020af104d287ffc55ce08c10fa082444709617770fc287dc43b660bb30fd987f4c186609330639827cc3d16178b0ae585dac17161d6b0bf985d2c12120b43058c82d542c5a099504d6891243c461fa50b3282e44169217790ff4856e42c092ae78fff8f9ec19960acb0fe9830cc13660c730ae582ecc6ece0aad11fe8fdea6ecf0af104d287ffc2d9a09090b168e12c135a24490bbb8559453f9296784d282114187a2d7b066a8ac1c7cf526678400826943ffe21a7057f85b4c108a0c3d1dd38260450cf1d95046a8da2c2a9609210fe98572c17693ba7857887ffc2fa60a330fe9858cc2e5616731cd3c56b4534f09ad0b668f122434f08010578826943ffe0ba319a38949c130217d30419828cc3fa60c330b19876cc1996172b0ee5859cc2a6a16cd0484858b4709609ad122485ddc2aca3ddc9293c2004134a1d951a638e09c6b8e0c7305398e12c3fa60c330bbb876cc3b961f850bb88909e3c420bb49c13c2004134a1fff0a9a856b419960acb0ab287f4c186615cb05d982ed43c4220fa9ae3c2bc4134a1fff0b66824242c5a15911c25826b42b6a17770fd285f2c2e6216c90499833ca698f0af10fff85cac3e561fd30619831cc2b960acb05da854d42b222f4099a3c200415e23ffb0eca8b11c2e5608ab0fe9858cc18e615cb0bd982ed42b221e2104848262470961d710bbb4b11e15e21fff12c38ae1c186a178905aa824242a96162d0fe98572c2b692b87857887ffc155a330b0b168921c121125878400826943ffe0c73053987f4c18661db30aa58772c16aa0bb5061a878842b5a1565107d4921e15e209a50fff85e24171209890588856b43f4a156519834ac1e66821d4a9983c2004709617770fb8876cc17661fb30fe9830cc12661e8b0bc58572c2ed616f305c5875ac2fe60bb50f1182d0c12421e211bf2878143b720b789ffdc200415e21fff04c085f4c10660a330fe9830cc2c661db30b95856cc3b961673157d858b43f9a090904c4899c47ef52afb8578826943ffe0aad04d6891242f121565048482d2441f717711fbdce12c2eed2f7b857885d8c3ffe094d0aa682ab266f71ec10b1982d2c19a92d7b84008230419820a991b168335262f729fd11fe891227cf7171513fe4b9ee16f20a689b3dc2bc42ec61fff04a685534177e0aad1c718a1aa68f71f6d044e87c6270f70af104d2856942ec61e090522859143c8a09450aa282b9c3eae0cd70b078247c153e1e9f04cf87e7c10be1df10bf885b8c3bc6221b04ea8acec108a1f850b2f831dc17a638bb84ba8c2ea51771e5d04914c2ee77c220bb9bad8dd527e77164d18ed4bcee2fa61fd30a9585cac63852b3b8ad28fd6c69b6165f05e9826e42ffe286b041e85aac3b561fd30e99876cc2c160c6b0a9982df412ea36db04008569463b6164d0bc6831dc113e17710fb882ac413a20981056082f4474c6156f0f7e8571413860983187e8faf263b73733168587a0c79162c089b6dc7ffc151a168d044f8dccc5a162ae114128b02269b709a50fff85b4c73d61f651ac285aaa7eb7311b15ad8ed6a6eb7169b1d808fc2a76b71655172d4ad6e134a1fff0b6987d9410960a4b0fe9858cc2d560bf305758a7ac4a292e5b8ad28597c17a61fff053a8d16a64b717710fb885484158209809a2dcef8468961e71194d89e6c3fa617d3138d8f66c1931279b8ed98792c2a961f711296833527b371dad16a587f4c156608cb0ae585aac2daa1f6d04ae87ba43bd20b5d0bc882ed2653715a5168d87f4c2fa6271b054c8d5541752156f04978fc6e2b8a1efd1c918fa8a4e3717f30ff9824cc3a661fb30fa58a5f25a371dad0af98552c72370a99044e83352623715a50fff82a3464360c770ac68597c17a6278a990dc76343ffd221b84d2856943ffe171f04dc8fbac11a60bd30b2f821143eca084b052587f4c2c6616ab05f982bac4a2a) (ReplayFast.packedGroup 6 0x4520b230c2bc4134a17ff0fff831cc2b961e6b0484858b450aa1525046488592df4326fd05aa53e863d12178d3dd082cfc12ea31dabdd0c2bc43ffe09d50b66856b4115616330bd987dc42b126d00b6d0c269419ee65a104229da82cb434ea13b509e68610020c3d05318e84c11d616eb0fe9824cc2fa6174b1b47826029d4356a13b50ce12c3bfd56a18400830f414c63a13064c85bac164209332950c5d2c11a962a184ba882ea854309a50ad287ffc2da61fa50b32855943bfe09b904008dafc13aa3ebf24409a88414420a012d80826fcf442161f0b518300415e2178d18d48d544445215410ee382f1c3a36171b0e9d876ec3cf60cbb229087f4c18e63854a290c56942d661db30ec587dc42ee20831059887ee43af20bb904d489c94150a0891047285c9460457a2186588c68cba016a21840082bc42de215a50fff95704130217d30419828cc3fa60c330b1985acc3b661d8b0b95878ac2ce61f710bb88242413a208310ea48f37c3e921fb90ebc826fc155a27250bc68c6a455c20ccd11e482f1c647a16890b8d85f1419222408aae0c75042e2a724106669cd043fa61db30aa587dc42ee20b5504e882f44166216ef04e191b04132a09bea360c30042de215a505d685e344ac231a915708d54447921dc705e385504647a1d1b0b8d8776c3a761ebb0fa38309c18f609fb0b839d90413ea16890b4a87e4411da099d05ce8db8415061df90b018239449c97341857885bc4175a0c730b15824243a923cdf04df85e3463522ae111e482f1c2d12171b063d827ec2e0e7641125f85bbc138609312d205d906175a09d105e885bbc13865a4197e6827d4173a1694b920c2bc4d08209bf3a2087f4cb8830c730b158f37c121174418fff876cc2a96172b0bb88ab7c16a96841840087ffc2f1a256118d48ab8447921dc70be38746c11360a8705c385bec647a75810fe9876cc2a960ccb0b9587dc416aa0aad0fa082ad43c697581840082bc42de215a50fb187ffc3a5a17d30639824243a92162d0b4482ab43e5608ab0619858cc159617b305a587dc42ee23b2d05aa87d0416621f310b7787a543a6a161f0ee2859f42d4617e505418223416a6152ca440c2bc43ffe1ef10f4485b34ae02297f0488857444cc61f70ab80c200414420a0125805ec063ba224bead80c94fc15622024a580c76546bfe1fd3129f826fc2f1a6d00ae80c32c42c096d01860085bc44ac231a915708d54447921dc705e385f1c2a821689191e8746c2e36089b0e9d876ec19760c7b0b838761c2df617c10fb187ffc3a5a40010fb8892fc176616ef06198270c2a62157304fa82124179a1611058885e4c7ac209af1ed182a0a800315a50fb187ffc3a5a09d10ee885bbc138609f505e685e4c696535ff840087ffc3b6615f30aa585cac3ee2177105aa82ab4661609d10ee882cc42a420cb10e8a85f34137e16ef058c8587c2f1a09a90b518ea14414a256118ca8771c15061d1b0afd82a1c5fc2088c94bfc20042de215a50fff826042fa608330fe9830cc3b66172b0ad987e2c3c561771055682cc42f9a3abf04df876c42f1a31a911e48ab84140a0ae90b448c8f43b8e166f06528746c18a21ddb05e44fafe70960cf6975fc226c2f8d36bf859f825d4657d3abf8fff82654739932bf9a6f8fcec19ee2e3f1c5f88b7a497f2e0b0fb84e2fe15e21fff129f87f4c3b661e4b0a9585cac3ee21771044a82d542fea0aad0ec4827324a7f08010be9858ac13020ab10bca878325c7f0af10ad28bedc137e35df0fe9831cc2c5632df0484857443ee20bb30619855cc17160b790b778cf7c3c223f1b04d74cf7e3ffe08490b9682654181935df8fff876cc3c96152b0b9587dc42ee2252d0ae882d54139a2adf8bfa82ab265bf3cdf116fcbedc137d3cdf8fff822c440e534df8aa585d2c3fa609330be9831cc3f66275f105d833da4ebf0801057885dc43ee231db0bc68e22c137d355f9bdb8d5bc6bad395f8ab28d67a52bf09a50fff87e1445de391f1acf856b4135a3b711c2f8b07c3fa615f3130f8a68c7279385f84008d0dc1302393d1bd887f4c17661fb30b55830cc1266286b04a585fcc526d359f84d287e942cca380911c9827ac3bd61fd30b198552c1356261e954fc56942a522312914fcfcec17ae17e71c254d27e13d608ab1c4fc56b4413e09ac984fcb44c198d209f857885d8c3ffe082d06168e6c2763f171b05e34ac7e16c616f505e385c6c2e0d2d1f8f7e8260c684a33429c8fc5f4c2a661fd30e99857cc2a961dab130fc76b450d62d1b064c82354783f0b5d0fb64b07e10020af104d285d8c3ffe0c730b55827ac50d638090ad6826b44bde09090f6687e2414261e531377497be10020af104d285d8c3de20ac9127a82a4c4ddf1f6511c98292c66f60a989177c20042e5608ab0fe9858cc2fa616ab05f982d2c50d60cd5115782a6476df1ec104c04adbe576e367b17bd85cac5b5a2eb69ab7c76b42ec615bd0ede82ef42f7a1fbd04098745c2a6e159f0fdf87eb414da0ae304f18dabc50de26669c37c56a453a9286f8400828042e2a2967057f8b6bc5a2d27af952c82b2a775f08010ed98332c3ee21f41049a4b6be100209a50f95822ac18661633056585ecc562e09349b57ce2bc2a7d26af8f7e85a447246242304c148abe10020bf305a583264495f0b21046a4e2be4c9e2f2f057f8ef846eb6222e9797c2004134a0845061e8e4bc130217d30fe98792c2a96252f844a83352725f286704004a4be10020c730b3987f4c2c6615f30aa5828cc1932322f944982352445f080104d28d73c18e60a730b3987f4c186616330ed98772c146609810eca82ed43c4237550bbb87e142ee135cf840082bc4134a1fff1baa85ddc3f0a234f04c085f4c10662b3d0fe9830cc2cca1db30b058772c3ee217711ba7824242c5a2f4f85a4891226e9f0af10ad2826243ba20c591f4748d3e3b2a3e4f05d987ecc1866093304a585d2c112a0b549f27c5dc415622fb7055f4993e100215a505008a13c3e5608ab0619858cc3c1617b313c74a13e2b4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d1b0b8d8236c3a760cbb0b44876642f8a08d8a664c7bf42d2224230b4159326178a2502a264c76b444a640c9286487db4fde20a68a864c200469261daca064c200469aa17a913f15bd2615e209a50ad285d8c101e7a090662856dc3eca152905128794c159217e505098242416261e8906125d5262ec6694904e699424112609991c375a52615e209a50bb187ffc3d9a1789050985e643a4a0998a724c78c42b4a0bd304e1859343dea0b070b838221c190e1d1b0b8d82a6c3d361dbb05ad82f1c1076167b06788558c2ed215f90f8285ee2909309ab14358894aa0930cc50fb2581263b6615f3064c98dc415316f898ae987b4c3a257789b5c482f74b81167898ad285f9413f20b050bdc5ae2610021dad2e04880742f5a0c99054c877a416ba17a904c085f4c3c661fd304998762c3c96154b0ac58eab43ea9618996898549a831372f116195fa262d661db319f25ba2615e209a50bb185ffc2b520cc51842994243de27889041e8a1ac2d5615ab0fe9824cc3b160c6b21848562c16fa17131ec25e22615e2176311298c54c801216330af9877cc6f0a090b0fe9830cc2e2616590f4582e2c131238acad84c5bc411b61dbb0f3d85a2417723a42a184c26942be6160b042582c6470de16d90fb25942615e209a528848a1ac44a631530b1994022a2130af104d285aac13561fd30b198212c2ce62aa0ab04c58cc1356286aa304c7a2412117a09954e97022b41309a50b1282ba43eca2393064c8212c5b5a286aae04c76b4403a3d553a04c5aac13561dab0fe9858cc3a661db30b39854cc765950098b398ca84472540098578826942ec622531199858cc1426167305258749465255bf185d687d8c10fa0c7d0fbb8c27c2d0543f185d687d8c10860c4326f8c2bdc9c22164d0ab1597c6175a151b0b4d8746c3d360cc7052383074167a08fd04c15fbc610021dad0bf985d2c19320a9905ae87b043ea97af1857887dc4765a24fca578cb44c117572f18578826942ec61fff0af9877cc17e617f30fe9830cc2c66093304f5874ac149608ab0b758298c18c61e4305098294c2ca616ad0fb287e24139967718ed68552c2e961fd3049985aac2dd62ee30fb658dc664b60800a1b8c26942b4a1dad0bb19af4411a60bd304f287794dce20b6d0bb68760c17c61f370436859b43bfe084520085b9c615e209a50ed685d8c3ffe52b10ab6875b42b7a08130e8b878dc2a6e159f0fdf823fc3f5a0ae3057f8c404108a0c3d06138746c117641b10a9f956c42a961d4b05a585d2c3e961fd30619858cc12661d330639875ac149608ab0b7587fcc2b5a09ad053182a642d9a1f430b3c8c24aab630801066a823542e2a3ba734d8c7654130149b184008acf44e362c5504c0506c6100228d50bbb8acf44e36397d054c832643f6609a904998d4f42e9624af13b154ac610021dad3918918c49e620815060a8579c2dae09d70e8f85d7c3ebe16df0bef82d546202174b146a824cc2cee1fb310be53cc68e6208370b4788bbc5ef547318400876b4a6620b970480831b4a6215331840082bc43b5a35d70f00827c42d6e0c3d3ba89e3442a96174b0fa587f4c12661d330b5585bac3fe621e2bf18c2dfc2dee1e5f04cb87adc2dfe0bff18c9518c6134a0845061f85adc2a9e35d6b918c2694986208450ebf830fc2d6e154f15db530c610021dad381882054182a175f061f82d54187a37b4b818d00c4106e168f15b7500c6100267d13be882e5c12025310bbe8caedccda216b6b3e8c76b418da29b50b5b8aedad7a30801057882694a0a20a810b408754416a20c0904d38235c186e1e37049b87cdc116e72510acb8e57c89a25ed13b688a6d4ada15ed184d2821148ca216b6bb68d9b44ada3384b0b5b59b463b5a17630fff830f44d2615ad04d682b34539a1f6d0b55826ac3fa616330475877ac5d220c62a268ce2ec3bad78d18ed68335411aa08950f258252c3fa60c330b55877cc3eda0b5d064c5dd463b5a1fff36a8858cc115615ad2aa88298c2dd609330bf985d2c72357d518af98552c4c3d6d518ed682fcc1696391aaaa8c76b42ec6171d0f8983354139a1d4b0619874aaa2a3172b0f95822ac3fa60c330b1985aac12960b4b1435894ba8ca309a504c28761416ae51910aab5c946134a1dad0fc287dc43b661fb30fe9824cc2d5617f30ba58a1ac15320c99066a82354113a3c1ea828c20043b5a6b91040a830542ebe0adf05ef89dc2af231fd333c8c58cc18e609eb04558ed5ad723080104d2876b4fc221fa70fcb8783c2d1e1e8f0ec782e3c149e164f0480831b4a62268910fc28e12c136d5191860085bc42b4a164d04e1878c46aa20b630ee382f1c104e1d1b0b8d87a6c11b60d07063d85c1c3eb63b21067882ec418e21fb10b4482dd42a821dc51c5287bd2d1231fff140a857cc17e617f30fe9858cc12660c7304f5822ac3f6633371c04856b4135a37b10f878e2ec136d531184d28553c108a0c3d140a9b4462be61df305f987fcc3fa60c330b19874cc18e609eb04a5822ac3e96333712975f846ec221583047f8d75a9c232d130ee35d846134a15a50ed685d8c6abe1d8305c185e0c3f060be30bf182a5c196e0c5f04bf833fc10da166d067187b8c85426da10fc28acf413727fe10eff90046ad4279a0bff0c2004cbc247e104c082884b6024fa104df51f863ffe15d10fb8876cc2f661fd30b19858ac115615ad0b6682cfc12ea2fb71d5f826facbc308012eb0826043a824ee1059f825d45f6e09bf377087f4c2a9635deb770d710415e14ee1857885bc43ffe09d50b8a9c904199a6f610fe9831cc2c5609090ea48f37c137e178d18d4858b455c223c904d682f1c2d1208ab0b8d858cc18f609fb0b8385eccec821f70b7b0c7ffc3b66154b0b9587dc42ee20b5504d68274417a20b310bfa85bbc137e09c323605758610020a21050096c04137e08010600856941372178d18d48d54455c215410eca8771c178e1d1b0b8d874ec3b761e7b065d991843fa616b30ed9857cc3ee2177104188548419620b190b0f829e42d46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cf9975b8b52c2b5a09ad0fe98d3f289f31fff21bc856846eaa0b770ec696864ef1160f98a8d85a6c3a361e9b06638771c148e2828abbcc546c2d361d1b0f4d8771c148e2ae0a5bcc746c113617870be38ab8286f308011088831cc2ce61fd30b19857cc146609ab340c965e610021dad14358d55415323c93064c505e6134a4d191aa89f564dbb247390a8c87614b4f1467985889942413315a79860085bc42b4a09b916858c76c6e6609830f41859f4718a1dc70be387f1c3a36089b054d8309c18b61d9b1ac09bfa4cf7208110608856042f0215510a9482782cf7309a51c259c2e49d72344b0ebb826dc2eee0bb704bb859dc2b4e15970bdb833142b5249b91088859cc2c6615a12424526e62b4248490b198242c3bd616592f5cce024dd730b11328453ae6134a1fff061485684b572387b2c5c56ae610020af10440832043bc209170b338259c7d02160b0f0587f4c186616ab0ef98a1acec3158b98fff8763414ea4370b85cc26942ec61fff0ff18225c167e0cf70b3a830a414c21d8d21b851ce6d6720a971f5a830bad67315a504dc8b42c63b6373304c187a0c718a1dc70be38746c11360c27062d8d604927215a12b1c524e6180216f104d287ffc2f920c293b1c8204418221550bb1ccfad48871563984d287ffcd0723eb50be785b3c169e1ef70ba78315c139e0ccf0ee78319c16720c75221c82e14b07144398edb82d8477f15839b9ec87ffad07309a50fff85784134e1fa705738579c2c2e1d170bf38299c3cce15670b3a8338416721da705c29cf663b1a405912d48ee9cfbb3172b2374822aadbb309a50fff9ec6418520b850ad095b64edb251d93d6c85b8414cd51d98a8c9eb64134a0ae70e8b8799c3e7266d8bb6cc5784f5b156d9854b9eb62cdb34ad92d6c9eb66fe3215a4ad6cc269c2c2e4d58a56cc30042de215a505d687ffc131a09b916858dccc671609830f4182044182216170f338205c718a1dc70be38746c11360c3b0edd879ec184e0c5b05dc8d6042aa24a9905728c2143ece16a3194e85b749fd17d59860085bc419a25f18a6acc56842b4a639904dc820043b5a2d0b18ed8dccc13061e830b3e877f4718a1dc70e8d8309c6b026b99252c94964f8b261192d0c88a7a94b31faf05d796862a4b308010ed693164f8b30815060a8285472814c5984d28807471e64059282c833142b52386f270c85b6416315059ad0c85cbac0b33a910fb150166134a1fa50b328e0246c8a09eb0bf587f4c3a661db304b98ecb2d7331fff0fd39a2442cea1f0eb1ccc5694f6321e7126cc87e9cfe314d999df08b42c6e6609830f418e3143b8e0bc70be38746c2e36089b0edd879ec1a0e0c270f2d8316c17723581254c9ca64403a15e7159952a662ace338ab94cc30042de215a519c587d8410220c110b848799c2aa21d310ad48c21415ca2773058c87d9c16ea0ce90b5183212fe3309b919c557c66180216f10ad287b44161209b913b951c6610ea3b56bd8cce42c56115b1984e185b1c5d7e0b62b98cc5bc43ec6174d0fa687dbc13862b1eb68cc2dd42de94d198ad282ae4751555198b7887d8c3a8a17450eb78270c6d9149198f418958416be3732b08cc5ffc11ee1e772f0ccff0cd7a16e199fe18a57a9c334ee904d25d86684521dacab0cceb243df1661984e182d8c759215f8ad0cd90643ffd6a1984d582bacb83172198ad282b94647a1e851cd28336ab83339eb05315b0663e36255517465d066180234a10b78590662cea2b6ea20cc2694138a1d7d0b495a0662f423422a40cc5d8c3ffe1e4304e68284c14a60cacaff4c7f7483116fe996ee826929fd30c01064282a1413421e18a3f4c28c42a917be985bd833ec140e0cc704c182bf4184a0a911e6285cd2bbd308010ed6876cc15e6160b0fb8859641582151d06345a7a63f36165b0e8d87a6c2f0e0c2704e3931a458116ee99f858fad29dd31f651b228212c149646e98fe9858cc18e617b31d9652ba6134a0b392ab454ba62b4a0c2704938746c3d360cfb0b6d9d3a6647a17e4aa74c5d8ce2d228ad0aee8318c14c657690be18250c142609eb0ef587f4c2c661db305198ecb2aed31dad0bb1831cc2ce609730fe9858cc3a6608eb04d585fac18c60a6336b4c250cacd14d698ad282bf4c991556984d28589484d145698ed987f4c3f96162b0eba82832e2d31dad3a048a2b4f4d21f6d0aa18298adcd315a505e985af412c556698aa18284c2f861f6cbd34c76b42fba15dd0fb6529a62de21f630ba9877243d4942698fb28d914149634491379531a6175a093d0f9e83072c8d346c90fc8996a2f0d30bad0fb1820e410a265a935d48260c9f521f591bd485a7455c94fa9845d85aec3a361e9b0a8d87fec120e2bc2b5d4c569413ca3542b9d4c5694bd52085132d485a0c13ca310106138a3543a3639dcb2d4c3004198e0ac70e8d85c6c2a361ffb0b03855043daa17c10f9a57aa6ed521683145993322ed534f290ad255aa63d760938b354c5d8c2be617f30fe9824cc13d616eb05318318c10460a2305098790c74254ca98ad29be243ec554a98b78856943ec60ca5055285a2411b616db0e8d87a6c198e092718b285a0ade5308db0b4453ca62dca09e505f28bf742aa147298400876b43aa21ea70fcb8335c13ae0a37065b980a2fa5308010ed6874a42f4e1797048785c3c131e178f0f27980a2d253091f0baf88442e25316670eb3856a4153233130bcc578a610020af105a887d442cae15570ad482a647c0a1578b514c76b42ec61dbd0fde93b24155d4229864c8d5543dd21f6cb614c75743ed94c298ad7877fc2a9e1d7f0f4b830fc2cbe0aff0b5b9c0a690922b011088580a642220c730b39879cc3fa616330499857cc2a960a3304d58a1ac15320c99286487db4fde227e2a1e4c2b0c3df17dc98ad28be8c2bf215c50bb45d7265a2617daaae4cb44c10f565c98ad282eb42ffe1ded058b874dc3efe16ff05e9826e4b7e17ec984e8877e2bd9338f31c375bb2675ca1786a764c23bc6b8a386f198982a628d9316f10ad28331c158e) (ReplayFast.packedGroup 6 0x16890648932945e094c358b7e882a46f521759044887da2f06b16f10ad287d8c9faa08e50552832943a261689066185bf458914fd58b78856943ec617e50be287f14b7ab168913ca8744a97ab0af104d285d8c3ffe0bb7366a82b64f5aa20550fdb921242b520cc50b19859cc1816090b0455877ac133238090bcc87e6416221d7d051a8242414261e2d0f565eb562b4a1f6304e190b542fca755505e28ac9285ab16f10ad28239454296cd5860085694175a1f630bdb939541506167d34aa8270ceaaa08e529aa8744c41521d93060e8328c96aa15410bb4831543df21edd048285ee296ab38a50a98827d2a6ab15a505d687d8c2c2608a50afe85ee44d8975558b78856943ec617e50ee282f146dd9695584d2881543f6e48490662858cc12161deb2f5c8fa029cab09a50ad28240c758a4455102a87edc90920cc50b19859cc149608ab0ef58e0243eca65092cd2828943d123364a22ac5bc4134a15a50fb19b6543e461d53040182d4c2fca08c50ee285a24a72a17b9043b8261415d2162511c98d91450a60b18a9cac300414e2088d1db687a846dc16d958b7885694175a1f630e898580c178a1f93065182b742fca1dcd0b448c7143b92088caf4ac26943b0a5978a74ac5f4c2a661fd30e99857cc3b56286b064c5aa5613565978a54ac5af4fa297295bb8a855daa52b0a1d0aca87db2852b0801057887ffc11020c810af08778417c217e10ff08582413ce09170b0082c049a2a16bd2b8a82a343b1a15a73b8acd5447ea957158fff90c543fce61150fe68265470121db50af5830cc3b9543158bc69f4566aa23eb4ae8ac25d448066ee8a68ac319c134a58150546859342f1a15a70ff387e14f42a359f308ac7ffc3f9a099504d689e043b694e1584f5877ac3fa6163304d59f542f42b09a505b285ce43e7209670b339905417ce1efd0b48825d4e75209950efe88a42c82b1dad12ba89dd46315581585d69b19413ba0b3d0b1e830742f0e1f8704238291c3a36171b044d87a6c3f360a0705ed8329c15b608070b1385a6cd0ca5de4bef2d1e94cf495de5a6f282f9adbcb16a30ab153796134a1f630f6a9c994bdca17390f9c8259c2cce09750f7e8cd0c64fa15cd159257b96134a6ae504f5877ac3fa6163304d59f5443f0a4864b572c30042ec61f630fff8e024baca1dfd05818780c9eca15ad04d6833342f9a0a2d045a82cd414260a950589855043a260b53191e8294461c54f6584d2876b42e5608ab28a887f4c2c6617ad04f985c2c17e60b4b36a89519419a95d65bcb287caca2a20c330f059899412ea327cbcb2c26942b4a17630fb187ffc2b5a09ad0fe6828b43fce0a131c4482c4c15261d1305528229412ce176704c296822e4cb1fff0ec692192c4cb167d0f7e8599c17520858b632db2946aa209752c3255196113a0ba504c288a4c3e31586585f39a196e0ca48659baa8569ae0cb1fff0ec691e94cf4a09eb0ef587f4c2c66154b04d594e92cf4b380921d251e962e5608ab0fe9858cc2d560b4b29d2ca1acc74b28fd16ab50e962ec61fff0ad68f43413594da5954f829daeb4b0801215287ffacb4b1fff0566875f4d54959a58578826942ec61fff05898284c145a1ead066685b343f26090904628d652cd4b0ccf0530831daf54b0a6104bb56a9614c209b6b552c2bc43ffe1d350f5682c44789142a58ec682e8410c237c4b652d83e489494ca58600857044bb954a5866392de42d8d44a58b7887d8cc84a7125268c829143a8a0b450fa28339c11ae1e0f0e8f85a7c2b3e0c5f369287c7cf04a09a50fff8aa7c14ee0c293e9250c96ba4a1ffebe92c5684ba4b1d8d3a925b4963dfa169117915d496134a1fff0b3a968646a6e0b6514358badc4b5171258b78826943ec61fff0ba6823342a260a17061b87a3c153e1f5f0fdf825fc5a3e6bf9049f87dbce6321e310ad08fad416ee0bcf0614876348c096425ab62987e4e04978259f5a82b3ab04b0bad0f488c9cc5f997025860085bc47d6a375505679afe45a1631db1b9987d3c13061e8304e196514718a15410ee382f1c2f8e1f210e8d85c6c113608db0edd879ec3ef60d07054382e1c3e8e0c270bcd8796c3fb60c7b0b838316c2df6323d1ac09d512ad8b09a50a8c856846eaa2b09388298b1418be560504d758b16134a1fff3062875943e720aaf0b33824bc3a5e15f70b2b854bc176e31db0ec6918142e5d60c584d2876b43ffe634534a2855b43ada09170f1b8567c2eee31db0ec6830a42a7e16751aaf58d16134a1fff05228239c68960c291c3d5d5162aa21e912682824c43c926d18aca2cd7541801694584d287ffccc8a0ba705cb8783c2d1e09b718ed830a43f0a1d8d35cc5991610020af104d287ffcf40a5985064082f842c120ce70b0082c042be20bf10ad39afe45a1631db1b99830a43f0a1d8d05f38260c3d067e890b3a877f4718a1fd339288d67c3b8e09b30b8585aac10621d1b143587acc184e0c331ac082ecc3a961f2b04b385dc411aa09ad11c08e3f2b30b1fff3f829fa143a3e0a770ec68ff0c6abd7e85b5fc8b42c63b6373304c187a0c718a1dc705e385f1c3a36171b044d8236c3b761e7b0fbd8341c150e0b870fa38309c2f361e5b0fed831ec2e0e0c5b0b7d8c8f4758a358123825fc16134a1fff0614825942cee0bb70ebb9c0a28e0b0c010fff962e42cee1fb704bb968642d1a15772682855443e422dd4a682c30042de215c10f48855041a123fb30550822845689710584d287ffc142e0a9f065782ddc3e720c290ec697862ac0b31db0f9c9c2e28c0b16751aeb5e81610020af104d287ffc2d020b51046b8e12c63b615970eeb830a43b1a0a610b3a9c942880b48490b19859cc3ae608f304858222c11561deb1c048a7e43fa616b30af988d2462a615b31435830cc3d556bf98b78856943ec61fb920bc879342e9a08cd050b8785c186e16370f4782a7c3ebe1fbf04bf826e4c1f241f930fccfad4179d41f984d287ffc3b0a44f90eb282d943e720caf168f824fc2cea375505bb829843ffe1d8d3a048acf450d6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d41068882b0414b2167d3d0e93db47d697a1d8ad282a94140650eca50ec298c19aa1f43041a830d412f20a58ae0ec76b43cba15950eaa857541769641d858a855f41269781d8ed985eccd03b1fd30b19827ac115643a4b00ec7ffc159a1d7d04a185a4adfdb0af10bb18298c18c61f430471875f414b20b110484820c416e208b10f9882c8afbdb09a50ebe827143f314ded862982d243f6955ed84d287ffc2fa60a330fe9858cc2e5608eb0b39877ac2b5a09ad2b7688ec43bfe0c45197e55bb6774e153eb376c2004106e168f0baf8bdec2e56086105d089612c5db17d3051987f4c2c66172b0b39877ac666d54ed8baf9d5b2c9db1f372036513b616361f1b0b8d8226c1376173b16b2543b67c7a32910541503b6134a0b851a5a57db62b4a0825162453db63ec6151b0f8d8746c113615270b138744c2b4a0bc51c6454db63b8615c30afe50db63b5a0c6304318cbf43c3a1f42bab6c20dc2d1e0bbf0b3f875fc5ef623ad0f1f525b6406a1ffeb8b6d4b34ba59516d8ad287d8c11ca78ccbf36cc50c175a79ad31d6823b4f4da09693ce685a62f4db20030ad282eb42c760cc70ee385a6412c63eb50ace8228c16361f1b05418260c2e36089b0b28826ec118e173b0b0185664e159406d840082bc416a217510f1b8565c3bae1d7123d6c76cc2f661fd30b19827ac115667a4a9d6c5934869963ad9ffe8746c175a1dc704b182a8ca15975ad8400876b4182a175f14f85e6b6180215a50fb18270c198616c30e898228c114a329d0e8d85f6c2c760cfb0b4c82f0411d27cad0aa08fc04d83209511521855642fc97cad860082eb4154208a10f42825ec2af6171b054d87e1c2a8e3ac513a05c2b62e4a1638a856c900c183960ad8b58915a4a7997f2d8ed682e5411aa0c5d06065dcb63b5a1fff053a826545ef6172b0fe98572c2c56176b0ada8a2ec18197d2d9c4f87ffaba5b08010fff8acf442fa17710fb8940b415620c7304c087f4c2d82172b05aa85fd413597e2d8ed687ffc3f9a099504d685cac11561fd30b1987f2c2c560b4b19f8875d4757e0c5d046a5f0b6134a1fa50b328559416ca38091b22827ac2fd61fd30e99876cc12e6502d8bb896b343ee1402d90018771aff9b1dad050e85b0c3eda096305e18b732cf9b17d305199ef363fa616330b95859cc3bd63b56a9e6c26942b0a16b10bb85f73612621548aee6c291c3d362642a6e6c589c11361f1b1faa597363ee209d12ce65e7364006163aace6c2eb44086240318018d40aa39b65a904c158736613e0a82a0e6c76b473d62515350c8318c19321f1d361459b36134a0b110f6282122b59b080105788a1cc4ba60908a966c7ffc3b6617b30fe9858cc18e6349ea666c76b415320c99117987ea49ce978cd8bac8229462c968cd8bc69b292919b0cfd15915c33611460c84a866c56943b8e17c70e8d8226c11b616fb18da5dd36175a0b630eb187b0c43817b4d8ead87d6c3a361e9b0bc38309c104e2de0a1a6cbf547ea97d4d845d832ec3a36171b061382f1c5bc1654d86008770417820cf10b7c831c42f71714d91c98d91445e5614daa069c432829b0c010b78856943ffe1d8d0b469583410220c11050887e9c2bce16170ac085e043b4e081729868dfe42a324d8d388685e1c3f0e084706238746c2e36089b054d8756c2fb608bb043d833ec3b8e0a3b04dd825ec2c4e1fbb39c6854a4f1196b8d8b51831c41509738d8ad28289411ca0ae5267a99ed49f6a7c8ca6c6c26942b4a31a915708be443b8e0bc70be38746c2e36089b061d87aec3b761e7b0fed832ec2df615293c468289411ca728d05b387614f919728d8f188fb2419e20d050bdc5f236134a0b6717828799c90920cc50b198292c7889788d84d2856942fca08c53f8687d9c130a570d1a425fc362d460c710542833c43ef20bb8ab86c26942c4a5a09057488e4c70120c992b04877aaa61b37f904d2856942e721f390ab38799c7cca710d15708771ca21a1d1b05528280cad51710d9e1882eb2a21b1f630ee382f1c3a36171b0613832ec6f521d12ab06d1034f81a1d76a306c5bc43b8e08270e8d87a6c11b61f5b0b44828c419e17c0d85d68e12c167a163d060e95036148e640d90008dd52881b0bad254a9aed413ba0b3d0b1e830742f0e1f8704238311c148e1d1b0b8d8226c15361e9b043d833ec3b8e1527051d826ec12f608fb065382b6c2e7616270fdd85a6c6eaa157704db859dc3b6e747522ba9c5d42f6e57750512933d410ee0ae9064c857cc47261fd30f4585e2cf9ea1fb70adc8270c140a0bc30ab15f3d6134a16c50562963d299eb15a50fb1822942d461d1306618558ab1eb0af10bb1821dc82ea15f30fe9831cc13d60909050993dd63a9208530f5255dd6134a15a53eba82ee43f6e4375043b8589490ea08c53a7450dd62d464fe8bebac56943ec609c30ab187c8c3a260bc53a74515d6134a205504c28270cdbca0876b8bad85d4647a7ad4b0bad19d43f6d41758ed688bcc19323555273ac54cc2bd21d330ed587db28ceb09a50ad28c8f4f06a0bb70662856a415322393051285f94593a24e510ee5d1d6a96a09a4aa3ac7c8c125a17b10ab1833c43eea170ca43ac20046c8a2393054c832642f52248aafdac5a8c18e21684a7dac2694130a1d8504b759ed613861e3133c48558ab76b33930e895aed6876a0a470f4d85a6c63525db4a1dacd544db6a5db59baa855dadb6b23c91baa956d2eb6b2e430ad2556d6134a09b70b3b876dcd94a54a515708771c178e17c70e8d85c6c11361ddb061d874ec3b761e7b05438251c3e8e0c27045387f6c19760c7b0bbd85c1c2e8e1d270b7d9a2d4a96b17390f9c85edc176e58b5991e9e0d2d16b15a50fb1825d4647a097725ea9e0d43b3217b7219a8270c2b8a17e5259a8744c2dfa6d95054152cd62de215a50b5282294682943358b78826942b4a1f63102a82ee43f6e5a350bf2823142f8a1fc50b448744c125a1f23148493fa410ee162505749682447263809064c82f7469a95a358b78856943ec608e5261a8744c2d4a) (ReplayFast.packedGroup 6 0x63a32a318247c15be16cf25418c9d2a8c774c3343185f3c95065863bf1682afad0c708010ed68d4dcc5da5fa305a787bdc8e795fa3a5419ee8adf4708010ed6826044a7e1795062e8cfc2f74708010ed69f8b44b521f2f06479ecf2c747095f04e792a0cfc5a163eb6d1c20043b5a17630ab6875b41826091738915668e10020af10fff99a8c16a217510404830243c6e15970eeb82dc42cea781cb351c2bc42ec61fff2d91825342a9a1d4d05a68305c2c2e0a370b478263c2d3e175f046f82efc2bc61d770f1f85ab42cea172b045599bb43fa616330b5585ecc5d6e286b2b91c773c950608bf29e69dcb2b64708010ed685d8c3ffe56230ab6875b43b7a0bbd0bde8304c122e17770557854fc2cea45bd043082e84e24756ed04c05448e13ba271b1cbe82a643f661da90499926c4a5415623840082bc43ffe78230af082f843fc20a090f5385e9c19ce09e70ad382f9c2cea429505308319c2d7a5714bc11c20043ffe45c30aaf82f5c2e3e097704af87c3c2e5e088f0f8f85f9cfb867aa5043082e84139e0981254185f4c42121fd3053a8c092fb873fc304d29c5b42c7e4a8304e787ce452bd45c3857885d8c3ffe77430522859143c8a09450aa282b9c19ae160f04878247c2a3e1df10bf885b8c3bc6092f063b859d4f18609a53a61854643e723eeb04ee8cccae9870ccf0b5e90c54fc5a089ebc61c20043ffe66a5043082e842d7a0981218a85f4c113e1fd30fe68c092ee8715a1312155d0e3a6a16cd0566824249bda0a12b5a1c20043ffe1675053082184174262ed04c0874a415e21fff0fd387e5c161e15f70f7b85af4862a0c8f12d487f34132a172b0f9587f4c18660c730fe5858ac2ae61d750506825c4116209090b6699b32c48708010ed687ffccf061e810e9482ca42e521fa70fcb8783c161e15f70b3a9de0cdf0660438f7b85af4862a7e2d06475be0e134a1f39058c5de0e2be6540305f959e0e134a1fff22c1856dc3b2e0a7705db859dc3cee1da70b3a9360c3e722bb6a6c1c76dc2d7a43153f16855da8b0708010ed687ffc83060815060a859d4b77a0b54a0c1c7ffce5061e570597854bc3bee1e670b3a9d494e2da0b4f0f9792a0e2d7a4314b941c7ffc18ea35373a9299772f9076cf90fff5720e92da3fc32a415320e2b4a2513143e5520e134a1fff0ad09c574ba0609770f9f878fc3bae095f0f87854fc167e0be7062285b4c567a4b030fe98b52c727a29a33d3452c0e18e616ab04f59e9a476ae38251cbe5740e10020af104d287ffcbc060a810b4082d4418121e370f9b85adc2b2e16d306228a6d472055e0384d285d8c3ffe68030bf18225c3bfe0cf70b699a80e188a32fd047582bac3dd61fd30b19874cc18e608ab0439884f2a8071fd30b19831cc13d608ab199b5a00e15e209a50fff9bff42c1209170f4b85b4c74996ffd840082bc4134a1dad0bb187ffca9da747d0f40874a416521f29045487e9c3f2e1e0f05878763c120217010636879b42a9e09b70afb85b4c188a2bcd363e896a42e561f2b045587f4c1866163304d9831cc2b96176b04f587acc3c160b8b0eb58206c2f660b4b0fb885dc4aafa7f7d041887bc43d8a0b11052c875f41426436d041187f0c3b617f7d8578826942b4a17630662877443af2601d048485e8c142617490f98978f4181e1dfd0bfe82fdc1032172522768fad2aafb0af10bb18298c18c60cd5373e8250c3ba2567d0509893d412121dd53e3e5b9f6134a1f4304e29bfb2acfb0af104d285d8c198a09430ee882964142624f5048482f54f8fb0c5305a485ed2d8fb09a5283e87bdae8fb09a50fff981f42eee16f70b3b8d4dc2da63ef512d4541f63e724030b03ec2004134a1dad0fff92ef4102a0c15061f82d542da60c452ddec5d2c6afa217ca5dec26943b5a17630fff962f43b7a0bbd0bde82bfc155e16d30622916f6567a08012b5e9a6f63fa61db31c9e85dc414e60c330ee59daf4130226fd12135daf62e2a3baeab5ec200413660c730ae590af41302171506888c5ec4f5e27fca15ec2bc43ffe1d9505da856d419920909058885b34698e15acac5ec2004134a1dad1a9b955742b5e563d0f3285594174a08651d0a82e14abda473d92d49ecf62e561f2b04558badc3fa60c330b19827ac3c161d6b040d964f42f5a157d0a8e8cfc4ebba1658ac9ec76b43ffe1f6d0ba18317410ba5e3d056691062bc7b17630fff8284c145a2562ab1ec2004134a1dad2192997743f4a166505b28e02480b2364504f5857ac3bd60beb0fe9830cc2c6609330ed982bcc2c16154b16a587c2c1416177131ee87db42b2a165d042e82d542e2a7e8904c0831a416221e210bcc87764133163dd8400876b42f5a157d19f8977a4ebbb1d95068882602cbbb0af10ed685d8c3ffe2b3d38b6896a42e561f2b04558badc3fa60c330b19826cc18e615cb0bb5827ac3c361eb30565875ac103617b305a587dc42ee23b2d33ae85eb4162a157d19f889bf43b2a0d110ae888ff4c83a1d35048485ad4159a17490f988284c3a460952b3aec20043b5a17630fff87db42e861595042e82d542e2a09813d7887884883232110fda55576134a1fff0b6983114f4d229b510de8c1f2e2bb0af104d2876b42ec61fff0522859142a8a08e7057387d5c19ae160f04878247c2a3e1e9f0fcf877c42fe216e30ef18597c125e171f063b85b4c188a6c9d0fe985f4c2b9616ab3d348fbd42b5a679d0b75824cc2e9625b52bcecc0f43ed9679d85318318ce33a1dad3cce855f44b6a1f1d0ea585d2c186609330f598782c3f660a590fb8834441061799d8ed687db43e863a6d181e5c67610021dad0aa18e40c3eda0bd104bc8c0f43cba159504c08752c2e960c3304998782c3f6617710f1082ed43faa17d5052c5b276100209a50bff87ffc3b66160b04258552c2e56156b047587dc42ee2374912da856b4135a0b390f9c833343b5e0ccf0fe69287413ba7a690aee87aac3b560c330e99856cc3b96096b0a9987ff4e23a1db10e9087884176a15d505aa5c47610020cb11379826042ade)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38093e169016413d60b5f05b787f4c2f1a09c30ae2859a43b6667caac15df8b416be178d12d48569411567dd90b1982dbc2f6609c30ae2859a4cf971f7105b182744b7970bc71564877e2979709a50ad285594170a158505b782fbc138615c50b349f8b416be178d0b5182d8c3b8e0bc70fe38746c2e360a9b0543831ec2a761f0d0f7c85c142d3166cb84d29074c8b161e650ab282e9410ca0b850ac287e14b89662f326a592a0cba2a711331d182e64fc5a25a90bf785dbc8de6172b04559f9b413a21531049887f4c2c660ce9040c82864e83209b3040585c2c2f66086f0ea487a643ae21ed90ec8876c29a97205504678270cd29642e304ba8bedca295694b8ad285714c296514bbf168573ac29716f10ad287d8c2f1a39fd11e482d8c750a323d0ee382f1c2f8e1d1b0b8d8226c3b760c7b0e9385becb7155c4b8b78856943ec616bd388688154119e178704238311c13861d1b044d82a6c10f60cfb0ee38549c15b616270fdd8c8f4871615c52dc5c5f94966a1f250e8985a242dfa5f6ca1c5c7d8c85c64d690e899f8b411463e630bc68558a8b1709a50ed685d8c3ffe4a73066982b4c3f4a166505b29dfcca91609dd0b5e9c3cccce61dbd0bde87ef43f5a17cf2f64925cc2fa61fd30b0589e6ced7a0c5905889fa22a91708010ed685d8cc5e60a131acf9f0b480b236453339827ac2bd61deb0fe9830cc2c661db30aa587c2c3f16098b04d585dc42b727e0b2541974543e5e163f31ee87db414ba165d042e8ae2c16aa17ef0b8a9f9b4130208190f108776410dd7e0b8400876b4169e15cf0fa785e3413866ca505b18e7f4479209750ee382f1c2f8e323d04e78746c2e36089b31ee876ec184e08a7063d85bec3eda7ad5052e8597410ba174f05aa877642e2a1d9104c05dfce180215a505d685d8c3ffe1d2d05cc9c3ccc5e60a131acf9f0b480b209eb0fe9876cc3ee2177104e882cc48de615cf0fa785e34138615c51aa882d8cd6a639fd11e48771c178e17c73ea693aca8de715a5254185dbc138616690ae28c00c3bf162f38ed685d8c177a17bd0536923cc2a324a83055f8265467e237110b1982f2a91e750510be75c3ce15e21dad0bb1827742d7a66730ede85ef43f5a17cf24b985f4c10660a330fe9830cc2c661db30579857cc4f3676bd0ee5859cc3ee21771054c829a43ba209090fa48bd3a92e70801138d82a64193263710fd9824cc2e9608d5066a82c8476dd66738bb18284c6c8a09eb0fe98b52a94e72b3d3d99922ccd86663a32a39827742d7a17cf1a9b9f20aa8e757b325419618c2b4a716d12d4822acfbb216330bb785ecc138616690ae287dc460067ec8abd9c5f3ce2da15cf0bc6830042b4a0bad0fff874b44b5208ab3eec858cc3e9e17b304e18571442aa1f710bb882d8cd6a6355111e49f53413a20b310ee382f1c2f8e4eb3991e8746c2e36089b0e9d876ec150e0b87063d85bec3b3267890efc827e42fca48cd0eb485ee4966a1f25060e855042a5a0c550446522ceefc60975239985f3ce2da15cf17db827749e672d4b1cbe87f4ccf2217b2a399c5af4ba297b3384d2876b42ec61fff0a8c9c8ccefc609d53d198277472fa0bb30bd987ecc1866163304998252c3a5608ab0ba5856b419aa35d70ede87ef43f5a0ae3055782254139a1f3917895e8ce134a6bd10f9c82abc6bad72338ed685d8c6bae0bbd0bde9af4cd86709750f7e85a44d066643384c189abcc8d2085132d45a0ce3ffe09dd38868e5f42f0e08470bd98746c1136163305038201c11561ed50ad68333466856bd3857887ffc2a7e49d3055f9e74c13ba2d4b1cbe87f4c2f660c730b19822ac734d79d384d29af44d6a671d2a4e9c2654452171d38b9c831baa3a71efd0b48832d283a7080104d2876b4165217290ec7824042e020c6d0f369694cc08615190fc29994c3e7217390afb82fdcb2a67783044c827744b52172b045587f4c2c660ab30ae587f2c2c561e6b0bd9875d4eea66b5306475dd4e3ffe1fcd04ca8eafc50e63cf51dc55ad4e2f1a39fd11e48ab84647a1dc705e385f1c3a36171b044d9554e184e08a70e9385becf06959538f87825d43dfa169139d48280c180678691357827741132279b2bc882fcacca768911af282774da215a5384d287e942cca156505b28e02462162393058c877ac9506163306478265467e144538ed685d8c16da176d05c185e0c2fc61fe3044b82a5c3e6e0cb70f278317c3fbe166d067b826bcf3260c2f25c9d2a0c137e09951d5f8cfc42c561e2b0b1987f4c186616730ed9820cca05979938a8c9414413ba710d0bc387e1c108e0c470e8d85c6c11360a9b043d833ec160e158704bd8329c15b616270fdd8c8f4c52708010b7885694862617d30fe985acc3b6615f30aa587dc42ee20a99064c8335413a20ac10598826a42b5239c5067487454106209c30f44857e43bf216890bdc82394800216630f4250c4e1002271b302482a6419321fd30ed48e7144a7e098104df85ba4f5aa166eb889c26943b5a17630fff9df8c16da176d0bf187f8c112e0a970f9b832dc3c9e0c5f0fef859b419ee09af059f859d4ffc678130a8c87e143e725051159e9448af0270c2f2c09c7ffc950609bf0fe682654135a2be119f85ff8e1002086105d08ee9c130177e38400826943ffe59a30f3282e9410ca61e305228339c11ae1e0f0e8f85a7c2b3e1f1f053b854bc2cea0b850fc28d4dcc5da6e6338f1c218417420980b0f1c26943ffe42e30e9485e9c2f2e090f0b878263c2f1e15b70efb8223c170a1f8535a1859d4fcc542e38ad08ff0cb9c70af12a7182024181264ecaa71d7d8c3b2e0c770bbb826dc2cee15a70ebb825dc3cee1da72d0c9360abec709a505c2856143f0a63630f5387e5c19ae09d7051b854dc3cae7e6305eb58d8eecc66d630b0b8237cccc56d63acb187f94161e151f0f6f82cbcfcc6155eacb1d098c3f4e0ae70af38745c3cce17e73f31cd4dcc5da6e63840091cf43b59766385788282485296663857885d8c2a9a1d4d05a68578c3b9e4a833b96822fa84c7) (ReplayFast.packedGroup 6 0x1ef6ba23c2004134a1dad0fff9dface4767dfb059485ca43e5208a90fd382c3c3b1e090106368553c2da60c453083830f43dee5d150f878af344b52172b0f95822ac19560aab0fe9830cc2c6609330e99831cc2e1615cb04f5822cc17160acb05358206c2f660b4b0b458592c2ee21f7105988274415e215a50fff9740c173251070ffb877442e2209090f98858b42e920b49060798c1c16aa5b07049a874d42d6a0acd12b182f64178617a305fb875e42e4a081904629c86499055b078bb185ffc2efa0c9304a1875e2c60f09a50bb185ffc3caa1fb50eda877542baa23e505098314c2ffa0863045c879e43ec95107a80385692c20f15a529fd82754ef062bcd044c8318c14c61ef72e8182e644b52172b0455832ac15561fd30b19824cc3a660c730b85827ac2f66168b0b2585dc43ee209d1200387fdca00f15c50b3496732800f0af104d285d8c2ffe09430ee8879e4142609090b298314c16921f6539fdc2f64117153fb84d287c3cba2a5e9abefdc2bc4134a1dad0bb187ffcb4f61dbd05de85ef43a2e1edf0fd6829b415c609e3057f85b4c188a2b3d23bd8e5f45a96271b05d985ecc3f6608730fe9830cc2c6609330e9985dac1716094b0e95875ac1156174b0f75856b4135a08d5066a8318c14c60bf5059187d0cd6b6153f04e6974543f12775b0be751dee10020c3d0be7974542a7e69bd04d9831cc2b96517b3cbd858cc2f660b4b05aa8765462f626fcbcbdc2bc43ffe16cb04558a69c2c69517b840082bc43ffe1e550b8a82ed4130215910f10824242ee216cd1e2a569ee134a5e3b385d85594174a08650ac287e14188a20632076828fc132e5d150f9f957b46a6e25a90b9587cac11561fd30619858cc18e6176b04f582b2c10360b4b043582eb42ffe58bd3f16859a448063143335d9c6ec147a1f9d0aca8307416aa1dc3067e874542f3a3ffd0e8d8591ae3771dad0bd6858743c3a091d19f88748c2c6a16930b5a978f2cd7708010578876b4175a17630fb187ffc2d9a0acd04848a15414260981042985c543a260b550b7e8565443061f6d050e83072e17709a50ad287ffcc67616d305b28e024147e099714af9016413d6162f04f787f4cba2a1db3209d9520ac6772b3d13918a1acf4d20a3f04cb858bc2b4a5d152a4187cfc4b5208ab3eec858cc13de17b3209dc57142cd265ccaf1dd90ecf53609a50ab28311440c609972e8a87cfcd47725a91a9b8badae47709a50ed685d8c3ffe09dd321d97f6c3f4e1d17281d8265ac87709a50ed685d8c3ffe0b0f0f6f828fca07716d3301dc3114567a54e91d6157f6e10021dad39ad903b4fbb60b290b948763c12020c6d30cd87c3cef060899254d87bdafbb71fff22ed9aa6c567a397d16a5891c42f6545db8400826943b5a17630fff87eb414da09e3057f823bc2da628ad100e977ac567a0c6305318e5f45a967dd905d987f4c135a0c330bc585dac76e20b8b04a58235419aa0bf5059192a6c2f9e49730bd283194eeb6171504c0832c416420c05043c82262eeb70801044a894b43d8208990ffc855e2d6b708010b8a9a6c2e6b709a50ed685d8c3ffe1fb93f2d875b43f5a0ae3057f85b4c188a2b3d1cbe82ecc10e60c330e99875ac3dd63f52bf2dc2004134a15a50ed687d8c3ffe4b9b334d82ca42e52090106368553c181e16d306229866ca9061f0f0ae29de0c579a089906318298c3dee08230b21931a469a6178704238311ce7360b130e8d8226c1536087b056d8589c3f764b350e8952e6ee936739b8400826942b4a1dad334d82ca42e52090106368553c188a619b0f879720cef0615c5044c9ca6c3ded619b84d28275495365e9ba38d87bdca62259530f9c857dacd374a9b10319ea6ed5365a9b959e93ccad5374c9b04d252a6e48064c68b94dd31a42f0e08470e8d8226c19f60adb3a745326e3f4a521aba4dc5694144a08e50572822942e4a1f25260d8818c8e36521b159e8b52c3fa616ab3e4190c6c3e7e21c304e751c6e100209a50ed68240418da1ef705fb85ce4a621431b8b7887d8c3ffe521b159e8e5f4176617b30619858cc3a5608ab0ad6833348c361d1306138249c3a361e9b0f6d85b6c2d120a913ee65186e2de20b1326b4827342a4e1e8917995486e134a1fff066982b4c2cca0b6533395306e2de21f63263485e1c108e1d1b044d822ec2a4e0adb0b9d8589c2d121d990e8995fac9ad25c82bbf5c2e8cabd557eb86488dea2cfd715cf06478d75af7d71fff0639825cc3fa61d330b9585fac701209acbef5c31442d115deb8fff856b4567a7dd8baf5d8164130555eb860085bc4df560a410408828443f4e1d1720f58d75c14cd41eb8a8c85af4a6d67f6b3fd5826942b4a178d1cfe9c1acfa9a2ae10bf382f1cc5da25a90b8d822ac18f616330bd9963ac170a0b670ae2859a416b158eb8ad29f7643ee20b6704e88270c2b8a2ba2bfb5c26942b4a156505b29f0b480b2081705b385e3473fa15c50b349f53416b1536b84d2876b4175a17ff0fff8799ca0d60cd3056987e942cca156505b28e024f85a40591b22999cc13d61deb040b82d9c3fa616330bc68e7f413861db30aa587eac16c61f7105e3827442e361e47383585f9cc7ba0a3d0fce82974183a0b550ab487454632a179cb835c25d45f6d506bb889825d45f6e7fabbf168205abf577c2d38b65beae18020bad3365858543c2a09150a8a82c3c3dbe0b810b769f6ac2d7a35d70f675f6ae134a45ab0f678a57cea4a1f39199182cba8b5709a50a8c998ac165e7cab0f3285594174a086505c290b8c16de097504e191aacfc5a0b5ea355c57d42f1a2561248c82d8c13061dc7057e8746cfa557cab84d287d8cea56716d3bf182d7c12ea178d12b09246413060afd3e958746c2fb6163b0ee382d8c3ac609c30aa985a8c16de08e90e8982fbc198a1699257485ebc18727be929745f4ae3ec60a8706138ec943a25752b84d282d9470127c2d202c827ac16be0b6f0fe985e3413861db305b187dc4178e09d10b8d85c1c3de9662b84d285694664662ed25e5960ac16ca))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a50ab282d94f85a40590fb88327c13a2178d2a8c5b7de134a56f70eb782e1442fa1f71159e8f1cc17a27dd90639825cc4dfa1fd30e9982d543c9617eb33d29f95aadef09c314a1859a4e2260975365285e34193e53cd0ef79b3dc588a65f11f5a5b3de5086097aa67bc3004175a44770e94832a415521ea9048785c3c131e158f0bc7826943ffe7577046985b4c3f4a156505b28e024f85a4059290d8753c13d60a8f0407827743fa6178d0ed98ce8ccc3175778ad2919dc13ba463739eb827dc3a9e169905e9858ec2a761d1b054d8309c3f8e56773f1682a3aacef1f630bc6888828cef5d372d9b8753cb53609a505c2856143f0a080f1102827dc13866e690b5e87f1c7a121698a23bc2bc4134a15a50bb1912dc3c9a154d0ea682d342c2e0a370b4785d7c11be0bbf0af18bdec2e5608ab0fe9858cc2fa6162b0b5585ecc169662b734db8badc52fa1e3f0fc2831143b9e41e70ebf5a6de2b4a09dd1b3d9e9a43b9e1d7f05e9992dc18020bad29e69be8cfe5a1fef3f36875046dc60a190b0c82874700162b784d287ffc11a616d30ab282d943afe22ef2b91592de950608bea25bc2694abae1e170b1b87a3c153e1f5f066f87efcc26e4f370ab29aa6a9e6f71372e9b832fcb66e53371aeb82f3ab66f09a50ed685d8cc0761ffea99bc569416fe0bd30b5e9a332ba6f08010ed698f5cec6e0cd5046a858cc172a17950519826ac772d713784ba9a8ec127d61378ad282774e7ae0b7f05e9918dce46d76378b39822ac3bd67d2ca31bc26943f0a286b14af82d944e45723784d282f3cffae7e2d065f85e34d94a0975049f98bb44b5208ab0b1985ecc806e0b850fb78270c805a0b62a01bdf76497ad7fd784d28559416ca38093e169016413d60cbf0fe985e343b664bd799d19cc62e7af09a506229c55ac7af154b05a587f4c2c660c7304f5822acfa5955d78400876b4e3ae0815060a8247c15be2770b8ebc30042de209a50ad29965c3c820cd10b6887e5c19ae1537246b879942aca0ba5043282e143f0a0c450eab8295c3d6e0bd31b029635cb9c61669330c85e34d1ad58d7b8359a35efc5a1fd6a46bd7eac3fae7a9b04d28569413ba71570f5b82f4c2f1a7d5705b28acf44e46286b052b9c1ac17ae59a312d49f764eb2d7d5794af8295ccf2e706b0fe982f5c3b66154b0b9598bb42ee26e570fb85c55e134a1fff0b6989c8cf4d17e578ed6824744a596e578400827546a6e7a690f5b9d15c13020cb10558874842eae1fd705aa85a8c2f1a1d150eb18ec7c664974578400826943b5a16c10fa082f4416aa1d57052e87db44b52161d0b329f0b4bbd21fd70f2b85e34ab2d67978ad285aac13d67a691c0487adce2da0bd30feb9c1ac2f1a0bd73ba1960e4eb2f1d572acbc59a4cc3165978578826942ec61fff38e3859143c8a09450aa282b9c2c1e151f0f4f877c42fe216e30ef19705c11a616d30ab282d942cbe52170b5e93c5c2fa608330f1987f4c186609330ed98552c3c561f6b0515875d43ffe4a83044f8eafc3f9a53cd3f968248a9e2f0801060082eb43ffe781725418227c3f9a09953056857bcfcda5ee70674828642c321daf230b826043a8217150aa082d542a36169b0aa58746c3d361fd30ee38291c3f96162b0b55830743aea7fcca30bc2ac43b2217710b90876cc3fa60b32a90bc333c723e387b04ee925cab82f09a50ad29605c3f0a0c450b2f82f4ce9857817ae8a85c7ab02f1fff3f7385c7c5e7609a50ad29e79cbbce0ccf04ba9b79c13ba0c3d1c3d8597c3e72173905e9824bc3b5e26af0f7e85a4410a251ccaef3d979cdbcf297d0fff8752c93ce0b4ab2f3c27748bcf2d432e8a5e79e3ffe0bb30bd99279e186616330e95822ac638541e785e991ccafdcf09d5277357b9e2bde08193f3653b9e134a15a50fff9259c2cbe0bd33c119d30c89ce286b04ee85aac44361fd30b9c85cac3b5e09ad35a987f34113d44e7ba61826943ffe556716a5925cc3fa61f390b9c85aac125e1daf175b826b4eace089f35a99c4342f0e1f8704238746c2e36089b067d8549c194e0adb0b13962d2eacf1fcd0fff5559e2fa615330fe9874cc2a961dab31d25259e174658670667830f4c44e1dad0fff8b52c4e361fd30b5585dac5d6e09ad223385eb44b6a174b049987ecc2dd6177106318298c3fea1f1d059182014113144678ed688db43ed95867840085ffc3ffe151916a19729c13ba7a690bee85aac3d561dab1c8187f4c18661d3304e8876cc1916084b0b95856cc3e1615330bb88dd24135a0b310fe69720c113e510705cc855bc117226f30af7876c42a421e2105ec877f47d6a151b058d87c6c60ca1d1b0b8d8226c2c3215a30663825ec2c4e33010f425729e2b4a1dad0fff9889c5a961fd30b8585aac2ed62eb704d687f34b9060b992a13931a42f0e0c470e8d82a6c10f61fbb2c9385eb44b6a174b049987ecc2dd61f7106318298c13a20b230b218550c17f2156f0bdc8571413f159278400876b42ffe1f6d14968f4b41696174b33b88318c2c66093305118797415160a4b0fd98d0b46e9217710f109cfeac44f1dad0be9854cc3fa61d330aa5876acff8d54278ed687ffc5a961fd30b8585aac2ed62eb704d687f34bf8e7fc792da8e1aabf8f08010ed685ffc1696174b0b19824cc15160a4b0fd985bac6e9217710fb88318c14c608b904e89441c2ade26f30aa182c8c685a67710f2e8788417b171c78ad2876b4e88e08d304f282f4c62020c270b138746c11361f1b27a38acf4f68e1d6d0e8b87b7c15fe68c70a9f9331c7d6a17cea663c30f472fa1fb3049985d2c11aa6b5b066a5a31e134a09751f5a85f3cdce21f390b9c82abc928e0c6ea7a3c2694188a2063051f8265c7d697b478400826943b5a2b3d13919b91c828e1fa705878240418da1f0f04ba8fad43dee471b298887ce42bee49478f7e85a4473ba08513b545051e9e66286b3d349991adc8f77832d239d494aaba6647851f8265c7d6a162ead23c20043b5a0b290b9487e9c161e154f362382264988d6c47861e9311e7d6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x983056385b1c3d8e171b044d82a6c2ef617070be387bec2fca164d0fb182d8c2b260c2505188f31415e969df9c378fa0413320ad9375c9ba2283bf087504d287ffcd35e48491aeb85a342c660a8d05af8302c12160a4b0ef5825d43eca155f222f82fbc18e216a30eb18d1543e1964df84d2856943ffe6a9f043a91a7c9b3e09970f5b9a6bc909235d70b46858cc151a1dbf0b39875cc1816090b0525822ac3bd609b904ba854a43eca1f3f05129117c3c3e0c7118c99f97c13a2485f0be9878cc3fa609330ec58562c71597e5f85d687d8cb73e26b50ead82d6c3a36171b0edd879ec2f0e2da50e9382ee419d20a8518228568c13461643060e8744c3efa59a4a22fc26942ec6308504929487a90bf15a50fb182744146216312a978746c16f60cfb0a9385f94184a60590ac996692b73f0af104d2833c418e217b1043882d843c3e74190f12918229b3f0c010b788569417a66e9f066882b442b4a1fff1aeb85a34151a419f8feb854a4f0de0cf0b74fc56942caa35d70546826e48299469f8ad282eb4c53e1f62b54fc5694175a1f632a4f98a7e10860c430b4b82adc17fe0bd327088258aa93f0c010b7885694813e0cd10f5b82f4c2caa57ef054697c62813f0c010b78826942b4a691f0408830442e12099705e99a6bc90921633052587d94144a15a504dc854a42aa2085b0b2d8bf742e361e9b0bbd8271cebd5691f9fe182b8477c269af24248d75c2c660a8d06058242c6326414d31508c27c3e7e09830b3e8e1bc8cf23e80a90fc2664fbda0a12a10fc2bc4134a15f311c987f4c158a0c7311a08e1a2883f1f630a8d87c6c3a36089b06638589c52c9601f8ad287d8c18e22fa906788744c3f8a706eabf7cff0cec2167ef8fff876347f862b3d24b95afbef3de1f0ca5f7cab8445ca5676a9f7c2eb42a7a08bd1a3983072bbdf22b326545b7be630a1f62a6f7c7f1c3ac575ef8642957be73aa1d62b2f7c7ffc3b1a6e18bcf7c5c6c2d0d59ef8b489fd3ad3df1fff0ec69965ae3df16f10fb1822ec198e0b590f418324414063614bb77c7d8c3d760c272dda51bbe2c86167d0b4956bbe4d221db2b577c5bc43ec608db06138229cb7a942ef84d285d8c3ffe0b2d05168284c2d8a1d430f3e85a4af1df1f630f5d8309c564a1538b877c2bc42ec61fff0b168b822fedf1dad0bb187f0c1846776f85098790c3ed9676f8ed99500c2f657b6f8ed69b5a42ec56b6f8ad287d8c3bf216f90ae18c18c2f717d6f8fff831d43e7d6d6f8bb187ffc2b5a3e9104d6595be2e7a0883068185c0c3c7a28e2a4b7c7ffc2d6e0b8d0acb585be2ea60d0ca0b7cb44c3ab57e6f8ad282b94764250cd046d82b6c3a36089b043d85eecf8dd6a6f860087f6c197608d90bac87f043ed17c6f8f188270c2ac609f90b5185ee2a8df15630fad87a6c104d786f8ead9ed343a36178738865c1be180216f10ad2828c42c6216890f9285f9419f61d1b0a8d8b69419421540add7c295411196baf86008569413ca0be518808309c2c4e26b50e8d8226c10e21d5b043d87c6c2f76654d0aa05a6be100209a50ed687ffc3f4a16651c0488e4c6c8a09eb0ef582fac3fa61633049982bcc2a9609ab2424965e450d60a99064c913243e5a4cafa25787b0410d23c1f0baa512be10021dad04c0829a41642089d0baa542be15d266a9064c502be3ffe098d281657cbe3dfa1691321953cbe2b4a08752817978bc2caa594f3697918bc136e15b71aeb900bcf4d216f705e99360ada5f0b0f0f3b8d75c7009552f84008300415e216f10a8d8236c2a82168905108752413023ded0484578be9c5e6e2f84ba8557a9c5f16552ca7918bc12ea0976a317c25d4945d7a2f9496823543b2a474ea517c20043b5a3be1261785ca43e1e778306708d792985f35d738178d4dcef06402f3d34827745ff265cf2de75c0be19c209cea817c5aacf79a09aaa017c76b43ffe353731768badc2b5a09ad1a7e87f4c2a963cb6ade7c20043b5a43cf0b948553ca75a35e4a1e7ceedcfc5a0ce105b08d7e4cfd6178d1dfc5973e2b4a0bd318809873c2a9e1f3f2d0c8c50c2c5d61cfb76787c3c6bae314304e75bb3e6a6e778312d4820043b5a3ef50b948c50c6bc96acf8aa582d2c3fa61633045587ffc14ea6b0eae67c7ffc14ea75aca667d533c45663100aa67c56941372375b15845e33e42aa774d04e196f2a919f0cd10568833c2a19f4f4f04d25833e134a084520e65fd3e3dfa1f591b7e8bff29e9f0c2f0eff8211465f9674f8b269b2928e9f08010ed6826043eda7a691eab5cd3e2ffe7d4f1df085dfa869f09b906275f53e77c217ff042782e7c2bbe15a50bff85ae4a49d794f9caf82692b29f17ff0f389663c13fe1f170b9b8213c189e0b9f0bcf8577c3bbe0c7f053f85dfc3efe7a0f0aff85ffcc49e524f9aeb820bac49f0bad0a8c9313c197a1d3d28565313ea89e314326545513e134a17ff202785594170a0aef0bff9813cfc5a1ebeb027c5e34b71d404f84d285ffcbf561ebf0bc696e3c15de7b8f05b290162f71f2b3d25c756e3e42aa402d3ba652e3e3ffe5deb3eec826b476e225a9358787f4c3b661e4b16a587dc4fcae0bd137d05663e77c27d0f334793a3cbd1e5a8f0b6f85f7cea1d5e8f8ade823fcea1d4e8f85228267c10be4cf6b347c343c3f1e094f267b56a3ea51e1e0f05c78593c88ed528f8ad282eb43ec67a0f39879423cea1e17ed04218310c2d2e0ab705ff82f4c2d7a402d04b15423e2b4a0bad0fb1877b410fa0c7d058b874dc2dfe0bd30b5e82a0c40060cc6b587c31cc13d63b56b987d0c3cea1e35d70fe750c3e6bae0a2ebe87c263c2d3e17bf0f3f911daea1f16f10fb1933dc15120a450ea282d142e8a16e7056b8783c1a1e1d1f058f85a7c2b3e7a0f0f2f9c83c2d7a420ebd07c26943ffe16d339eb96cdae41f15a505d182f4cf81d420f9aeb82b3af81f09a5220796fdcdfee0acf0fc2918dcf7ed440f8ed985ecc3fa616330639827ac115638093e9691c64d19a0c9eb7fbc2694b7ee56f736fb875bc170a7bf7959e8e5f2b7ef) (ReplayFast.packedGroup 6 0x1deb060d85ffdfc42e1215290827fc3e2e17370bcf8777c14fe1f7f315f857fb4a4315a50fff82f4c147e0b7f04cb827bc3cbe16ff0f5b82ffd5c82168d0f189aebc3b7de1218ad285ffc189e0bd30ea77f886180215a505d6b590528420ca90f548219c10ae0d0f0ac787e3c129e080f0ea7854a42de21f630fff8270c3c6215f9043d831ec2cf61d1b0b8d87a6c11b60c2705ad82f1c190e0cf10ab1ab9042d1a0a8f048687c8c2f6216f51c928744b284316f10ad287d8c2ffee02153e087514168a0b1f0ecf85e7c14be1e5f3886826e42a5225130bc3780862de21f630bff85d343e9a0cdf043f829fc2afe0b7f0fb79c4342f0e09c30f188746c160e16f4d3e0c30042ffe1fff79e0879043a6e17370f5b915fc2d1a3fc33b1b7cf062ffefdc104f782d9c15de0cef05b787bbcc299fdc18ad285ffd1b821ddf041f828fd9b831529784063706175a1f6364e08210c18860a43057682ffc2ac60bc70b8d878c43fb60c7b05b09f72393830c010b78856942ffeb6c1040883044162e1f1704cbb7404e21a15290bc38746c3f361551043a905348e31b6c18ad282eb43ec617ff0fffba3043efe0ced0f0985bfccb92152904ba91c642d1a1e3104e185afcab92c2c10ee2b8e0385830c010fff874b5ce821d5b05ad87d6c3a36171b0f4d876ec13f617070ec38209c179a156304fa85a8c2d2a17b90610857e3d18315a50fb185ffc3ffe8b410aff854a43c6209c37da082f143b8aae410b4687afdce821d5b0fad8746c3d360c2704138744c3e461562f3a0c33c43cc20b610bd89d063f6831e3104e18b44c175a087b0efc85a75c7018b418ad2826e42b4a152930a682bc4134a15a50bb187ffc3c62ae412ae48f44dbc823fc30bf2828943eca1ec504e28242414261d490f168214c3d5a0ccd04e6827544e261d1b05cd87b6c2fb60b470f3082d846eaa741927b685524a6da5824ef20c2694118ace410fb26b9067f863b56e720c7ffc2d1a1dbf20b796e7bac830af10b78826942b4a1f630bff87ffd07021d4f051f82dfc132e09ef0aff8797c2dfe1eb705ff93afc2a5209b90b4698a843b7e1f3f3eb7878c5c0823d130bf282314178a1dc50fb296e7c3ab61d1b046d8776c184e16890e89875242f6236e104848264418a20b112202879bbc0830af104d2856942ec61fff0512823943eca1ec504e282424e1de0a130ea487ab410a60ccd55c089c4c3a361edb0f3082d843ca27dcd3a0c6ae063ec628d5184f8744c13061e930fbeb8e0616c2375516728d64b070315a50bff8a0152b020aef06778755c3ede080f05b787bbc1372c180cac0d2bfc2b4a0bad0fb1aba0411ca0ce50572b120593020a431f647260618020bad40c0a46043d523ec8c8c0c5ffdd1021f1746807060791021ffec0c0c30042de216410f208334415a28680d740c30042de22a917d40859043c820cd10568874dc156e8681a17f833c3f5030af10b7882694175a1f630bff87ffd660295010f8487524adfe09090f6287d958902b8810bf687fb4108609ff275f82d8c2d1a08270adf87a6c2f621e310fad833c389030bad0fb185ffddc01b8818bffb02051a02e8818fffbc20591034ebf053a90533e1030c0105d6858542a2a0b810b769392381030c0104d282eb42ec617ff0fff82aa42d521ea906279effc141e570d0492826642fee0a133b778e14c3d9a1d1b04478331c3b8e097505b191bbc1305b3018ad285ffdea02dd01418090d3d5a0183018ad285ffc13721f7eee80c56942ffe09b90f8b6b4062ffe3be14680c777c7095f5018ad285ffc137209feca80c5bc42b4a0bad0fb1a24041086169705b18771ca19a1d1b0ee29bca312030c0105d6bf80419521ea9043387e3c3f0256ff62007f806175a1f630bffbd805dc03087d063e87dfcb6320a82fb00c30042de215a50bff87ffd480217e505e287715c4020a4104088304414221f170ac085e049d7e168d4900d3634102de201860085bc42d1208db056d85b6c3a36089b0f4d8771c108e092705b1897cc11f20cf90420b1003480364ff0b7d710062b4a1f633bff8236c19b616db0e8d85c6c3d361d5b067d8771c2ab609270bf28758c16c620a50e8982be41146167106785dffe2de215a50b4487714dbfd7bff8ad282ec4bbfe1e7b0e8d8756c19f61dc72d7f833c2bbff0bb104425b7fe2de21f630b44830c42df2087b063d8746c2e36095b061382d6c178e20a506788758c16c6167105618ba12adff15a505e282b0ca19a0b62ad7fc5f9415f20b62a57fc78c4e63172ff8f4585e2c2b720c04a17fc756c3eb61d1b0f4d85e1c184e082712f9593fe113617c71cfc5e3fe134a1fb90ec2833142b52427f04ee8894c153216330af9877cc3fe6239306058242c165608ab0ef587f4c18661d330fd285aac1716094b0eb587d2caafd757f968987e6aaaff69df1fe1945fa8aff0c010b788569419a20ad1055b9067aa2ff1dad0bb187ffc94fe75490f568794c1426171304be85de43eda252d0aca85d5294ff445f0ebe855f416863784a13fc56942ffe75bf0f0b858dc2b1e0cdf043f829fc2afe0b7f05e9826942b4a1fff0b2a9a6bc9092163306058242c14961deb04dc87d949d7e0a8d0b46832fcce9e0975049f9117c103e16a31baa8c1cc3ac575bf8b78856943ec617ff3b5f87514168a16e7056b8343c163e179f0f2f82f4cdd7f09b9154f53afe7f864370bb5fc5ffc857e09ff0f8b85cdc189e1ddf0fbf857fc709662bf946a932a2857f15a505d687d8ce17e1ded05f6821f418fa0b170e9b85bfc17a609b930e65c2fe180215a505d6970fcc9be1ea904338215c129e1d4f05e9826942b4a1fff34d7921242c66167306058242c149608ab0ef5826e4d3be1f650b3e828949c7e4f2f04ba82a342d1a088f05479117c141e22052af79ae329c7f1fff04c182b1c3d8e171b054d85dec3df6423f054685a344ac20a8ea11fc7ffcde923512ae1fc3004134a15a505d6858543c2a1515051f82f4c83be69af2424858cc1816090b0525826e42a521f6505129a77c2cfa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0d105178299c14ae1db70b26985348871f0d18b5ea4785c1a227f90ecb7834781a2a0d19bfc8769b81a34a8329d6855dc9b068be135678e0243aea15eb0ef5830cc2c661e2b68f065d46134a15a50e8b854dc2b3e1fbf047f85f3c2d7a1eb91fe198bcca75a81e105b29360ba6a315a50ed685d8c2a32e55104b68204c122e1d170f1b854dc2b3e1fbf047f826e4f81a17771fe1ab783caa30af160a887824148a08e7057387d5c19ae0a9f0fcf8217d62a27c0d33526c5462b4a09b93e06831dc7f8655d6e0a8fd9443c9a0a17061b87a3c3ebe097f6450b27847f8667ccfb28c2005a4a21e8105d387e9c172e1f970f0785a3c149e164f55289f034b549aa518ad2826e4f81a09b71fe19beaba4a33fc34e288339c11ae1d1f0b4f8317d78a3c8a133e6b278338a3bc111df0bf2442b4208010578826943ffee7910b4082d44181209a70f9b822dcf81a15970fc29c9443ee20b650f9c876cc2f661fb30b2b87f4c2c6609330b55822ac2e96286b0ad683354199a1d153276b0f84a3a66ec9388679e47f72215e10af382a5d9141fb918ed685d8d4522d29105b68760c170617830fc185f8c112e086d3e068269419ee1f8546c88275588227e1104ee89e6c730a4972c6c8c200415e216f104d2856943ffe0b3f7b0882774e21a17870fc38211c3a36171b044d87b6c19f61527065382b6c2c4e323d508899fbc92e644530b3285f4c14660b990fe9858cc3b660af30af985cac2ce61f71054c8274415820a693d80824243a92162d0b4482ab42f8a0c91176a74a46ecc65ccf645078a47d42209a4d148c560c192e81e121f87f247992294910ac18325c116e17df6a48732462bc209a70af382a5da923f21164506524615e215a15c488302412ea7c0d32766e2463b5a176304bab684416da1d8305c185e0c3f0617e3044b821b4167e7c0d04d2833dc3f0a0801057885bc4134af61104ee9c4343e0617870fc38211c188e1d1b0b8d8226c153608bb043d833ec160e15870a93825ec194e0adb0b9d8589c3f76323d5088925cccfde4453314985f4c10660a330b3287f4c186616330ed982bcc2be61e2b0b3987dc415323abf04d482b04137e0a693c1a9ec043b3209090fac875247501a11184d282d942e7271131dd3859bc5a9678350fe9826fd1c23162b1d5f7d846134a437105b285ce4e226166f35a9826fcba5a5aef1d5f76847cbc275ad64507a846b432353705b28a1ac805df211e4f085f4c14661fd30b1985cac2ce61deb17bd91c6378231d510f538275c146e0cb70ad08269503c21d970b26915fd13c20b653ca77104616ca1f39159e9b0cc135dd81185b29a6bb30233fc340f07a046134a1d852824720462de215a50fb18546c3e361d1b044d822ec19f60adb0b9d8589c2fca17250f92822943b3216892bf58744b6fc371e3040075f863b5a17ff0b0e87db4572a0a3cc3f0c31642f320b1d05be76f8670127636cdf0c20043b5a0815060a82d5317c31fcb3de6830ab67c30c17041b859fc3aee66ed3a8770f86134a0c5705309c9443e72165776f0c25d4be5dade18ed685d8c2ada0c130acf85f3c14c277eaf2f0c2bc414120ce7214a6178793c235d6fcf0c57843d4e0ce7050b90d342b4da9e197ea8fad393c36819040062786ec6e56092e9b6c7868afe1d96e8f0f87843ffd91e1867082bdbc3c31fcd04ca9fcb467e181e18fff87634b29dbee18ad285ffc137216b904176bb863ec60ad50efd82fec2ff6d6e18e8d8226c15360c270b6387f1c67e5fae18a8cbfd85d5c265ef053b7ab862ffeb2e14e708569417a6d2e0d970e4b85a5c365ef0b7b64b8745c265ef05bb68b8705c265ef0ecb60b862ffea8a16450bb38539c365ef047b7b38799c2c0e1467073386cbde0af6c670e638501c215a50fff876342d1a1da70f3b826e46aa244a5043a9aed331c315a5055e826e501c21fff0ec685a343b4e1e777070c29d48819a0e1bef5858e381c365ef0fbb60386cbde15b6ffb0c3004175a1e713c7faf58419520aa90f548203c3a9ee1210b2a85934134acb210ab282614141efd6104ee85695ae42152905478881418e216850f3d8746c3ab6087b0ee3a5a83fac31e31330c6f5862b4a0bad0bffa12852ac217ed0b4b82adc13fe0bd321f8655862ffed6610f8b85cdc2f3e1ddf053f87dfc15de62bf0b2a856942a52c8a104d2856942ffe1fff054685a359642384b0f5f826143c6209c37da08287c3b8a16a32a37b9d03acc315a505e9a8e8410ea15750b7887d8dd742c2617230875142e8a16e7056b875bc2c9a3ec90f188270c167ae380e130c5bc43ec6174d0fa6821fc3ede35d70546878c413864aff0b7a9c434784a0b06f230c5bc4134a15a505d687d8c3ffe164d5bd082c5c3a6e0ced0f09833bc6baecb210b46854a412ea09850b5f8307c3c6209c3063885a8cab9215636160834248c19b7a19aeba728419060b3d388685e1c3a361d5b0bed821ed0342414cf5d0c56943ffe1de70aeb82c7c19be0b6f1aeb82a35d541a3a18b78856943ec6cda10ea282d142dce0ad7058f9bafb9b4365c905d6b4a842c7a0b3d6d50830742f0e0a470e8d87a6c3f361d5b0bed821ec2d3681a11baabc686180216f10ad2820441822dd010a948554303430c010b788569419a20ad10b68876043aae17690a94857e43cc60cf0cb50c78c413860cf10ab187c142bf1faa18f188270c3bf1daa18aebaca8416ddeaa18b46bc20416be1ee50af29f9bb6543cdc10ad274a862b4a164d41508575d9b820b6ec150c5954afde9ca1257f87dbb39430c010b7887ffc2d1a457f1c258204418220a110ac085e05ba029200c250c28fc132e09ef0f5b859551142a8a18546b22867f8635d6c450c26959642156504c28787c2b4a15295790bbc858e42172b0fe985aadee41ef21e790859cb5e431deb6790c58cc1356f7219435a1c85ae431fff0b468ff0cba6da7218f189aebb8e43bb214390c76fc3c62eb20dd90c7ffc2d1a3fc33e967ac8618e2416f067872c86d35e48490b19859cc1816090b052582cac1156) (ReplayFast.packedGroup 6 0xa9898fffb06243d5ab4890639859cc3fa616330af9b81c38313172b045587f4c2c6616ab05f997a53dd1309a50ee382f1c3a36171b0e9d876ec3cf61fdb065d83384700a1e517dd8a81c5c9120b6f05dc87da42f5e1d990ec285ce529e20b58f144c7d8c3b8e0bc70e8d85c6c184e17070e898330c19e9ac898e8d82a6c184e1fc72b3b6d22615e216f1404487ffbc9131dc705e385f1c3a36171b044d8236caaa598898ad282b943dca3b21286685b6c46ca5676e844e2c243d9e16bd1c02a7c23811326150fff602262f9a162d05868814412119f098fff879dd6e12aee140f0876351fa1b7098546a9c242dc2e709dbf09c75b4e1317d3051987f4c2c66172b0b39877ac2f1a38093e9682d7b161315197704856953c121e77608482d7c189a15290fb1b56c42abefbb1503889584923209830b7e9f4ac3a361f9b0bed822ec19f61dc70fb48758cacee155305138249c2e361e9b046385b6d42121d5919768580b42139e710b017042655221fff0b46b56c5f412155ecf04fdac53e61ee0984ee82af56c121e7105309a7bb6c131e770ad2854a5ab62155f7dd8b6825f41362ed64f0b8a43b4130af104d2856943ec61fff054685a3416be15a1503882dbc3b0ad9314f788584c3e46cbf105528280ddfe2c1f10bf28bf742e360cfb04ed82eec3a360bb90f3d82a1cd5de6b8d0f86834343d120a3106488552417de0b310be685544199a1ead04c885cac3fa60c731eb28c513dfe315a50be29abbc3a361f9b0bed822ec19f60b070ac38331c3ed223910b418756465da08f135f78336b97e309a50ad285ebc2e7295f10462823942f8a570d05f7831c4b6121f0d0e8d85a1c130e0cfb0b8d87a6c17761d7b17d4657c62de215a560f885c6c19b61fdb059d832ec3ed21d9905ac832442d1217b10b52824b4191a17e51c8982a1b83e315a50fb182bec2d0e616f0bf267bc62de215a50fb1a6dc5e1e217af727885bf43a260c2705138589c3c4e09270e8d85c6c11360a9b0f4d85f6c11760cfb05838561c12f616870bdd87cec2db61f6905dc8766529e217e505ac8324447221689047887724161994f1ffd885693c9e3b8f10b8d8231c158e16030b416e3c62b4a1f63059d8289c3b321d130fe29a9bbe1e309a50ad285d8c3ec6d4715d388744c16260cc30fe2a59c43a3608db0eed876ec3cf60a87045382ee51ae2168352b882894d71a0bef149293333b6e33c110af966dc6134a15a50fb185e942e7217af6a38ae9c43a260b13066187f152ce21d1b046d8776c150e08a752b885a0d1ae30ac70f6385c6c15361d270f7d9e0d34ae316f10fff877f53ce2171b0b838749cd4de1ef5067a8b12410721fd9066685a24a19a17b114f08558c2f9a0bc31ab187ab33ce316f10ad28216c15f617e5051c8329475021550cb38c5f6c11760cfb066387da4eb6a1682dd38c5694184e0a270b138249c3a36171b044d87a6c3f3617db045d833ec198e0a3b04dd825ec2f7616db0fb485a0c177275b50472a02c44939d4718fb18780c2dfa1d1306138249c3a361e9b0fcd85f6c11760cfb0b6d87da465da1d590648952a4a5d1e07184d597a5340e315a504e185715df61ffb1846282394ae1a6b8d05f77bec63c621ef5058385c1c190e1d1b0b8d87a6c3b760afb05e3859eccf69fbb184d285d8c3ffe0b2f0f9cb2cc593c217d3051998bb43fa616330aaa8212c1996172b0b39877ade102380905b7ba045a6621ead0f29996941425d5b184d287ffd78a20a8d0b4682d7c2b42e9b10597a66c63e72cb30f4d8c5a443dfa2fc305038581c3c0e1d1b0b8d82a6c11b60a870fa38309c114e0afb056385c9c2d0678351d928580bed630a4d57706dac6175a1f635598857b42b7a087d063e829f412261517058b824dc3a6e0b8f04cf85b7c2f7e0cff0676bbcc4157a16bd0fe78ff0d3e621f7704d287ffd060265c904ba874fdbe620a8d0b4685afcab9215a11baa8546c19361d1b054d82d843ca217db045d8771c3f76a0b10b5787ce5fec1a0b1ff9887da43eb180b1b5c682463fe6315a50ae29f1bbbe63f211714867cc614c281e0f798e9cc43eee830105418331c3a36151b0ad08ac253021a7318ad285684c39a1d39055c87ae42d5ecb310fe76acc62caafd30e598c2e65f5c18b318ad287ae48699b3318ad485e63a6630af104d285d8c3ffe16cd104a60cc68f5a0b70fe98c5bc43ffee03105468ef85d062f1310444832242d1a1d8d58f0654c63f520b15054e694c616621e04e298ca64c3ffd85318fb6857a42b2a175cec98f6044134999318fff85a343b1a1576e498c7ffc3b1a1676f898c5bc43ec61fff7f1887514168a16e70ec693693fc630bad0fb187ffdcc620843062185a5c2ac61d8d0ee38b44c15ed963186388e8b3cc631fff55188785c2d1a1d8d065f82ddcc29a57791baa6a8c7c46215e105738745c152e3fc30ad090533c4637c0d6218ab0c384630c270b138746c11361dc704239c43497ddac318fff85a343b1a15a70ebb85ddc18ee15a1707087ffb88631fff0ec6833dbf0631fc50be2b60c63a2654750b447a0c63ffe1d5104d38235c186e08b70ec6a40c6f81a1596f018f4d442b42f7d0e018c79c509a180318519858cd7fa31deb6df077f462e2a0b410eaa83175afc25742c7e8d9f356fc1f7d18ad2bcf443dce15e70b6b8275c3a3e1f5f05ef85f7c2d9e16bd0f5c94eb47f86750f0b3b7cf4615e215a57ae88754410120c0904d38235c186e08b7062b85af43d723fc329d697454c9d9f5d184d2856943b5a17635f6885db42b060b830bc185f8c3fc60897054b832dc18be097f0b36830bc2d7a1eb91fe194eb419ee58130ab292e4b7da315a54368b2b44148a0ae7066b82a7c10be0ccf0b5e87ae47f8653ad40f0831db0da315a50f538285c192e0c670f5c8ff0dcbc1cad19df0a4b44179e3fc340f08901325a31fff416885a7c14eaf4d0c168ed3442d7a3fc340f0a4785e9a21617051b94eb567c1f4d1cba8b934369a317cf0ee78ff0dc9a381e139a7ae34509a30acf0670829db71a3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96190639859cc3fa616330af9828cc13567c0d408cc3004175a16150a8a82c3c3dbe1fdf57f4b186416dea0710597758663fca7c0ccb0cdf035cc33151f046f884438c330a3364f092123f4330c0104d285694175a1fff04a0874a419520aa90b5487aa42f4e08670bcb8215c121e170f04c785e3c3c9e1f8104f6b3fa42f920c2904b287594422215b70639859cc3fa616330af9828cc13562ff957f4b278450d6a01904078894c11cabc690efb680662b4aafe964f08a1ac101e22530efb8571529d1afe9e4f0965e39fd315a5783482774157a16bd04fbae2a43beed8a90adba03a42a5216f104d2856943ec694e90462857142f8a1fc5040787615b5d2bee90e8987c8d6bd21d1b046d857ec150e16890bd8824b4b75db5e984d28756c19f61dc70a93b73a42feeb1e9066d85c6c12f66b8d050795c342c4af1e99b22b278363d39e290ad08261db2625a090f4d8283c3af66b8cdf74c309c144e09270e8d85c6c3d3615a10fcd822ec19f609bb04bd85b6cd71a249d050795c342feddae984d285ce42fee76ef0e8d87e6c11760cfb0a93b73a4144e09270b8d87a6c137616db124e773a63ec61d1319c9826ec2b76171b054d8336c2d4e7834ca74c5bc42b4a1f630bf29433419f60afb0b7d8746c2e36089b046d82a1c184e0cbb0bad85d6416b216fd0648b60c301d316f104d285694144a08e50572bf5a42e7217f7065282a95b6d20c2704938746c3d3608bb0b6d8ea0416b1db698fb18744c2dfa1759045d832ec15761d1b0b8d82a6c11b608a7057d85c9cf069fd6984d2af1a4101e1d850b78826942b4a15a157348746c1176175905ac87c0c3c0616fd0648952a42fee48750b62b05a4124e1e9b0b6d85a243e4a0a0f20ba82ba4843dc1698bb187d8ca2da1d1305078214db6e24174d734c236c3cf61f7b06138229cbf6a0af104d285d8c141e417538a6b14a42be60ac50b628276c2bb61fd30b8d87a6c18e609eb057d87c9c12120a133c1a93dd378d309c30f18bea8410f60c7b053d8746c2e36089b046d87dec184e08a705ad82bec178e0b2706789e0d42ac64cf50bd887c8c3d49f0698ad289585095209b90b78826942b4a169904fbb12a5a952080f0ec285955b15215b74c4485685b2629da90b9c85fddc912567705b18309c144e092706618746c2e361e9b045d826ec2db6c3a9047285f1541c1c3a98ad2a72a416b20ca50f289c7bb3b539aa94e5485bc42b4a1f6374d48746c11b60c272b3b82f1c2e360cbb05ac85d64192216fd18457a6a615e216f104d2822ec3b8e0b592b3b8758c19221e5105138249c440a1e830b8d87a6c2db616894f38875242fee570d057482b149d2a09090639859cc3fa616330af99aa53355316f10ad28231411ca17c57a54968242feee4892b3b8289c124e171b0f4d826ec2db6a0e0ce54c5694a19a17e52b3b8e78419f5f4a991029d7bc141dd4a98ad28270c73f215c52b0c712a771521df6c254c58ed5912153adc54c56853451d8a98530a6043315317ff521485c5c166e084f0aef8777d4c52ce290b78826942b4a1f630bff87ffc2d1a1d8d0f5f823ddd45215291e8995724105e384b04ee856846eaa9a290a8d82c6c3e360c9b0f578746c2e36089b054d8756c3db61dc704bd85a1c15b616270fddbfcc415de601f0ec28287d3c5217e50512b14a42e720a6f7294c2a94194a8128e294c2bc42de209a50bb187d8c82ea714d0af985b14158a1fd30639827ac12120a130ea48214d025316890e89832443b9a47e8cf14c5bc42b4af8310fb1738a62b4a17ff0e9c832e57dc21eaf7314c56859661a6298bffa28a411ee3fc37514af144105d9a29ccd882693d4535dcd3b8abd0a417598a298ad08ff0d03c253ef1599648a76fc281e0f114c2eb47eaa151b0f8d85a6c3a36089b0f4d8771c2c4e0a4716f0bd0a63a7a0cbd060e750a793c2794f44f0790a64a160bacd214c30042b4a0bad05e9adac43fca16150f0a8545413ce1de70f6b8575c161e151f058f8237c19be1edf04ef87f7c107e0b81042085bb43dda3fc304dcb42259e920abd0b5e87c0c16061ecf4f98879dcdc5e09d565e482a35be61cbc984d2856943ffedf310a9485a35f7620b5f503882dbc3b0a15a10ad2bba243ca216514f648309c144e16270f138249c3a36171b044d82a6c3d361f9b0ead85f6c11760cfb051d826ec12f617bb0f9d85b6c3ed21f59066c8766411ca7f0d048c892733d9315a50fb1ba32579921d130f9182a95b5921d1b061d876ec3cf678ef05dca58c41231dac98ad2833ec160e15870bf285f14472208f10f8685a1c3d0e171b044d8336c154e4fd4de64c569419861fc50ab185a8d719294c90e8d85f6c11762224ca64c5bc42b4a08db061d87aec64aa1688dc64c28c4beda2d030f7a7a3262b4a1f6357a48744d71e20cc30fe285c6c2ac608fb057d85a1c2d4617e5253487a942f620b0cd7a4c7c8d97e1cf49b717827558e920a8d5384855d42c9ae7090f3b71d27a6920b5f0fff85a3517c26acf6f98aff442c66092b0ad0acd263aead1e0e9a4c56942aea15a140f0879dc2a5209a50ad2876b43ffeee890eb182d8c73f2567705e185a8c2c860b6f06138289c124e0bef0e8d85c6c3d360ce11c02879442ca209850bed822ec19f60b070ac3828ec137616870b6dbeec5be62d9310fb482465971217a5063285ce42f5eef894224ad2243d5a172b0f9587f4c1866178b0b5585eac17160bab1435bb124146217c5135a833641662167d0f02a54c42bd21f6cf624c5bc42b4a1dad11c885a2413a20ca50bbc854e43f521dfd4298611263b5a1fff0639829cc2ce609730fe9830cc2c661d330b9587fac3f1609ab0bf587ab485de17cd0fb682c342bd2a530f7c4c2bc42de215a50fff833342d9a0af5051885a243a920ca51928824242a720a730efe830cc1236c530e5c4c2bc42de209a50ad287ffdcb12a989066685b3415ea0a31047885a24161a1d490ee48c944121217e50492831cc118a2d84f2c4c5f4c2a664e950fe9874cc2bd215f30ed58d5544779) (ReplayFast.packedGroup 6 0x1f8d3d348318c14c6a97905e1b02e4160e0bef0e8d831c4150e1f0cd4bcc318c14c67b6f0b2182dbc3c621ef4c8bcc54645ff1e1798a8cb52e342f309a50fff830a4c5dab7e0df3cee9e43b59de798eba876b47b9ada791d5f739e618e616730fe9858cc11d609ab3d348318cfede0a62c33cc2695d772fa08dd3cc308db4f31f6d0bb187f0cfede0a130f3eb0223e4f309eb0bf587f4c3a66172b04b9884445ee9827996aab71e3f8f31fff0b3aab1e3b8f31fff0b3a8568558f3b4791088900bc616a7a68da3cc76b418e616730fe9858cc2a960a3304d5896d4f4d2579ccc3cc56943c6231e50472aaee4d6ddf0798b78856943ec6e5290bf2781e741720bacd03cc5bc42b4a1f63360cbdee42ca29fb98fe285f143a2616890bd88db83ef7316f10ad287d8c2fca0aa506528744c883e16890b7e9d6d5c8522c48f5dcc75952cb1abb985d6bac842ed217b90ece827e3a773080104d2876b43ffe082904b28844418e6167304b987f4c2c661d330f258552c2a56172b0475828cc135617eb3d348318c14c67a2f240c87db42aba1d550ba082253e37335712a676c6e62ffe2c04e8dcc5c5413021d95046a8552c16961fd30b19831cc2b9608ab14f68fd039d730cd50aa582d2c3fa6163306399e5ebcd731fff0ad7822bc2b1aa738fd5cc2695d5721f4f0bc2858bbd57309a504228761413dd8ab9d21485bfbe573a42904cb6cae748520bfee95cc5694154a3392f15cc753dc242a1d8e15cc5685914182b98ad09833bf973154304a1876b42ec60c230fe18864b997309a50fd285995e3d269aeea5cc26943ffe90b9046985b4d717216755d9c6e2e62ffe1fff679c859d5f4121ed7061b824dc166ed2510b5b642e63ffe0c757f9c682e611ba0918e05cc76b546721762ff9cfbce54e72df39dd9cb3ce5f411ef398bffbdce4166dcf398bffb34e42e2df739dd9ca9ce54852cd390b5bbe8234e7309a50422830f46f6a9b38dd9cc5e9c2f2efa08cd9cc5685a671eb398b55826ac3fa616330b95877accf49d33994da9f7945d262d56d19cc288c1046776ec19cc5cac11561fd30b1985aac15d639eb0631734e748521e96c69cdb5bc18c5f5398b999a0743e65d53984d287ffc1746bed978ecbd0e5d472a9390bd38569c1852a428d49cc26943ffea1395214830a43b4e1d970f3b9b29342730c0104d282eb43ffe1d29065482aa42d521797048785c3c131e178f0f27856dd2b321699061482a3c13eed8a95e1cbc8e4111dea398fb1858ec1276d6e10a9d7c8e6134a1f850fff87f3418ea7beb317699dbc60d240aede1cc26956872169904fb967bc3bee1f3973147d0e63ce29838da1cc24ec2a76089b054d937bc3ec616c70b1387a0c6a160982cc1cc3004134a90390620a90a412ca1d654f2ca834320730c0105d687d8d1bb21d29065482aa42f4e1797048785c3c131e178f0f27827b55db215f551ec827dc2d32163b049d854ec3a36089b054d8571c184e16c70fe39b7bc3d061d630aa98768b47b309a556ccaf76416caadd8deecc7ffc14ea89e16accaff435bb33fc34018b50a31bb30c0104d2a90a412ca1d6562ec87904fab1c5d9b65287f9413ce1ed7058787b7c3fbee619732c8e01313b3e65904847c76743b2b6d94accbc964fab2ea58d0ecc7ffc2d1afa1905477fb67ddb21ffedf6cc21d566b2ced9756c7bb66131aaed9d8cc82a3b9db31fff5b6c876342b6db6d984d287ffd485217c90fe4820a4185209650eb28765d1d329930f56cc26943ffeb759521487f241852176504b2875942eee1da70ecb833dc2cee09b7063b875dc3cee15970ad3825d4422209770639829cc2ce61fd30619858cc2be6154b0b95856cc3c560a330615826ad8b321db70ebab036563327294e06cc20043ffe1fcd04cab4784757e0cad05068c9442c4216230f586dd66134a1fff0e9485e9c2f2e090f0b878263c2f1e1e4f0adb855d412ea0c2933479d694111db3598f38a5664134a1fff65cca90a43f92176504b28759564b2b9590ea887a9c3f2e0cd704eb828dc2a6e1fd7108885a342ce6d59923946e567d4b29e59548c8e12c3fca1ed7058787b7c3fbee659730c64566195a172b1177b05663fa617d364f07f9662ec608130609884433cb315e104d387e9c15ce15e70b0b8745c152e96599088b996618e616730fe9858cc2be6154b0519826ad8b31ea598fffbc964f81a168d040b7c967b8b21ffed92cc7ffc4ff2ff99502cbd1646ff2ac594e2ca2cc5b8b3168d05af671663ffe168d0ae76b167a8b21ed745988315be8b309e77cf08319ba8b3f85945988547c11be1edf742cb9863f0b30ccf0ee785f3c4222e8598639829cc2ce61fd30619858cc2e561e2b0615a7e6340b30a970fefa2cc4185dff998ff28579d166216cecfccc75d59f328b31221c73e6618020bad0fff858542a2a0b5f04ba8557c757e1fcd05e1832b43ac60ccd19288214dc511cb998fff874a42f4e1797048785c3c131e178f0f2782a3c2d1a2ff956ccb7cc412ea088ed6ccc269412ca211172cc859cdab33216364f0656662beab198f2ccc26943aca7d28e2ccf27847f86261efcccc3004134a1fff0b208790548520c290ecb831348afdb1998600826943ffe178d7d0ca90a42f921fc90414830a412ca1d65474c8790563c18e99860082bc42b4aa899052085784134e1fa705738579c2c2e1d17054b8769c12120c730b3987f4c2c6615f30519826ac6ff2b4990ad097a549092286b05b38799c15321e310ae2826a4f19db499b88685e1c188ec61957f48746c15361e6705b3821ec3b8e1fbb7f986a267fe32a0991c028dd542d3635510f4d8291ce219a0998f3b876dc2d7aa9e0ff8cc2bc572321777067b859dc136e0c770ebb879dc2b2e15a761188242418e616730fe9858cc2be60a3304d5856958c32286b57f4b2784176e1fb7064c82a642b8a09c304d4a9464e21a178706238746c1536087b067d8771c3f761ef90bf2933d42f71a519b5a99852c2f6e0ae9043b6e467ac32a919648c87b5cf819a91984f39f0339233)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4a5679285c3c2bbe94a5d214830fbc94b17ff0e948213d4852154efc52c5685214a1fff04d6856b4159a16cd6852622963b5a0b6d0bb6b3c93a14b35ad3877642961156163305a5a6f859e4adf2504db6fc96187a0898ef92c33843ded9f258b2a82984ea1daf2585708565b9e4b08010578859559c4a1de105f087f84141216090bd38225d9e72e1790633826942ec61fff06708569c188aeb393d348ded56a4a09ad0b95822ac3fa616330ae5827ac15d617b568928314c18c5b5258ed687ffc145ad12504f5857ac3fa60c33066585cac11d61dcb0ad68298c18c65c1d4ea287db3a24b17630fff90e9414261f2b045582b3418661633056582bac52a61534e712c2bc4134a17630bffad7142a32a3c571e282114187ae4250522859143c8a0ae70fab8335c2a3e0a9f04cf82e7c3f3e085f52a28227c2b4209a50ad28ad6d03c2734f0f9c85ce418ee092f0ed787e342a52f484f212c2004134a1dad0bb187ffd678a1d830fc185f8c3e6e086d0b368cbf4742608eb067582bac2dd61eeb0fe9830cc2c6609330e9985f4c3d6616f305c5822ac2e96087364f0856b472fa0cd5046a85b342e2a09810be882c84ad420899063287ce45cf5b3c5ff9c820ddea8a2f7af1e2eb715fb89a3c584878263c3c9ebb38fee2c5ffc3dfe0b3705cf831fdbe71adc5dec2a32154852165f70bc6d7162ffeb8c54ce2b9716121e0b9f52148597b0b8b0c010bff83105e5721f16cce2c30042b4a0bad0bffb9b1419520aa90bcb8343c131e158f0fc78313c3c9e094f0ea7827ddc24262ed0b5e87ae5aa72164d0adbadf84eaede6c58bffaab143dfe0b37063f820bcc5da0ce14914823db558bbd855214a32142d6ed2f93176bc9e57fa22f7512ba858cc2e561f2b0615824ac3fa60c3306398572c1596b349040082bc43b5a17630fff87f34132a8244dc62c200415e209a5606282d442ea20809060487cdc18ae0ce10acb831150661c0c5efa28243c131e1e4f413c77d162ffe8f450f7f82e7c18fe8278c7a2c26942ec61fff5da285f8c3fc60c2f0670833dcffc66a02dda2fad14133e17bf413c7ad177dc2f345042f879fdb8f1f345c9a2a09e5fb0ab3e0c9a2c2bc43c120a45054f8333c19c20c770ad09c75b3a8b1dad058a874743aaa0ab5049a7d5162e561fd30be985aad93c23ef4d2a2c7ffc3f9a09ad0b95b05648f49d94584d2876b42ec617ff0fffa6e15308ade4505de85ef42efe0abf458285b4c3d1a0c7524e977916134a1fff7d228234c2da6156505b2afa142ffe1eff04ff87dfc2bfe164d4c547e9162ffe1fff592287bfc3d7ef2450b46be8245809f2458b3a87ffb648bcc454642a90a43b7eec4556228d7e3048b1d750606828342c42dfd104c07b1162d1a1ffed622c2b85c2f1cc45c13c876b42ec61fff05c185e0c137e25d50f4687f34135a172b0fe9a3843308b0af104d2876b42ec617ff0fff825342a9a0b4d05df831fc2cfe08bf5ec287a342da616ad0f95822ac186616330565833843b9e0845419c9a864184636e30e8e85c7418ea1634cdc2c2bc4134a17630bff87ffc2beab58504a68553418febd850b69b7615fb0b0ce10ee76f61748521d7eeec2c7ffc174616750ac687ab4eadac1590b956d616134a1dad0bb185ffc3ffe82856782a6613f30b0c3d0ad0b6c13b30b8c05300f666162ffe91850f7f87dfdaa0a15ff0670b27e4105d918584d287ffd3d0a16d30ab282d957d0ba4294642b34133d0b09a50ed685d8c3ffeb2850ec1821b42cda166f46428338417460c2f0b9c821142cea158d2867823ac3fa617d364f090043650bd505567ca90a5657215190b7fa9413050b17ff5f82bcc142b060cff0f7f87e3419c2f484c642e90a43bfdf4859baa82d843cc2151b058d87c6c19361d1b0b8d8226c15361d5b0f6d85f6c11760cfb0a9382f6c147609bb04bd82b6c2c4e1fbb1880bd0137e0b09a50ed685d8c2ffe1fff6782c76f42f7a177f458285b4d4e0ae705867085f3b4e0b1fff0ad0859d42b1a0c3d6d82c200415e21fff675c8ee9da3718b05d21482bfbe60b17ff6a82a0c1413fe1f7f0aff8313555f1830584d2a90a5657216ff7a828559416cacd058ad09a6bc6bf1f505d67c854654a09d50584d287ffc2da68278d282c26943ffeb905797c85bdb720b09a50fffac414151a084d70bc859d412ca8678d882c26942b4a1fff0a94826e47a2655c90ad08dd5416c21e610a8d82c6c3e360c9b184f8746c2e36089b054d859d43ab61edb0bed822ec2a4e0bdb051d826ec12f608c7056d85cec2c4e1fbb1880af7e53452e6b97a02879bc2e72c40504c2baae43c3e8c058ae2b2043e80b15a5783c8d8042b8a601f703ca81e3880bf7f904eebffe5e0f22a9f6408879bc144a1e1f0574b14a4193209ef0af9878c43fa60cf105989cbfbfff315a5046285714c03e1e1f703c968246c021e6efbfcc5bc42b4a1f63360c859443ca29fb9783c8aa7d90221e6f0ecc82894b46a1e1f05ac87ee43c620ae904d4833c416320b310af987f4ce5fdbdf984d28569412ca1d651088930a418e616730fe9858cc2be60a3304d5965e450d609ef054c8571463ca1e3104d49adbb93f309a50ad285ffc13fe1f170eef87afd95f208f70626aabe412ca1d651088831cc2ce655c90fe9858cc2b4215f30519826ad5fd2286b630c82bbc15321eaf0ae2826a5f541aaf9b15fa62a395f309a50fffbcbe618520a61219274be62de215a50bffab3e411120c890e9b85cdc3d6e1fd705e9be66359f315a50bffa2de591f20d0f0ac787e3c189e094f05478753dc24209f70adb85af43d720c4d6a9c723e62ffeaf7904ff87c5c2f3e1ddf053f87dfc2bfe1ebf0417823dc189ae22926e6932a35ef334055f70a13452ef2b7798fbb833843f9d97799afc8569417a6bb790517ac6642b9dbb798b5ea4785aa72b1990b26855db96f30ce105e762de6134a1fff0614bf5e3a6f3158f053fb8de748520b7ed1bcc569548521eb90b177f5e63ffe321b063a8595542f281e0d6bcc7ffc92da16753ad29965b6af3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9f0faf8337c3f7e087f04bf855fdc6f20b771fe187f242eca09650eb28844418e60a730b39826e43fa60c330b1982bcc2be6154b0b95856cc3c560a330615826ac3aea8b5505e785af4ce9e0975049fabde596ab168d606c62d5610021dad64f0b186450d6afe9064c932bc153183558bffa2ae43efdbd559fe1a45643ffd9d558fd38579c152ec054e6aae276415e18d55a94a8c173eaabee550f876d5562d2209fd19f665557a0aa162ef2aac5e9d9e71a5559fe1bd1538aab15a5484a8319bf2ab0b1f64aa8557bb2ab15a154aab2284145da9558a8cbfe5392ab080104d2876b534aa0b290b9487e9c3f2e0b0f0f47bb954188a0845792a87bdbdcab15a1540a87bdc187a08990af982fcc2fe61fd30b19824cc13d608ab0b758ff0d97c99a558400876b580aa0c151fe1be853e4abd2550ecbaa053a4ab27f9540a649563a36089b05038751c198e08075e2ac2eb43dfaaee50b41832543eba09bcc62af81543ffdf4558f38a7c9368ab087504bab3c942e3de455d21487adb48ab2f49067571156134a1f391fe193854bfd29855a8a89e3444022cbe4e42ac7ffc14eae814f82ac2eb43fdab2b8e82ae7e55502a7d6ef02ac29d55f29a0558b3ab3c9380ab15a11fe1a2453ff2b3fc34bca6fe5614ea9794efcaf0ae413ed9f958a8ca1453df2b151967ca6be577fca85e0e7cac2005622a0a8173cab3c943bad97958ad0b4e53cf2b17ff0ea88235c186e0937059b822dd50299b958bb187ffc2a56172b0475856b46d220a62e9cac56942ec617ff46ca8560c2fc61fe3044b82a5c196e0cff0f7f87ae5ea298d958ad285ffda92a9c954f4aae65419ae0b9f042f87ae56d29b995f8ca87a9c3f2e09d7051b854dd04f20bd6f8cac3385bd2a75ad5f70bea5411fe0c970b27879fdf8f2173eef4af9a543ffd9e9585228339c3c1e1d1f0b4f8567d8a29b6958fff83385f52ae69585c68b294522a17775ad27ea57b52a16e1614a76a56100275ad794a82204122ecf2505f37ca562dc217ff2a76a34550a2a81e1047b70a5611ce160f048f87a7d718a171ece4ac57843f4e0ae70af38585c3a2eb495c13c85f9ba92be49516aab6253c92b0a4506738783c3a3e169f0acfaa453b12b15a50bffb82542bc21ea7050b8545c2e2e0c97484ac7ae55029e0958bffa7c54109e0b9f0aef831fc2efe8914cf8ac56943d72dd15758a9d6b5e62a168f05df8bdec2e5608ab0fe9858cc2fa616ab05a59e9a4f45deb1585738335c153e085f540a7cc56eb5aa3150e8b854dc11fef514d18ae0c543f4e8914c18ae24543f2e164f7a8a774562b7a0b8f04cf85b7c2f7e8914c68ae07843eedf515c28a8783c3a3e159f062faa4552f49c515c13c87c7b0a2bb1150f4787d7c3f7e097f71bcaa4565aaa15a1448ad40bcf4d29be4d88ac20043b5aca15040a8305415be0bdf068087c05294a0ba37b0a87af5f42a25e116527d857d42a1e7104d287ffc2da6158d5d0aaa05412bdfa158ad08a7c3742b3a110fe9ad054d61dea15e498b97942cedca15c90a8b55548521fff0ec68d7e3242b09a50ed685d8c3ffe1655540aa30542eda0be3464282cfc2da6c0c4c60af205419c29414da0afd4e42cc290a4ca0ac26943ffea7e50b69b6054136e15a12d47760579e4a0977740ad9f352451a815a54d9179b902b09a50ed685d8c3ffe1d6d0ede85ef5160a16d36fb2acf942a7dbfe58be9828cc2a661fd30b19874cc2e5608eb0ef5876acf4d2cbe4f3f2d2a6cba29a7e5f252a90a43bfe496d0b7ba3f44b31d9be5a81799f34d59e7a2ee5f2e34e414c58be58631bf2e414c5b3e584d2856943b5a17630fff825b4177a17bd458282e8c2da6158d52f285f3c3d724a9b2e8a8c64c2eeee5e58ad09663b4bcb09a50ad285464108a0c3d04dc825d506ca416f3ae492bc4c3123d132ae4854a46326c4e5146a9274dddc9fee58b05855ac11d6386f1fa97bb971dca0abed772c7bf42d2223a2c772c7e346eaa15a105b0879842a360b1b0f8d8326c3a36171b044d82a6c3db60a0705ed828ec1376097b056d85cec100e1fbb61b2af3943daaece4de72c7bf5e80a1d991ea17b3962b4a08e518f29a8a43dfa169119a185f143e6a08f573a071396134a15a505d687d8c3e7217390557831bddbc288e58f7e85a44e7520c0305018c1742d3a0cd90fe28808bfecb4ccf32b7bc6e3becb09d504d287ffd66ca0c2904b287595fcb217770639859cc3fa616330af98552c14660c750fff85635ce0a0c3d64f08da3c525db3658fff85635faca1fff0b3abe61386cb9879351460d973e4a1776feb2c56942f9e1eb94ab2879c42dc21fff0b3a9c75c1742086136d16559619c21776f2b2c26942ffea4650f38831142b0a0b850fc2b9295854ab16504c7af61418fdb1658bffad9942bfe1e5f0ea78818c2d6e1dff0f4b830fc2dfe1eb705bf82ffd46f216e156bc6d9962ffe86650f7f85c5c166e15df7ebc61996180215a505d687d8d48520ca9055487aa41a1e158f0fc78253c141e080f04fb87ae42d7a16990b1d878ec3a36171b0f3d8309c18f694650e8982294e19994658ad282f148791a4658bffb7a94151a80650e9485e9c2f2e090f068785c3c131e158f0fc78313c3c9e094f413c8ef85c57180658bffb9e95974a0a4506738235c3c1e1d1f0b4f85e7c18be82794bd2e90a43cbde7a58bff85784134e1fa705738579c2c2e1f17054ba09e5e571cba58bff87ffdeb4a1eff0b8b82cdc2e6e084f05cf8577c18fe0a7f0fbf823dde54a15ff58dc85a3593f1f5a596aaa16936b4b32a513528845492de0c77067bb54130b4b1fff5ec2b9295854acf39595ca2ae5190aa4290b5b85bdc187e0a3f0f5b82dfc2d1a81a5d67c854657d4bb9050edf77a961002f6a5054085a051d49cea5d21485adb1d4b25d567927da96134a17ff0fffa2a94182e168f04c785d7c18febd850ebb821143b9e1ee10b3aa3d13154b25d541527ca962ffe1eff0b8b8213c173e15df413c70a962ffee5c4c152c2695114acca50422be2942c1e091f6792732962ffe) (ReplayFast.packedGroup 6 0x97b056d8589c3f760b571880b66131f1bfc0d51c685f5c3f1a15a11baa82d84ab923d132f148546c3e360c9b53908746c11360a9b0ead85f6c15b616270fdda61e3471bbd8d0fff87f34132a0a0cdec6c26943ffeb9750b69858ac3c561fd30619823ac3fd61eab0af5af9e418c5c58dfe068ff0c82de75c92ae4986247a2662a165468595c3ec6fc0d0ad08dd5416c25e290f8d8326c9ad2089b054d8a35415b61fbb0e898214dad1ae68d0beb75a37f81a1f8d4c3c79a36134a1fff5cba85b4c132a39d3046a8da2c15320ba933b872a37f81ac70d1baa7ca3610020af104d2856943b5a17ff0fffae5d4174616d37e06befd5f2ea15e105f087f843d4e17a706738285c2a2e1717064b858042be21655447a82f9c1372a81504ba8319c2b420c3d622a8599c3dfa1691498685ce412ce73a91fe1877f418060a034dca9e1a43fa676a90ae585aac4d5e8d5505da71c3772ea0ba37e068546c3e361d1b044d8281c3a8e0cc704038589c6202bc54c986c26943ffeb9750b698ff0da3e9fd0dcb06825db7a1bcd0d6e86c7ffd72ea158d48bcb7e539a1bc50d04d287ffd72ea0ba30b69bf0342b1ad954e286f04343ffeb9750ac6b44343f9e09a50fffae5d4174616d37e06afe53a21b09a50fffae5d42da68574e086ed835f41a09a50fffae5d4174616d37e06856351d4aff9504e76d8362b4a09b94b06c26943ffeb9750b698563592a9fa0d84d2ae5d4108a09a50fffae5d42da6158d462a7c83772ea2d5504d287ffd72ea16d3413c829d5a771fc0d860082694175a17ff0fffae5d42da61fe50b0a878542a2a081d04f387b5c161e151f046f87b7c13be1ddf0fef820fd1fea0c2904b2b98643cee0c730b39825cc3fa616330e99823ac135617eb0ac6b39e56af20b5ec7fac5694137209a50fffae5d42da6158d502abe5530feb1f3904977efd610020af10ad285ffc3aa20b510ba887fc4134e1797046b87b5c186e0937059b822dc3c02bcf5062b826e4134a1fff5cba85b4d05ead6f570bc8775c187a3fc370fa8565c16e21db30bd9821cc3fa616330e99827ac11561eeb65f2747d6eea24e154c2a787d6134a1fff5cba82e8c2da6097518c998a842b423755622a8546c3e3692550b2b75bd6134a1fff5cba85b4d5e4a0b710ed985ecc10e61fd30b19874cc2d5609eb045587bac73d6cbe5043a89755feca1dd6c17ac7ffc2b1ab974de7ac56943ffeb9750f5c85634134a1fff5cba85b4ddf2aa81512ea8775b49eb08af0f9c9073309eb09a50fffae5d42da6213ccc7ac26943ffeb9750b69a0ae311eb09a50fffae5d42da68ea4c87ac26943ec61fff0f268544c142e1e17061b858dc3d1e158f054f87d7c19be1fbf043f825fc2afe83750614825943aca211105bb831cc2ce61fd30b19857cc2a960a3304d587ffd72ea158d62ccb2de306eb15a504dc826943ffeb9750b6985635aaea9f950b3ab2554127dd57584d287ffd72ea16d305e7a15d6108a8c54fcbaf015572eb09a50bff87ffd8f6a1e710614b0a950b8ae4a572aab4de42ffeec75433a87bfc13fe0b370b9b8313c2f3e15df0eef831fc2efe1f7f0affb19d4149a5def4c54719d79f6a1ffec33ac5695e0aaa2750bcb8343c2e1e178f0fc78793c3a9ed8a90526826e5c572c2b8d13ae0d559d4a8c855214856941372496d52aa7b1d62ffef475483ab91542e6df4758ad285ffc2f2e0d0f0b878263c2f1e1f8f06278793c129e1d4f7090827dc2d7a1eb96a9cbfb64149ac854c83ac5ffc3ffe835547da87bfc166e15df063f85dfc105e16e167dac763590a98fb5d214bc1559d4abd854bd2a8de4147e9554e3dac56942ffee3b50af087a9c2f4e0ce7050b8545c2e2e0c970ad387a5c17a6a918f1dac5ffdbd6a1eff04ff87c5c166e173704278313c173e179f0aef8777c18fe0a7f0bbf87dfc2bfe08f70b26aabe4134a09650eb28844418e616730fe9858cc15e615f30aa5828cc1356b1b940dac7ffd8b3208ad45aa77ad62caa81350b2f82ffc16fe1d7f0eff85adc15fe16ff061f8797c147e1eb70ea78265c2a9e16f73f1885695096a162f0f5cb4154134a1fff0fe485d9442220c730539859cdcfca1fd30619858cc3e7e7d6f0aa585cac2b661e2b0615a06943aeacb54c25ac26942b4a1fff0a8c826e42a52cf350fe4820a412ca1d651088b355418e61673045687f4c2c660af30af98552c146609ab45aa73cd6134a15a50fb1b64d5666a156504c2beae5c66a1e1f30c48f44c51aa4d690e89822942fca15c55c54856bb666bccb9719abf4d4c541e3358fff87cfd5b8a168d5f527f4d612ea4af11e898c27d715215af05d687bf46eaa16830f8d87d741136305d3abf82b6c2e76169d5aaa764d6134a15a505d687d8c3e7217390ad7b04d43cde0975315092bc511c9c135eca287cfb026b15a505e9b3355546a1d290bcb8243c1a1e170f04c785e3c3f1e1e4f04a7856dc2c9a3be150ecb54e42d7a09f756ccb0ae3546b09a505d687d8c3ffea4290be487f241052176504b287595186a90350bf68210c18861697055b937c3186b15bd049b82e3c133e16df0bdf833fccb922111043a831cc2ce61fd30b1982bcc2be6154b0519826ad16aab778c81ac5bc42b4a1f6357ea87514168a16e7056b82c7cdd7e0a76d7eaeef550faae7d575ea8745c3dbe7c0d0bbb79f5615ce151f3e06831db0fab0cd70a9bbaf5377ab1d5104d387b5d2061ebd58ad2b37543fca15d70f3bb98642c9a09b90639859cdaa721fd30b1985af42be60a3304d5a04643d9dcdd5ef6abc7542c9a15a504dcb54e4e21a17870e8d8756d93aa99d54f2c9f03333ab1fff0b46ac665d4b1c9d586009233c2de1f1d58ad287ffc19ee167704db875dc1372cd550b46ac6653261ded58fffafb8505aa0cf70ecb8769c2cee1d770edb884442d7a5d150639829cc2ce6d53904bb87f4c186616330546829d55ef2154b0b95856cc3c560c2b0ebab036305abacd51b029c4342d7a0a4705339903359ab164d6a9c73356134a15a50fff879343c2e0c370b1b87a3c2b1e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x975257885f3c6326c4e50422830f4c542ca8d0557baab43fa60c731fe1884459029eaad84d287ffd72ea16d37f727cab6134a1fff7e06830a47f86c814d156c26943b5a17630fffae5d42da6d92d0ac185f8c112e0a970f9b832dc3c9e0c5f067f821b42cda16555f96833dc18520c45197e823ac15d61eeb0fe9858cc3a6617d30639822ac10e6b7e1053aa13d37e5b09a50ad287ffd72ea16d35a968cbf4742608eb067585bac3fa60c33049985f4c18e6094b0ba58844511ea0b3f04dc8269572eafc0d469685464187ac9e104ba8c64c7f8662a1066ab2a34112a09af0f9c8da3b1a5bfc0d540a830bb6a5b09a50fffae5d4174616d37e0682594108aff950617764b615e209a50bb187ffd72ea0ba30b69bf035505a094d0aa68305c2c2e0837051b8263c2d3e17bf0f3f85955285a1d77731682594108aff950ee7798b62b4a09b904d287ffd72ea16d37e06bf6142a32cc2d447a85ab43c7e172b0455825d43fa6163318c985f4c2d560bf3057598a8593c2ca8d527a730b6134a1fff5cba85b4c3acabd54ca16c26943ffeb9750b69830a42d5a172b0fe985f4c7f869228d416ecf35ff9a0a77057b87ddc2b4e15970adbbc83511ea3be17e867ff36134ab97555e68339c11ae8fcd0422a13431f9b09a579468759442220c730b3987f4c2c660af30af98552c146609ab40dab00c3579bc3cd064b822dde41abd0cd9e6c26943ffeb975061483115e519c3cd84d287ffd72ea16d364e682594108ae5655ae685784134e9d54dae6ff035d39a85cd0f538545d8aaa0be6c2e6ff0357a1a1d51049baf3d418ade9cd8bd385e5dba19c9cd84d2bca342f920a650eb2b07342f4e1797790670737bd9aaacd0ea887a9de419decd860085bc5f81a15e1040883044134e0b176e80aeb3412ea76a978d09a7a53cb20a66dd66c26943ffeb9750b69ad253559b08010578856943ffefc0d4526bc8343bc20be10bf087f842a2e165504dcb6935da9af4cd0633aa0558e99f4cd8fffbf0342a3215a11baa8546c16361f1b0e8d85c6c1136152704dd85cec2c4e310163a6826943ec61fff5cba85b4df81a09753150b1c342cce15995da68759c9ad21d1304298e74c44660c991a19833a5a571c74d85f3859d57b1a8b4cdda6c26943ffeb9750b69a2f9548aab330c5a6c26943ffeb9750b69ba9342b961dcb0fe9830cc3fd6082b0f55857adbcf1ed4d8ff3833843f1a0c677e06957247a2615a11baa8798416c2151b058d87c6c19361d1b0b8d8226c15361d5b0f6d85f6c1176152705ed828ec1376097b056d8589c3f7631016726b5a34e251ce4d84d287ffd72ea16d37e06bd01412ce50af0bb3831c4c03e1e3106787693772ea0c3d1efa7a9363ffe1fcd04ca876d3149b08010578856942ea208d1049b8595413720ce15cbabf03418ae0c3d4626825d46326c58cc626c775d1f1aa38d04d2856943ffeb9750b69bf0342fae1f8d0ad08dd547a26f4850a8d82c6c3e360c9b04ab8746c2e36089b054d942bc3ab6) (ReplayFast.packedGroup 4 0xc2ed8400826942b4a1dad0bff87ffd72eafc0d79b682054182a1ee70af385b5c13ae170f048f8747c2ebe1f5f056f85b7c2bbe0bdf0bef834043e0216556fb685b3c3d723fc37b0a830a4d25229a51d0877db6134a1fff5cba82114187a0a7504d287ffd72ea16d30eaa8552c1696174b0fe9858cc12660c7304f5822ac2dd6211165f27cdb615e209a50ad285d8c2ffeb9756bd6829142c8a1e450aa28239c15ce1f57066b8243c153e1e9f04cf82e7c3f3e085f0ef885b8c2caaffad0a8c82114187a906d04dca91b43aca3fc3713685684100209a50fffae5d42da6391f4336a39b4193267711b478c8bb1cdb09a50fffae5d42da61ff31d09874cc3e96303cc336c26943b5a1fff5cba85b4c4b6a174b0fa5824cc3a6616eb0ff98912c14c5e26dfe0685c7c12ea31933150b2a34125ec6190b19832cc1216166b4a3687c4418c22d7aca36c76b42ffe87e0d236c26943ffeb9750b69bf03511eab4550b8f856846eaa319315ad8dd6d8e1a87f4c836c26943ffe0c773352830a53021ffad84d287ffd72ea0ba30b69bf034199e0ce1063b830a5ff29d7ad84d285ffd72eaedad0f7f85c5c166e0c7f0bbfacf3411ee8bad04228b013175b09a50bffbca343aca21110639859cc3fa616330af9823ac135698f516027b6b6134a15a50ed685d8c3ffeb97505d185b4df81a90f55156825b42b7a1dbd0bde87ef4102609170e8b878dc2a6e178f0acf823fc3f5a0ae36fb2859542a7ef2ad0bbb826e5502a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fa705cb87e5c2c1e1e0f0b4787a3c3b1e0b8f04278293c2c9e91ed04b2821143dee1eb91fe1a485323db15a55cbabebb43dee0c3d1fe1b9bb41372b97547769de0c2b42bf24c776c26943ffeb9750b69bf035eaa9e6ed84d287594422238950b8c7ebb6134a15a50fffae5d42da6fc0d0f5cb4bb5df2a16757aaa74bb6134a1fff061483384136d) (ReplayFast.packedGroup 0 0x1fff5cba85634100209a50ad2876b42ffeb9757e06b0bb43d021d29059485ca4174e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 23 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b36 : f 36 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 73, 79, 84, 137, 145, 184, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 73 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h73, h79, h84, h137, h145, h184, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b92 b103 b106
