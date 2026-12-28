import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 20342374506501) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83418980840616371454885892))) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48932092846103) (leaf 48932092846101)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280490633))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88255274414894044227608610))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (leaf 126943852662114104741478532)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 101716168335497) (leaf 128104984289417)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 24741897609229)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055))) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 131403384971407)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 97926681115943860034904130))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 1630279)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 110514274869385)) (.fork (leaf 128106595147913) (.fork (leaf 119310502109321) (leaf 128107132035209)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 130306155323533) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 53331750412305))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704470319301)))) (.fork (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 52232641470487) (leaf 65427317907479)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 135804116164807) (.fork (leaf 118211661586583) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 70925010329693)))) (.fork (.fork (leaf 70925010329681) (.fork (leaf 70925010313297) (leaf 70925010280529))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 110016824881924623630630988)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 140203773452463) (leaf 149311710744885116767158446)))))) (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507191877809)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419314385))) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))))) (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4227425)))))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4456855) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424097) (.fork (leaf 4522401) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4473319)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171105888d40256d3099b049d4cda62eba0a1904a04f5a62e2a08930b5987acc10a539698b79857cc18e61d73060d829ac61220c1c9334c30042dc2176104a04c9a614121f150649833b4174a17a50ec482e2410d215d49034c324c3e262c6116a087d0a4f530c2d19f04eea610021f510ba885d043c420a8096d4c30043e2a1ec30b0b858dc13ee089f046f855fc15fe0bff0f4785cfc194a16e10bb0830b467c209409254c5bcc101636109454c287411261f1d044e8214a5e53171504de8a9246b922d291e94826cc43913d299324884a25a5317150bbe823f44c92158f04d9884a64452090b0f85831cc2ee61fab0ef58246c7e9122298400830245d922c910bf882fc4183a0c290fd5829ac13120c730eb9820c4129208730af98f72615021e2105a84d7262e2a092510e485df411fa158e90e4c343c3efa0a3e9764c5c5410160a0b0f05831cc12e61773060d827cc18d6081b1fa4876542f2a3de1060e4fd262e2a08931ea48343c17be083f0fbe88524147d3d498b8a8224c2efa08fd0ac78323c3d1e214984d98284c18262961060e499263a6e08fd0bdb4a92610021715050e8589413f238891a44831cc10e6258905058582c12e61d7304f98312c2ea21f51046c8336412421f4118844962610020c09050e85fc417e228510614827cc1312097304188212c11b216690a9082a02691316f304058a14271130801050e8242c16160c7304b985bcc1016178b0f3985d443ea217f105f88236419b217210b608c4262cd20a809084c20042e2a0a1d0fff877543faa1d9d0b338259c2cae095705db87bbc10be165f0f2f8757c2ebe1f5f048082c04193a09a91d888d5c441e20c1d040e888043c1e3e91048585c2c3e160c730eb985dcc19e616f30ef98202c12961e4b048d8d2c249e30c011940823842ac228009078c7eac18d60a6b0639825cc3ae6090b0505857cc440228510f074d5c6180227b1040e87eac18d60a6b0639825cc3ae6090b0505857cc50a21e0f0f4f85b842ec23f9104a08226c3d360c9b04cd8751c2f8e2ce093d8c30043d3e2031048585c2c3e160c730eb985dcc19e616f30ef98202c12961fab0f258246c183a34b10f0785b842ec228011b184d2c61812171504498589413f217f10ba887d443a92156d0fc88214c3bb209d30f6987ab43e2209390fb4874c252630c0104a0827847c63089b064d87e6a6c630c010f8a87fe42dc20941044d87a6c1936099b0ea385f1c7802080d12b0480c6180217151f688783c2dc2176104a082e6c2f36084718e8831cc2de6080b0fd58ca4263a317f3060d8f3427da33e91060e831ac14d609730eb98282c2be628509e68c3004181217150f8a8c244183a0c6b0535825cc3ae60a0b0af98fe4450a21e0f0ffc85b841282089b0f4d8326c13361d470be3875b42cda09891628825243ea21ef90fc78203459012c518b8a857c42fe208250b384a1462e2a162504fc8d8427f230c010b8a87c543f663c01056f85f1c124a099b0bf882fc43d363a1104a0827e42dc21e0e9f48c5c542c4a09f916488f7845523232105054ca46183a2c910eca8f78259230c090bf882fc43a920c2904c44c246181208930eb6855b46e2309890ad68214a76231715044985acc3d6617950fca8214c4a230c1b048d831cc2ee616f3040587c2c6c2317f105f88e846181217510fa887f24129209889608c79f43f7a175c9208c2e447023171104c44a0463ada09889808c54cc18a920118639825cc121637e184f9831ac77c30c1d15f0cf784103933e185cd8d8044bc13de1860485d445dc21f5092f0c226c3d360c9b04cd85b1c2f8e3d209770c58a4169209889370c326c75c316c70b894ab86131208530f8585dcc12352ce18f8a8324c3ffe081d0fd5831cc11560ceb0f7a827d42d061f910f678260c3bf20a3316c087d0a6ac315a90b8a495862d863c2105614a5862da631618f198214a42c316d30ed64f98611b62e61864d8751a6cc31d470ba38326c13361d870ee38271c40412c61844d87a6c17360c9b04cd85e6c2d8e17c70423880826f43089b0f4d82e6c1936099b0bcd8f6862d8e17c704238aa824b4309ad0f568a68613120b6d0429486862ada08529f50c20342d852ea186398306a6d431d730ff549a86162a15d49d50c25cc18d52aa18b0e8bc84192522a1867d8f28619361dc69650c7c541a2a176d0b544e28615460c329450c58743e2617130f51883025e431f130b8987d8c19c62b2184698328c2eb9232184b9827ca7a43161d064987c4c2e260aa30f518c486428208d29090cff0419253e2185b082b84128136218b0e87c4c2e261ea311a04c88618aa0be504c44f0862d063581192087b3a48430a090f8a876a42f5216489010cfd0419253fc18ea385d1c1936099b0ee38271c67831f130b8982a8c51812dc186498761c2f0e0c9b04cd8751c2d8e17c70fa187c4c2e260aa31ba04ab0619261d470ba38326c13361d870ee38271c7a8128c18fb18234a61830ce30f5e4830619c6175c9fa0c5c4c4e82374185998234a4e83161d0f8985c4c194623418f9e85d727a831f1316a0c95046a831dd30469495062c3a1f130b8985774428317630bae4f9062e8e2e418b618fe04158526418f368214a74830c730fd54a9061206175c9920c5c543f220af90ba8857d47b0216f29c20c31cc2de528418f0185d72608316730f79481062bba08449fc0c587419261e03068188202770315ad060e4ae0612da098899c0c5b0c4703358105614f60618e608aa96c0c340c11a535818b0e8324c3b060b830bae8580c11a53e818b8a829943ed20b389340c760c2eb93a818b8a833e45e0132818b0e825f410fa175c9640c5874192616c305618240c160620818bae8560c11a52f018b8a82794113217b89d80c200418121fff0e8f8757c14fe26009a80c200418121e0f0f878980262030c010b0e87fa4103238009b00c5e6c108d26018540826243ce6320184b982c2a440308fd0f4f4f0063e2a0c930ed985ecc11a538018bae8a00612823001842385e6c1735) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd89d2ac76f417392a558f478b65473292255840085bcc452a0c7304f48f99270ab0bcd0efb4a156179a0b7e982ac2f3415bd2055864987c4c2e2616a3146049e567ab208009dcac78143f092b95855787da43c9d23958ec787da4199d2d95923285d3a6b2b0b2f0fb487e3a732b0a2f1d92822643edd2195840087e842eb209210ba849a56522a0c929d4ac2e0c11a52a9585ec825e2652b2515050e48a562de61ef30639859cc1496154b1a8a4a256143a1fff0f3085d4413e60973042582dac19b217590f1e82ef27a2b1dcd0f1f4b4563b9a159e9a8ac77643c712515866c878f42eb12915859987ccc3e9921158b0d8f5a27c2b0c01045082a842ef126158ab88c292742b0c010b0e8ff943e6a08b50b9a831d42eba094104868338c19420ccc9ff2c300412ea08f50bda8270412812be59bb28250267cb0c9b0ec348f9679423c009ef2c21cc3ce60c7304b987eac1616161b10f2cf5a44aca0c1c9772c5c542f2a25111eb44eb9610020c090fd5829ac18e61d7304398242c2be60a8104c4834443ea13f6584a0875d46ecb0c91047a49d962dea3b658b618ad962ff6169b05a348d962f6a09749eb2c20742be2356591ec831aa4acb3091040e4e596794216c694b2c326c19f5316586398859618363d689f32c21cc15012e658af98f1643ae60a6b040e4a99616060c329932c24a43fca08529e32c5c5413f21ef90bfb491963d1e1f690ed74a19614121f150a9487ca42ba92fa5860e8de967542084a93d2ce10416953ba58b0e8324c3d460aa310404f69614121f1518d2831343d9208c90aea4c69614121f150564877242ba936a5864987c4c2e263621055182ccc2f0e08d31a52c266c2f8d24a58f6085fc47df21f729852c324c3e660b3305664bc9614121f8d1ddc87632764b1715050e8224c138615c305e1828bc3ede1daf0ba7827942f8a0a650fa282a144c4b15cb063985b2a544b0a6b060e4c896121609889112c30242e2a08930f39825cc1616161b04c48214c2cca1de515624df1614121f150b58856243d9208c913504f71614120c930f96832b43b1939c586048242c15162af904c44fb162be637050eb987acc12560c549562c5c5410e61e730639825cc1456161b11024e3163f320ae30f624c316101a1dee9062c5c0c3e713f458f518240c3e262bf90fa14ed1641d2174695a2c300416f21ea10abc4f51616f2169b04dd4d51614a20b7892a2c20043ed23e8104a58552c18e61673043987e2c15021fa11922c5a642eb122458b8a829943ed217591222c5e2c3f160c730b398232c3d962f85850282a126f0b0c5513c2c31cc14553b858639821ca570b091505bc4ce1613e6097304254f616186608d296c2c21ac2ce60b1a92c2c2e0c2b061e5894c2c771c2f8e0c9b04cd85b1c2f0e3c789342c2e0c2b0615589542c214c5d421faa9142c5c54113209e514824d2162c3a1f430ac185d743d4620858b5a87f727e0b0aa306818af626e0b1715044985bcc2be60c730eb98306c12563d6904298779418a929058b8a829943ed217591702c5e2c10960c7304b98306c3c5622059eb483152780b1fff1c0285a3c2efa0d0e9c02c7ffc3efa0cfd0fef480162f321f9919b44bfe6780216c29bfcc266c2f0d27f9855b85b8c2ced2bf99b3c8271a67f3096104a048fe619360b069efcc28743d061d3305fa829e4129a2ef898fcc7f1413ca0c549f7cc59cc18152ef985a282cf43ac526f98bfc87fe42fed2af98eb6824a265f30a4b05a589ee279f30801043085984150124f9907c87c5271f31715044c827942e8920f9858182b9419712f798f3082fc4552217509dbcc2a04193217b899bcc324c3b0e178716e08326c133616c70be385c4c3e261f631aa04b9e63b7a37389b3cc266c2e8d26798b0e85e7419260c530b018eae278f3161d0b898bee43e2524798f5185d7270f30bef0f6687fba60f315cb0562481e654821f429fdccd88415852fb98f5182b8c2eb927b98aec85ee2777309c90b584aee63a8e1747064d8266c3b8e09c71e90496e6139a0bcd05df4a6e6139a0cd698dcc236c2db60c9b0bcd85b1c104e2aa09d5cc7e0c3e852ab9860485c54112625d90ff64b2e614120c490524820345c8128b98ecd8571a61731f130fc28fce63d8e2f398b4d821ea6e7315bd05ce49ce6181217150449825942aca2ae09e9cc326c3c4d2d3985d1830ca6a730965062a494e62ce6154a9c9cc30242e2a08930f528269418a92e398400821cc1516172b045582a04125215750e90827d268730ce905ce490e6179a1dcd045f4a0e619f61efb064d8766c3b8e15c7155049f6611a61da315ecc2eb4186533d98fd6830ca47b3097305054f76611d20a8096ecc25942e221d3892eccb3642b5a09d319104c766143a08930f7e827f43be936d98aa58fa024db30cfb0f7d8326c3b361dc70ae38f48259b308930b95822ac18361575042987a0c3be93f5984008242c16160c7304b985bcc3ce617511eacc7e8414c20a809aacc224c19260a6d0ab68214c19a608d3172cc7d8c196536598600823842ac20940952cc75d43a8e0c9b04fd4f1662de609f30639825cc12160a0b16484c1667c420c00902cc302411261e6d19cc831cc12160c1b1b884ce6618120893040582eac3bd60bf10bf8879343a92216104094fa66181208930f56826b461320989120c8242c3c660c730405877ac2fe2170d04094c26618120893061482db417e208531d8ccba8410152b198400830243f560c6b0535831cc12e61d7304398242c141615f305f885fc4185209890418825247b9122198fff875ac3bd617bd0bf14906618123ae904494a0662d360cba980cc20042e2a0a810ec882d442ea21ef90f884afa6176a175c99f4cada42e8d23e98f718560c19652de9840185b0a6bd31d650ae9497a63d5a0c090449826b443d309890f85855b42ee6091b04294eba63d5a09ad15704cba62ee61f0a9174c33ec2df62ce9864d8266c3b8e3e409c74c31cc101528e985f88c3a610e20a809074c266c2df53f698ba887d442b22) (ReplayFast.packedGroup 6 0x33f89881c226c3d360b9b064d8266c2f361d470be38211c5901220384f987d4278070c0904498242c183629a09c01c7eec61fa30038bd182912400715d304294fff6182608730639877aa4ffb08730f398aff618e609730b7987eac16163be09afec300419260b831ac08234c3b0e08470be98774c1936179b0b0382e6c6fba09409e7ec58747c2a2bdd04dd85d742d360b86987ec58742c761fbb04ec82e1417321d990bae878143f0e1d9b0bdd4b5f618021f1506498250411360a9b0f4d8c6f41936169b04cd8240c2c061f9b0ea3826ec2e7608d30af082b0c17b20915046882de27f7b0c010b0e877042b8209d905cc876642eba1e0510204b6f618020aa10450827647a1a1d7898dec226c19361f9b0b1d8751c15860c010b0e82a6c3d360b9b0b4d8266c2f3609bb0b9d8211c45da175d05cc827642fd21dc105ec8578411a21d789e9ec2f34147d2d3d8f8a82c945c7a33791450858142d8e0c9b0edd4b8f63e2a0b250f628cde45142323d9ab6859ea447b3bad0b8a4f0f613f21714961eccf942eb9343d8fff85e2c3ad61759046c85ba417793fdd8585826225fbb333506004df76180215c105e08313257bb0c010b508943247bb161d0649857742c0628c10f094e77618020ce1169a4c7763e2a0aa50f894fb763e2a0c9305528f5024dbb0c011e008e3741282089b05cd8326c2f361d47188e4e37618020aa106508228466ba358113ce85e1c4b72099b11ae4cd76653a0ac291aec7c5419260ced0b9d856ec2b0e22ed0ec182e0c6b0208d305c382c0c2d360bd90b8382b1c12f20c150f0a8778c11da0acc942ec5c5413661f95054f82ffc2dfe2ee493cec7c5419260b831ac08234c3b0e0b870bc38774c16060c9b0b4d8266c2d8e09bb0b9d87c4c17b2165504bc4ca763a8e0c9b0e9d87aec45d9349d8b0e8771c2f8e0c9b04cd8751c2f0e268105614dc76694a3c00938ec5a542b2a1f95198ecf5a4558a0c1b048d831cc2ee6080b0f858d072623b084711c0484763f562a1d06354b8762d8e17c704238bfb2743b1dcd05874a87618e6097304398242c1416341d8400830242fe20bf10518878c458993fed8bc88f9d25fdb1f150652881a24fdb0b2305f44efb63b0e1787064d8266c2d8e17c7102a4d7b62bba175c92f6c7c5460b20aa51bd04c7b6183a081d0eb6897a25ddb17510bc88764475ca0c1d12f48207245db0c010f8a8324c154208a11f0a875e4122a31d505ec4fdb62be62e650eb98a8924edb08010fff82f34139a0bbd0eda82c8411b1356d864d85b1a4adb08510ed88e71252db1715190682894101d3e6d8bc5875ac652a0bbd066c4e9b62a4208d89536c5db417062e589136c2e74177a1e6b0639875aa48db17150b32830c418aa09f1064287914140937ad8605859cc3d953bad8532824e2575b35ad0fa84ceb61312085305b28b6b63fca0c549ad6c28742de61ef304f9831cc2ce609730ec5879ac3d960a0b0425827c4652a1759066c82e742b3238ad866e825143d0930ad8b5485922415b1715050e876442ea23f590b7987bcc13e615f30639859cc12e61d7305458232c2e5608ab0f358306c3d96084b0495855d47ad2202d062a8cf34173a09990ada82364187a15f49016c30242e2a08950b328262413221db1157c4cf362dd23b4d0bac85914140935cd8f8a832944f52266894e6c2004143a16f30f79827cc18e6167304b9821cc11e61e6b0f6585bac10960a810ec88ed342e460b9d0b42826642b6a0af10f904ed36143a16e905428337419b13d4d8400830241126085315628306c12360a81063985dcc2de61f0b14aa85d42549b08010604858c418622c4d8540876c41311244d850e8f95419b1284d84008302415021d310a908552412921d3917fa4ae362fe23ba905f848e362de61ef30639859cc1496154b14c6c77641271318d85e68245a431b0a090f8a8587417b2308d05bc855e414a21d2905cc85b642b12175d0aea8580c2dc9308d8f8a85874192609150f0a8234c14a21603186a875e2461b35650bf84f4362fd20bd89686c2d4412921d309286c300419260aa11bea8f852421b0c150f0a888325c1b0c450522854943c093a0d85e68563a541b0bcd04674c8362c4a17149106c5924781b1e05065887e12681b1e0504f1832ca701b1d9105404a0363b2217509806c2004143a166914fa4bfd6143a08d90bac82b7417d12bf58e9885fc267eb15c104a048fd62e2a09f90f874b7d62e2a09f90e9b497d615020ae90bac4a7d610020a1d053485d643a6d2ef58b0e8771c2f8e0c9b04cd833ec2f0e23b49e7acadd4780216c30ea382d1c2e8e0c9b0b4d8266c113609fb0bfd85bec42e92b758ee385f1c3f8e0c9b04cd8766c19f60bfb0f4d877ec42eb1d751ff24f9d63b223ae4973ac587419260bfd0bef8203460b235b504614f1d619360bfa963ac26ec2d360bc6923ac2e0c3b062875846985d7440eb37f90be34fed62c3a1d470ba38326c13361d870b7d88ed62eba0bb504ba4b6d676ca08f49adac751c4b6b0c9b044d4e6d61336090694dac7c54170609150fa1857543e8e1d9b0fbd4ead63aea0af4955ac30043e2a0c930550822847c2a097905c182f6415ca08d2905ac30042c3a0bc10b5a825042eba1d831f0a4ccd6154208a104bc4f4d63b5a1fec969ac7584128135359b1a89a024a6b0a730f39859cc12e60cab0f95855d43de9363586498780c3e860b8313ec4c8d62f5a0bc8911ac326c3b0e22e8961ac2f642af134358f0a85922486b0cfb064d8761c3b8e3c0111744ff562e2a0a65112a4df56137615bb0b4d8266c178e1e4716ea4f7562d360a2696eac7af43dc608d292eac7d0c2cf21f3894eac7d0c63ab0b0304694875617061f429f6ac7c5419261d8705c385e1c1936169b04cd822ec137617c7127c8234c17062b84986ac2e642eb920d58b0e8226c3d360b9b064d8266c2f361d470be38211c780220789aaac76ec2cf616050b624a5561322098898aac226c1281215586398242a7cab32951d2a4b956770a27949b2ac7d44670a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c009a0dc300414120c93157587e9410ca0a67052b874bc2fd21f39045d832ec15760c9b0b4d8266c1136085b0f1d831ec13b20b851cee8e40c15420ab10af04abae79d622f317b58e5aa79d70c010504830442c220a490f0b832e478023f6b9e50822ea5ed70c0105048574417a208490f1b8765c78020b850ee38326c3f75396b86008587419262bab13d585f0c18460baf0bc287eec10f60c7b18598326c2d36099b044d8216c3c760abb04ec82ae473ba3d2a93d5c96ac2d5e3c0095d5c771c2f8e0c9b04cd8faac3d3639dc92d5cbecc7d560c9b0ee38777c78013eab860087e6c2c7608bb15954eaae2e0634ab1655898ac2fde272a9655c98ac3b3d34ab8f8a8587419260bfd0ffe826bc3e8617650bf48a42a4e57200b1de587b7a565709d9141182ae47a570aa10648857826a570c010f8a8587412d215690eb4832dc13b217031e85498ae14120c9317e582e9410ca0a67052b827bc193e1d2f0bf485c0c3e723e8b1a854bf2e4596170304cf8ef2e18020a090f8a858745d9615d105e885e2410921d970bb285fa47d16210a9765ccb2c3b4e17e91f4589ecc59e532cb91c58f32a4597170310054f32e2e061ddf1979828243e2a0c931bd989ecc70960a5505728339473ba1d61044d82a6c3d36159b106a8326c2d36099b0ecd858ec14761e7b056d85f1c2f7609d90b248234c2c0a0b331342879c41389384b90258326c113639dc9025c22ec3a8e1f391fb18e7742fb21e9b04cd85cea471717031f4587cba5b1716f30af9831cc3ae6090b05358e5a410393e8b8600828243e2a0c930bb285fa44e16169b059d832ec15721f390608821942fb21d8305cc87d0c67d209d89385c58743c760b4704ec832f43e853d0b8bb28c42c3c75350b9eb98e9cc193608ba9485c2d1c621728190f9c4842e170a1fbb043d831ec1936169b04cd874ec3b0e1dc705a382aec2c4e175d0f9c8d8d42fb1200b8f8a85874192617c306118785c175e17650bf485e143f76087b063d8326c2d36099b0e9d878ec168e0abb04ec87ce44baa17d89979cf3cc45e717e90f974f3ce3e5e2cf38600828243e2a17651eb98e5cc18220b81055c832ec2d36085b05a385b0c181a15e09eb9c587419220ab114d982ae272e70c011d398326c3f36163b045d82764504620e29d39c30042c3a089b0ec3825042eba16b50bd187f74148e169b0f1d82a8413b12fb38b988eaca6f671d61188049ece18020a090f8a858742eca17311d59830442c220cb914d9c22ec15760c9b04cd8761c18f630030bae4eace656639dc9559c2eb45a7132b3844d87a6c1936099b045d8e00c2e7617d90f9c4c2ce3f760c9b044d8e40a5e6708d30481887524e6717031f504ecce19261d470ba387d1c1936099b0ecd8771c138e17db0fbd85c4c64d228c09719c7c54129e093f0bbf87ecc6467080d1119c5cd42e0627649619c974c2de609f30af9831cc12e61d730bf98282c14d623d3040e4ef4e181215f106148b14247a70c090b36875b475862c5092e9c30242e2a1fff150987de4132a1d9504fc87be44f862e1306398302c14161e0b0f358306c2ce609730bb987dcc13161ecb0e9585bac18d6081b060e8207452260b510b1482624106209ad0ad6859b42ada28a91ac98cc8c4e46259316c989d8c61220afd05f382f5c3eee091f043f87dfc17be154f0b5f854fc5e52080d0b8185f342e6a3cf496c9cf44c532535939e09828724b271d350ef487b0253271f15050e8224c3ffe168504c282f0c2bd23091199182bf4123e087f0fbf8323c17be154f0b5f85bfc2a7e2f29040685c0c105a1fb30652884842d853d13850e8224c13861723048e8c24252270c0906888a04242271fcd19bc4f84e1a2209889709c20042fe22fe30ba082d42542708011a09830224427166d040e4f04e123a0d1d18484d04e2ea21f510ba08344413121fc90b148f5925fc70c090bf882fc410621fc904c44cf8e181209490f884f78e13e60c6b15f04d78e18020bc10af08f8c4128131e3940c82d1a43c70801060485fc417e22b830f108b43255c70c09060e8207416923de10f888242c18e60cf29471c307446c6081c9071c2a842bc13f638b1d822ec4baa09d893b1c2874112609c30ae18204a46c709ad0f568f00a5ac7179104c44d58e135a2b8092b1c58743a8e0b47064d85a6c3b0e0a470bae820643d461fdc9531c21cc3ce60c7304b982c2c495134638ea382d1c2e8e0c9b0b4d8266c3b76087b04e387e1412260ae30f024ce8e3a92098891d1c28243e2a0c93052a87854122a1649046985eb471413ea39b5185d725d471619055c4da8e3b0e1787064d8266c3a8e17c71e008330a59471f150edd859ec2b8a1dc50a928581241471619064882ae25e4715c50f024dc8e2f6209889391c287412be08df05ce4cc8e143a1ec3067f82e725a471f150b0e8751c168e0c9b0b4d876ec3b0e087b0bae878642f462e0c9511c21cc3ce60c7304b982c2c4f85342395248a1446aca081c9411c22442e060ab89011c28243e2a08db1a1a8cf0a4f87080b0fd589c0c183933c386008226c3a761ebb04a082f64568939c38e9d87aec17b20b7890e1c28243e2a0ba90fd4859224d8717d9065c4eb0e106209889561cf60c180132c38fd882a0245870c731e61c202c2fe12cc3864d874ec3d762a949c61c9d0c7e8528c38edd859ec2c0a1ec49fa1c5c542df21f69194a49d0e2f160c4b0639875cc10e63d4384858582c57053543850487c54192617690fb48313c15720a55067282b9474871649046987d8c2eda0cb29e21c2004730617149a21c30ec2cf61e590ae24a10e140a0c849821c77ac10360c730bb9821cc12161e0b15c1c5fc4549a0bf091c1c24942e293d838550879625b071f150fb2832c414893983846c87d641182370290c1c20042e2a0c1b0b0d8246c18e609730bb98202c3d16178b0f3987c2c2fe20bf1046c87d6411822a4d1b81c5be417d1270396488207276070c1305098cc0e14c623038f118214a7a07161d0649877f417fa08c29c81c30043ec2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010b0e8324c11760cbb055d8326c2d36099b044d8771c168e0c7b04a089ccc156216191e0085f0c1489278f860082104731e258f19478c41c780222a1121b4963e551e1f149cc7c7c542c3a0c930be187f0c10460c2304a98f23c551f0ad51947c9ccc54b22db49e47c7c54521e27330aaa827546a1e0c9b0e9d8a7dc3f0a3b0f1c87832e2761f0cbb0b5d85a6c2f360afb04038cfda6a1f1fbb1dfb87e12721f2a0f0bec4a43e168e17470b4d8266c10f617fb0b7d8cfdc3f092a0f8600833b411861e7914fb87e1419623df7127b8efdc193615db0f4387db4194216a89dfbc33ec17f633f7921b856342de93df7850489bdc2c92243714b28236a53ef1fbb063d8326c133609fb0ffd88a5a4def0a090658856342c9216f51e3a8236a59ef091113bb4d3de7aee17f0927bc5f342f6a1571121b8333447f20cfa97bbc27e46f3537778fe885fc24eef171505d0899a4131e09f913cd4f5de1016160b0639875cc3cd60c4b12264c5de141217150f8a8b3ec506e1ea904ea825544e6631030ea382d1c2e8e0c9b0b4d8266c11b61d3b0edd827ec3b0e1dc70f13832ec10f617fb051385bec4cd228b705f7878fc2eae17670a9f822bc2e7e0b0f04fc87984686e382711ed875d43a520cf5056485922516f0c0105048324c2e6a2297064882a4412821649121b82ca45c6e2ab30469894de690e158d04c68b48c3f0a15831a064b8de2e2a15a70acb87abc3b5e152f05578203c13f22f9a9a1bc24444f352437860085a8412e92837860087c545e2e08af0b9a8d95c4e6631030ea382d1c2e8e1f47064d85a6c13361d9b046d874ec180e1dc70ead820ec19761e070b7d87dec2baa2669106b832444eae0941068685f3446c920d786498c8cc72b60bad046949d5e14121f15064983244152216b10b24834543c2a08d30bec82eb43e72084d0ed185c626caf0c01050487c5419da15550ed98f0043b8e0bc70be387f1c104e0c9b0b4d8266c3b36179b045d833ec17f61d470eed8261c3d3617870efd85b6c11863c970be688a5c19220a9104a085924194208a112cd48a5e3aea08f49e4bc30042c3a09750b50822f41282175d06488246415712f17860085874504e23e70b9a8e85c78021dc705e38326c2d360cfb0ea3823ec12ea08c30b50822f479ea08749d0bc30041926273318818751c168e1747064d85a6c13361dc7051385bec55660975046985a8472b633e786488250247cf0c010b8a87c54124a21a713998c40c3a8e0b470fa38326c2d361d9b046d874ec3b760c0705838761c3b8e1d5b04ed832ec10f60a87051387dec121a15d50f7288a1c141225670b248e61c3e62298692b3c3004141217150f8a8587419260d15143282aa4142a1e150469859bc2fb21dcf0619832e43e7217dd064885da42fd2175d057c82504161e1fb50f3082264119a17590b1f85e2c12c60c7106398c1e2434f0c010f8a8587419da15550bd98f0043b8e0bc70be387f1c1936169b04cd8766c2ab608bb0fdd82fec190e1d470463879ec3d360bbb0bc387cec3bf608c30eba8e09c19220a9104a087ac418da17750f9a85d743f461f3d065e87e143c0a0ca10ae24e09e768e161c9413c7c542c3a0ced1e838b11c2aaa17b31e008771c178e17c70fe38209c1936169b04cd8766c2f36155b045d87eec17f61f0706438751c118e1e7b0f4d82eec2f0e1f3b0efd85b6c125a08c30eba8f51c18da0a911da3c32e4157217d90f0c89a027a8f0c010504858742eea0cf50f9a822d41522175d0fd1825042c921eb10f9e832f43f0a157117914b11e3e2a27330ea382d1c3e8e0c9b0b4d8766c11b61dbb04fd8771c3ab6087b0bfd82a1c3ef615d50b3a8aa1a730f0a9105e44a61e19261eb1054882ae472b61d851ec249a1e760e1eb112434aa1e180234871143cec1c490e15c10f584d21e3aea17749243c28243e2a0c9306768ec1c2c920c6d050a82f4c77293b07864982a4410da395b04694f41e14121f15064985cd4620e38db13994c41e18020a090f8a858742aaa3c010ee382f1c2f8e1fc704138326c2d36099b0ecd85e6c3f760bfb0ea3879ec3d360bbb0bc3877ec2db608c30eba85dd411ea17ad04c68563419221649052287e1412821e190f0285d7412e216590f9e8571259f70801050485c541926152d0f96832b4155a16e70b6b825dc183e085f043f824fc2d5e173504d485dd417f617fb0ffd8326c2d36099b044d82bec168e0907046185a0c3fea2dbb0be682afc2cda081d0fd5831cc10e6090b0b95822ac2aea1df50ec882a0418c22c3296ddc300412ea0b8d0b5082ac4128131bb85048324c49762e751a9d87cb4195a0aad049f85abc2e6a1731051688cea49771f3f05d7828b44a7530bb8f8a8275448423e6113994dcee1936099b0ee385d1c66773c01139948cee2eea0b8d169dce6d43ff5353b9e1d888ea4a77161d064985f0c10460c230f9f85cd42e621f8d0fc28341c2f360a7a911dcf00448753c3b8be38266c3d363058921dcc40c60b1383b9900825aa50771e190bd187f72407738e90ae54ff6e5ef21f910f4b4df6e197231e30b614ef6e7112342295edc2e0c3f2215ce91edc30042c3a1f430ea382d1c1936169b044d874ec3d761d87065d832e4157217d90f0c858642ef2175d052c8250249b71e190f9c4e36e3a8e0b470fa38326c2d361d9b046d8771c144e1f7b15598575411a60d151cad82a442c91395b94da8d16c2d360b3b065d89b0a5cb70af91b2dc7e442ea1265b860085874186a16350b8182244181a2db49a2dc7c5419260b7b05a38575411661f429fcdcda8418952f9b84888de6e3cc2279b8ffa8b62c3ea12b9b860085874186a1635047a4b66e12220ab89acdc75cc1895259b8fb685aa273370a91191a4a66e181a0891067a4866e3e2a352b1d5587d542fbe1703170d8559c2aae09ef052f8337c3b3e172f1e0085fa43b8e17c70fe38326c13361d9b0b1d822ec3f763eab05dd87cec13b21f390b9885f64170a1d990f024b86e683608af049f85fbc3ece1f3f0fab85fa45756) (ReplayFast.packedGroup 6 0xbfb06438751c2eea27330bd9831b2fec31f15046d876ec3b8e3c01139982d1c2e8e1f470b4d8266c3b3617fb054385bec3ef6177504ba857543fe22486bab0c30043e2a161d064992e843e4a44610f6185f0c18461e370f7b87d7c19fe0a530f9f984844e661fb30bff8573493027261319087e12e4c30c01067682cc41282089b0f4d8326c13360bfb0643857ecd6014461860096284cf42612113998f0043b8e17c70fe38326c13361d9b05fd87a6c3bf63f64b3d0c300414121f150ae882f44cd414ba18600828242e2a1f152450833442ba20bd10a938315c3dae0bd70b1b878dc3eae09a90ee696284ad42172504528963c192e15370488826cc5eed56a18f8a99a863f0a0b850f0c9f28419361d47046389ccc3f6617b30fd15f28613f61dc71e0089ccc168e169b0bfd82a1c3aea6d00ac50c7eec405e087aa450c30043e2a161d0649984844e661fb3056a890e4434e1ec30be18308c3dee1f5f067f85ffc93026d213190c7eec53ee0c9b06488c552da430c01349085e142c3209410f588226c1936155ab490c5874192617c3061187e12c2430c010ea382d1c1936169b044d832ec41460940b310c30043e2a17810420830842d02514105e28335415aa16550f92854942e4a08a51399890e43a8e0b47064d85a6c113608db0aed876ec13f61d870b238771c3ab6087b0bfd82a1c144e6bc1054888a5ad7830a090649833b42c921eb10eba9b4042eea75c10529831b2eb830c010b0e8963c3c0a091106228d5842ed21e1905d0832841142175d12ef85aa4107a0c33053685ab4b9820adf049b822fc16fe0917054f877dc423a1ff505f6573062e2a0a1d0449826cc2fda1fab0635831cc12e608730485879ac1416084b0bf589d8cea825b410b4e85e4c3f2615e70aeb8d0742a7d5b41840082874aa8217d50fea8599c2cae0aef0fcf824043fea3570baa0cb7d460195541a4a08225c161e0a0f045387c3c683949418b8a827e4489951418f8a96a044e661fb304ea85ecce8823c010ee385f1c3f8e0c9b04cd8766c19f60bfb06438311c2f0e1dfb3280825d416c22826ba20c5c542c3a0c930f6185f0c18461ef70faf833fc3e7e17ff0ae6926042b5247810ffd9d60413360c7b0fc251e0619da43810fdd831ec1936099b04fd85a1cd60143818b8a85e142fd2098f0f1293a02eb030bfb0ffd8326c1336089b05ad8c1643d6149818b8a82a4453ee17850bf488e0c131e09a92740c27e43cc21f850bc287f442ed234f6ad40c28242c3a0c930ea382d1c2e8e1f47064d85a6c13361d9b046d876ec2cf609fb0ec38771c3ab6087b0bfd82a1c2df608870fbd92c042f860c23052987e14b6020a9104e485bd2b6030ced3580c31b4690d4b0186008f004bc020ca10eba823d415225600b680c324c19da08f53f0085dd2ca03161d0649833b43f6a175d0eba8786411ea17750fee9f80615226c00af00c7c54487615d513438d21aac030c010f8a8255448421eb10b508300412ea0aa126008d21c19260ced3600c2f4c18d94c018b0e833b4148a1f850f0c878142eba15c51a318578c125950018b0e8324c19da17fd0ffe82d4c2ca63d0305a385a6c197617fb0543832e42eea0a9106364a7fe180217150b0e8324c161a2a7f0f2e82bf43ffa1de70eeb85f5c3c3e1fbf057f8f40c3a8e0b470ba38326c2d36099b04d48226c197616fb065c87ce412220c910bf482504151e243704fc879842d9a0c2d0f7f826cc4f352a7f8600858744a5e091104488324415222aaf159f828d42c6a0cdf04208a2fc677e0cfb1b9d85bea677f097505168aafc19361dc71e0089ccc168e17470b4d8266c10f617fb062d8f2fa757f17e905224aafe3f361fbb05fd8f2fe13c217750bf4826342b1a0a44945fc7c5415aa1f250b928bcfe4e66174704cd8316c13c12b3f8600828243e2a161d06498fe7c178a0cd5056a859542a4a1725045289ccc6ac21d4705a38326c2d36089b046d8576c3b0e16470ee38291c144e2ab3141d8977c3f8608230f1b85ffc1282164905e6893dc6abd25df8b8a85874192608d30bae8a37c19a21527062b87b5c17ae1637064b854dc13f21e6104d982f344f3528df8600828241282164906008324c2b061fb5065082284154216a90b9987af26abf0c010f61828dc3ebe097f04778263c2ffe1dbf06388258c3cc20bf1065082284101616a90639829b4155615ab0b06855327f3f17150f8a858741926201f0f6185f0c3f860c23050b828dc3c6e1ef70f8f87d7c12fe0cff1ab08ec7c15661fb30bff82f34124a271f064d87eec3f0a17850fe885da42fd2098f04fc8798469ed271f844d8b3da763f0c010b8a89ccc40161d4705a385d1c131e0c9b0b4d8266c13f216250f308226c10f616fb04e3825043f0a17850489890dc3fa217690bff85b3469ed201f8600828243e2a0c931d378751c168e1747064d85a6c1336089b046d876ec13f61dc70f13821ec2ff60a270b7d8f004556608d31877825042c922437068a8f41c165225369877c30041412171506688574417a21527062b87b5c17ae163705c287e142b5217e90ad18325c2a6e09f904d982f344cdf0ba113cd4e9be18020a090f8a858744e6608c304ea8f0043b8e17c70fe38326c13361d9b045d87eec19f60bfb0f4d85e1c3bf61d750bba8eabc2ba20bd117b587e143c32098d1b57c5d74117a09749d57cf41c792d2aaf85048324c3e5a0cad05568275c14be177505fd85fec3ff60c9b0b4d8266c11360afb05a38241c5b7627330b6682acc59f5252f850487c541926342f0f968275c14be1d7f11198b8cc15661fb3056a82f34637631769a17cc33c5d9e1e3713e74a0be11760cbb1017c326c2d361dc705a38ccea4f9f29cf064d82fec3a8e08f513998f0043f8e1d750ecd877ea539f09fb0ee38f0047d9f1d7516da4bb3e18021f1513c78ad3c15aa27330ea382d1c1936169b044d832ec5d4609409867c30042c3a1635066f8ae6c5b6a23e505fd4ad3e18023e4f055c858641282089b0f4d8326c13360bfb0afd88a5a7c9f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc730615879ac18361f1b05ce98f4411b21d3d0f4c854f415320c130bf5825cc3c5645090ab6874cadf930a1d04499b72418e6178b0ef58236418260a130e9e824cc3c460b9d0429825ac12e6161ab6e4c287411260c2b0f3582e74c7a208d90f4c82a64102a15332ec454726143a1fab3d28831aafd930801050e8224ce6120bd5041a8599c16020c9d39448788c8f127e4933a49e3242fda1fab0635831cc12e60c1b0bf58214c12660c12bc64c224c2a660853060d8286c18e616730bc5877ac2bd608d90609875142cda0b62b3a4c5c54112645490bf69f52418261e33042989ce46f0a0c1abea4c5c543bd617eb0639825cc78061e2b1a9c51526181217150fd5859ac18e617730485854ac8293353904c45f92618121715044985824bf12404906398762c16960c1b1e018214c2fda0c6b0b35825cc2ee60a0b042585fac2a560cd9046c8304c18aa16330b31820e417e215990fe4831e280931fab184c85fb2bf130c090b8a8224c3c521fe5154285fb28f13089304d685c34db120853120c8306c18e61fab0eb6976263fea081cb6c4c224cb5120c130499858cc2cc6698938c482362d3134189066c9c62618961d730b0585fc2831322c30b8a8762c2b327a89062a878ac12e60a0b0bf85ea2610724f10ad44c206c2ee61e0b0bf85ca261812171504498284c3bd60beb0bf587fac10360c730b39825cc3ae6177304858306c135609f30f158312c3c161f0d066c826b43d5a0989042987f9417e20c550fe4858e43aa17309840083024143a710931e8823649ba21d3d05f085f8495e20c12a284c5c5411260853040a8559418a97109850e82e743cd60c730405877ac14267fd10b8685fc2ac130a1d04ce85674182e0c37044e9e14294130801050e8224cbf6243f104ce8270c3b860c17061b83474113a276323a8877ac17d617eb066c8236418e6167304b9821cc12160af304c5826ac13e61e2b0635904c4e26209ad054087c4412421d50a1f8c200418120a1d3b788320415a209d10f0098bc417d61feb0b39875cc13161d2b04d58312c19b252f1054687b74166976f1840083024f9e20be10bf085804c5e24af18bf5825ccaf2152f18a9189fb2c5e30a130a91912c2f9e30a1d32d8963c418e6178b0ef58236418261d3d2518563c611260873048582aac3cd60c1b3b3893dc414264071118153dc610020a1d05f585fac3fd6167304b9875cc15e609ab04f9831ac189617ed066c82364e2e20a8104cc82484173a15230f6e85a3492e333e30ea85c5c610020893046082b04111a168d0f068788c4c8176718400830242e2a0a1d0449826b43d5a0989042987f9480e20beb0bf587fac2ce609730eb987f2c3c560c4b062a8336411b20b650b7482ba4bca20b9ca038c304c14c64a30afd8c5c54112616f7180685e2c3f16084b0625831cc2ce609730eb98306c3f961e2b063587fac18260a130f1182c8cca6165b18400830242e2a0a1d044982f54106a175f048082c7489621deb05f585fac3fd60c730b39825cc3ae6090b060d8262c13561e2b06258336417d20b23054687c343a921f050f56980c28963171504498304c14261e2305919acc417d20cd90bc587e2c10960c730b39825cc18361fcb0f15831acca616b318b8a8224c3d16098b0ac5831cc2ce60973060d858ac10d6082b3298c214c12661e33062a85fb4135a0b64b898c200411820ac10546504c610020c090b8a85fb4191a1f0d066082fa42a621f0504c4878a418a94a31860485c54143a089305099ff442a461e230591826b4173a1e6b04b5831cc12e617cb051582c2c2c3633acb018c26245b5a0852bfe8c287411260c1305098548c3c460b9d0f35825ac18e609730fd58586c62c217ecb1e8c312c8ba21d730f1187fac14254dd1850e823649aa21d3d1ffe517461126178b0625831cc3ae60c1b0ff58214c14c60c12bf68c23a416220cd90a9c894e43f1556d1846d8b98415b616db04cd85e6c2f0e0827286854b462e2a1f150efc87f3c9e2209650b88874e42a9616730f7987e2c2c561d51046c876e418a950d199408b902c1a31d3b0f5d8b0d2fea3089b05cd8326c2f361d4704238ca042d854751850e85e2c18960c730eb9879ac3fd6276305ce50d462a460ce905098fe6c19b14d51b0a882002eaa3156b054085dcc16e545518bc58312c18e61d7304399c5461216160b1a0e5854619b208d904749794613320a80b728c28742c3e171f1c9c828ac3c567a518639825cc3cd6084b0bf582e7488a208d8a128c548c14265c518ef58206c18e6177304398242cd62144518e9e8304af0a30a1d3ac8831cc10161deb13b182e7412d6156b04b985dccdb214f91850e87ffc44d9579184f987542cf23174b043c51e46181217150539879cc2ce609730ba582c2c13120b9105f2829e2db230b0b05b98d072eb230a1d04398242c3cd6341d05ce8782c4ec61773040d546463c6224a4b0c8c2874aa220c7304398242c3cd6341d05ce8582c6b363294bd48cfa8c2c395a9184008287414d216690b5b879dc16ee16f70efb821dc3eb2178b04258312c18e609730eb9831ac2c161feb0bf88284c14621e230b868f00c2fd94f11860485c5412160b4b04c482f9417220c78b588c782c68394b118504833b42eea08f50ae4831b2fa2317e5042957446181208930ed2824e4171d55118fff8f9b2ca2309b90a9c5144613f61dfb064d8766c3a8e1fc717fc544462c2a08d2b088cc8344706158ebf08c30043e2a161d0fec85fe42eca521104b4875a43aee08f70afb8a0bc3e715211850485c543e2a0c9314ff94004f3c2152d0f9682ab42dce16d704eb8307c14be087f0abf875fc127e177505fd85fec100e0c9b0b4d85e6c11361d3b0ec382d1c2d762733046182acc3f6638270bbf899a4122215cd0447827e42b52266ebcf0c30042c3a66213ab0828d42c6a1557066f87604619e58a1044882a44517e78e1064d8771c7802273305a385d1c2d36099b0ead85fec150e0c5b36809138413c21eb11d5f5138661767f60bc70c7c5419da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8139828283c2a5e1faf0b4c87ec4a2f2203b05625cc169a0a0c8f0f478203c181e3d691d8c945e29a0b0a1d3c8287c743ade61050f575e416143a76050b4c90414113a1daf3082c9d0cbb7141059eb48286c2ce61dcb0fd882b12ec0b092f0fb7859bc12627a059eb496816763217f0b502d80142c394a058b528219c10ae1eb7048f8227c663a17eeb602c587411360b9b3fa88326c2f361d470b638211c15861f133ffc85c4ac00b0ac30b619ffe63e7a35ecaffcc761c2f0e0c9b04cd8751c2d8e17c73dfcc2b0c2d861f130b898774c6e8153f98b0e8324c3e26171304d185a8c62414df98b0e8324c11c60ae31590517e6143a1f691142954443bb208dd111e547e63ffe0b0d297c827fc3fce1fd70e8f87dfc7ad20c1b048d831cc2ee61f0b05d09cbe63fea24a8a97cc2004143a74f90bea82bbc17424cf98ffa88422e9f30c090f8a8224cb8f216a50ad287e9c3f2e16b7060f8587c2e3e0a9f061682e84fc72777986528283ccef31f15050e82c94114a1faf0a97979e4a2f2080b06058582c18e616730eb98572c3cd61ecb06258ed34f3720b9d24bcc28f43c7a1f44a8bcc20042fe20bf10b188cb0abcf30a1d0439829cc16e60c730b3985dcc2f1616cb0ee5855ac769a0b9d0f4c82364147a1f44ae3cc2874ed721e9d0af382f9c2bae0bd7048f821fc123a1f1d0b7f830b4c0f30c090f8a82e846b9a0c8f3c3482c94114a1d6f0f5789d0cbb7208730f39831cc12e6080b0585988e42fe15db98fff9e6e4177a1d6b0bb5831cc3ae63d42bcdcc200411b20cd90b4c9c6e615d20a80a8dcc252c2a960c730b39821cc12160c0b15c15dae610020c09315c82b442da20c371eb48306c18e6080b0ef858ae617426cb8a15cc20042f420c6105405b2e614121f15239c87e24109215270f8b858dc2a6e3d691562830b41836091b063985dcc10161f0b3f1c8229457061d96a39cc2874112674d90ace8270c2b860bc3060b8585c113e157f068e8227417fe0c2d2e1c8202c18160c730b39821cc121615cb0f65918e4fc737fa905618da942d8e0c9b0ec38771c5c8146398f8a82c94114a1f6f0ed782314549a1684b11cc2fc418620bb104c4570e65b5235cd3a1c530e64f523058ba1cc200418121fff05f885fc493b255d90439879cc18e60973067985bcc3be61e8b0bc58252c3ad655110b2582ef4118208d92eec876bc48ca0c3104c487f2492e15dd98f8a82294f5b27fa916f4557663e2a2b830ed782294ff527cd905615276610021fff048582c2c18e609730bc5875acaa221e7305de8230474da0a80bd6cc3024120a1d3105f4825243a721dd904dc87542f9b31f1515c1876bc114a6868ba6cc28247ad2712915628306c1436161b048d831cc2ce609730bb985bcc3be6080b0ed585aac3e16160d2cac8778418920a490f938345c185a65593fd482b0c6d4a16c7064d8761c3b8e2cb8b2acc7c54114a2b830ed35656610020c0930ac82f842fc21d50b0acc7c54fe320cd50b2a9996412ee177f045298fa2ccb374590efb9e96610020c090f8a8ae0c17e217f10bd78549419de1fb105d88eb0c150174598f8a8587419260b25065282294185a300d3f7494e6411360a9b0f4d82e6cfea20c9b0b4d8266c2f361d470b638551c2f8e084731cc82b0aa733619926cc58e66774a35810f0982ccc3e7a1f82a6ccc2004180217351174890dc1282154105408ae0c17e21fb104975866618120a090ec382e1c2f0e0c9b0b4d8266c19f61d4704ad8776c15b617c7056185b0c6cb2509904c4879242c920c930b9a890dc1a0635fd0469859443e6616a90ad882fc2a1332b8305f882ec4125d7f198604920642c124019218c8761c19361d470b6382b0c80d20c2d1b5287c4c3d6e41e8a18cc30049432169f0efb95864bc3241190ba38266c2df61735121b8ae0c2fe209410aa0874c282330ac33b0c85b0abc3317cd05df938662f620bf0bb0cc8ba4add15619844d87a6c1936099b0ea385f1ca1a14a198616960642e8e7fa904cd8271c2e263c7914508318c10de081f05389e06612da154cac0cc2b0cbdd216c2a40cc302413121e4921f49006612ee177f061696fa4158616c32f748761c193616c739f456fa62e8e099b04e39cfa63e2615a331f4cae0c2d5d43e9a334999a4185a7ae90f5b9e7a42e8e099b04e3987a2f3d30ac30b6197ba43b0e0c9b0b63987a63e2641e98ad19fba657061d2eaf74cd8842b8e1d9b0f7d95ba62c3a17350f018dabaf5d30a090f8a85874192627a93fd482b0c2d8636a50b6387b1c138e15c7064d85a6c13361d9b046d876ec2af60c0705838761c128e1dc70ead820ec10f61e070bbd87bec2c922c811ac08ee9411a61f83133c87f4c2fa61f3d065e822f450ca0975055a8d73460b20b1928b48575459460b292f34545a614121f15050a82aa4bcd31e05056685e141a1a37c50bc6599a63bee4ba8a334c324c2aa664693134929a63a8e7269864d8226c4cd16269b634909a62f8e099b0f4d899a2d8d350d1042385e6c17362668b234cc0349751446986169e1a6ff520ac33434cda942d8e0c9b0ec38771ca1a140698ffa8a172ff532ac115dc8d9846d454fa9850e82264450a1759060282b743e8a0a3d05ce52ea610020c0905f885fc4106209490540878843aa14da98b0e8771c2f8e0c9b04cd8751c2f0e28410b61526a6143a0c1b0b0d831cc12e6178b04b5962a411b20cd90f5382a64687146a98fd38e4e4b15209730f1552aa63a8e0c9b044d8d962c5530831187450aa611460a12be54c336419d20801050e8336411b208e9054c83264d25158a98f398212c12d60cd90674944a2c1530c933b948234ca1a20b831ea282e1aee5317c704cd85e1c650216c30f018d272d6530801060085da411d20845054082ac4ba530c2104a05b4a610020a1d066c8236411d20ce90f4c85a64d253755105ce524a617061578b894cb8142e295129850e935441739412985869282486a25609331482c9c162e5a90b314c200418120a1d3f648320415a20b0928e49bf247986) (ReplayFast.packedGroup 6 0x17f9056782e3cfd6a08730539831cc2ce6178b04a585d2cddca4f910f1e9c052fd6b1ff52e5a57ad610020a1d0515858ac3c560c730b39825cc1696154b04259dd94ddca0a8127c883264e0295cb584009e2d41502776505888552c60821f50bc5ac32642b22175113d285ee2e16b08010b8a87c542bde080d2a32928d4d26a16cd3c9a82a94164a08a50fd7854bc3b9a5e7905f7978542e6a0c55121b8d9643bda29310aa08a734501a0a80bc9ad11a4fc6a3878b49ade0d4cef2446905f79f8d4f86a1feebf1ac20b4e46a1dc726d48326c19c63ae0b31ac5c5413667115062a89e143cd54a35911a833eae46b082d38e28aa8457f250d0be1ac5c54a02a60650505825cc3c560c5527f295292f06b17150f8a8287410e60a7305b9831cc2ce617730b79828ac2e96156b062a9c45415660a9f33bc9d5549f221e3d061e87ee48da943d58b8a87c54143a619531ca82a7c3f6667790af7820349aaa4ad5043982dcc18e617730b7985e2c1456156b046c83154173a0a99236ac2b3c3bf251f93b2a9b71295ab17152baa9dd5419b208d92a6a879ac18e6080b05159c152a9ab0801050e85874173a5129041e82664171e0a810b8189ccc15d24f650ea387cd458797755b22a85c52aeab08010f8a877e42ff20acf05c7962a412e61d4b0fa59dd9415020c990ac885ee29aab1ff5232a5d5562e2a1f150b7985e2c129616cb05159bb94769a0c5505c7854bc2ff2170328fc90714ecab0bef041693f943fdd4655a58a9315410e60c73067985bcc2f16094b066c9bb943dd26c558f8887d4298ab171537ca83364c8ab084b0625825cc3ae61e2b0b059c15618aa51f905f79b714105a60650ff75be5610021f150b7487ba419d2152f054082e3c2eca0c210b81984844e6563958b8a826cc18aa0a2b0f15831cc12e61e6b042585faca22a244caccac2fc42fe21521046082a02a32b1f410540586562d9a6a950f8a82f34139a1dcd054f857bc17de1fb3214a82034fc716a958f8a85fe4962a0b8f0ef691aa2852b1f15050e82c94114a1faf0a97979e4f372178b0fc5831cc2ce615cb0f35827ac3d9616eb338a878742dd21563064282bc411896715850e82e742e461e992e0a85a12962b08010f8a877e42ff20acf05c7962a4f95209730bc5827cc3a960c730ba89dd9410e649158ac882a02e22b2e79050e54456143a6e510b6e8284afc2b4979050e578561456162b0f15831cc2ce609730ae587b2c2dd6084b1da685c8cf3721685054282d64b82b0af10ba25b056100216f30bc585d44124208d8a20adc714ff520ac316408e5946d497015861e87ee2a02b16f304f9831cc12e608730505981929fcb5ae5043982dcc18e61773040585e2c1296156b0bf8824c42a5e0a1d33729bb94173a083d34f282b0c2d06166d0ffa826d44a6969e58b0e8751c168e0c9b0b4d8761c148e66a50bae5bb96143a0ce9066c82374127166e585c785c0c2cea4f64ad72d819418160a0b0b39825cc15e6154b063599d943a8e0b47064d85a6c13f617fb0eba859b43fea0bed0fa88c0642d5a09110588833d42e060b8ea7b2df8442a5d7765847482c443c7167658b618200c4e660b8f2e88823a43fea3018a9b2c30242cda1ff505f68c764135a2d62a6b2c326415017565bcb2822fc3bee0bff198e5e596143a089304169a6942b3a09c30ae18770c2c2e1637044f83474113a173f0adf90994f4cb0c090439879cc18e60973040582c2cfd4942658fff99694177a6fa50f479d1964cd25465844d87a6c17360c9b04cd85e6c3a8e17c704238b902c0cb08010bf882fc43c6230e8b7d2c20049b4a080b06058582c18e616730eb9856ac13560c4b046c83364e2620a81043882c843a994da59a0e85fc493b20bf0b2d2c75ac2ed60c730eb99c542d34b3d69060d8246c18e617730f859cbe2fd4b17f105f885ec414620988bb52cbfd419d21758b352c7cd43c0609a3365256a9616220b38b552c226c3d360c9b04cd8751c2f8e2e40be52c3004400a161cb652c7d743fba17692a885529610020c0935e298294964a0ad104448575c186e7a04b052c30243e2a0a890af38305c2ece09171eb482294183615a70639824c479854b25860487c54112675250ad285adc2c3e171f3bbc82a7aea4b1f153c92877dc194a6244bc92c7c54143a5625048e87c742dfe153f059283294114a1d6f06479b0943d5d56258f8a82874bf8a0b25065282294ec0a4425068e822742e7e1e8f0ed79b096126227430bf895096bb723b85040551096558a3d69060d8246c18e61773040587c2ca2f2341d045757f1617fe2ac51eb48306c12360c730bb98202c3e167a58b5e2db714117e0a9f048b824dc3bee0bff0b7f8cc72db8b6c05250296b14e38a7b4506688549c18ae0bd70b1b98712e38b5ff90649547161a063740b0e2c7fd4762141c58b618751c2e8e3661064d8266c6d461dc704e394fe2f58b17dd0b8c56b1610020c090ef08749c3e4e0c6705f38585c558a3d69060d8246c18e617730b7987c2c3fea1f510ba8876442f2260c59f0982a02818b67450fa85fd163e2a27330b8185d94168e2819065c59d16162217111ea65ed164cd27d450b638b3a4138d73458400830242da23fdb044b5f5163e26171305118318cd40a1d470ba38d98455820c9b04cd8771c2df62aa129fc937e4b88a76450fd385adcd0897645840083024930a6245342282f842fc215e7060b8dc143aa1624585bb85bdce252300cae22c200418120ad10b6887b44172e15970462898942d09684586048224cc70a087306398202c8f0a15a50b0f85c7c141e152f2f3c87eba8f0b498505f8831c4176215bf0b5f88894195d63858400830042c3a68853d4882af412ea0bc104a08308415025c8538c2926163ade7604b8c2dba143b5e1eaf04578f5a43c625a04b742c28741126163128bc8202c18160c730b398306c3d96168504c282f0c15d20c8f1eb457216181208930ad282fbc2a5e1faf0f18945e4b10b37ad0b425a21610020c010b0e87d7417ba09750b50825042a82))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175105c88fda29e3b3ec50b8a5dc762e2a1fc50612824ba8e3b492904695ec762e2a0a6538949b4a2963b3fd50fa85cc7614121f1506499147414aa09150f0a8234c2c920aa305818cf628a3b0a090f8a8324c2baa0ce505728592454da08d2a08ec7c54192615a3330e85754b43a08e51d4a5987614121f15052a88432b43b0a090f8a8324c2baa1f6504728e90a843b0c010eb882b34688609a116505d07618021f150b0e8324ccfda0c431dd2957b43b060b830bae8234c2d6a08e505d687f74756a1fc1068c59fb63e2a161d064987d0c3c060d030bae8234c19c6091506598e70c568a176d05285d7b67b4a1648aaf6cd4d42c3965ed8600947b43e8622ed0b81886347f7a0940a8f6c324c18860b8311d18234c416a0bad1d5a5dbb610020c0904398242cc1897aed860690934ee996aed844983074103a1ead10d058bb6175a3a94a176c5c0c3e857ced85f98552cc6ea1d30a676c7c5467862023052a83054781978eda2368794414120c9328b687cb4195a0aad33b68777c2e0627330b9a99334168d676d8eef830042e6a556d064d8761cb0320b470b4d8596c2ff61e070fba82e341382714caab6c300419f60bfb0b03890dc3eea0b8d0be082502a2db416d182c971b282db7e390ef7969b419361d872c0c959b63e8e1d9b0bed87dec64d15a6d85ed875ec64d14a6d8bda82502e4db161d0aee877747b89426d8ea3981b42e8d5c6d8ef79f8e2d8db160f3f1c531b62e0608911bed551b6199609cb17c2511b611360b9b064d85e6c3a8e16c704238fee2c0db0c9b04cd8761c138e28a0b7d6c7eacb69a0c6abbd6c5c542d2a15951eb48ab141836091b063985dcc101663ad8f858ae0a875b163105405f6b62dc61ec4aed6c282419261f2d065685abc2b464774a2d6c30042c3a0c35051a85cbc12ea15a30f7d8a2e43e257ead85048324c174a1fa50e978568c617166ad8f8a85874192617c3061182174175e74ad0f899c0b42eca1ec7058c85a6c107574ad8b0e8324c2f860baf34908fce43e2568ad8b0e8324c3bfa1ebf05b785d0c2dc6174722fa85c4a9e5b0c092c169a8b4865a0c73048582a2c131209df0bd8825b418a20928a196c20042e2a080b0be5828ac3f564a8d05f8831541402492d270c8277a925b0c0904c48342c2ce61ff30b38998b42e2a27390ab2879b4f199662d844982d9413a6166d0bf65a8b610020c090b8a82f941312090b063985bcc2f164a8d046085d04c85b17590edc87542f05b574d0b8a560b62e2a089904f2900b2e05b15a30f898fce41089402d840085c54e79a0c730ef98202c2f160a2b0bf885d6418aa1f050460874c2e79b0c0904858232c2b96098905d88e3e4180a27433ea6834142eb145cd84b585face22a0a12b4e6c7a6c6e3a3102b8e6c7ee4107215d8b0e6c336411b21ee926b257b363e2a1f551e008fdac3e7156cd84b59c454b15146cd8f8a8555478022c750abc52b362e221d510ac8856e4eeca0a80be66c5b4cc0195ccd860087b14138a15a10f2c553363b820940b266c5a6c2ff61774bc66c30248a9209890bf68242c16160c7304b98202c17561e733032876b2ee9b6aa51c8155d3618aa2ac50515878acb69b0c7304b98242c14162b82a9a6c77041631634d8f8a8340c9b197d4d8b8a82794c2996d4d8f8a823942d461f84aaa6c7c543f661f7d04895e53610a60a6305ce5a53617f6764d0bfd5c536141216c90b485853618aa2ac50f1588f64a2f16e4d8b0e831f4c499764d864d85a6c168e1d870ee38f0042c3a0cc30b6185cf4c49b157d0bae50936108e179b05cd8e40ad89b08930bc58312c18e61d73060d87fac14260c130b318798c10a6162323a8501363e2a718d064957e363a7a0b9cb7c6c59642b894f8d860496e341125578d86048242c1516092904c456e363cda096d157052e362b5a1f48b9c6d46e4c6e9538d8aa58752c2ce6097305f587bac85514d8d84728aacaeb1b0a831559556361016178b046c95fd419b1598d8bd18320c3c321fdcb8c6c2ecc2b6608d2b0c6c320c2eb9418d8604820a414521e29320685fb2ed1b080b0bc5877ac951a17f1066c8221414254a8d8ef98202c57e9528d8b0e8324c3c060d03143a57236181208932c549f2a4da1a09730bc587e2c488a1d4b0639859cc15a60b39046587b2c12922842b786c282419260ced0ee4820cc18d9470d8f35825ac2ad60c7304b985dcc10160b0b05b98ae0afa1b096504d687d22da1b0c090b8a8224cb15249a904b98214c16161e2b0bf290522e21b161d044d82e6c1936179b0ea38211c2eba1e7d0f0185b0acc1b0c090b8a8224c3ffe17ed06148262414620c310aa4825243e460c550f1c854cc14062002b206c30242e2a08930b76826b43d5a326504c4540366bd21714b006c30242e2a08930429876b412661749062a55fd6b32a0800b3fac59cc3d960c84bdfacde9410395bf5980685e2c10960c7304b98242c18360c6b213a577d69bea0c08b6fac7f34fc714df58485856ac95ea0988b2fac30c4d5e945f584cd8271af3eb080106049bbd418e60873048582a0413121d910eb68b8e2ddeb0c09067985bcc603217510f3985e4412e63fdcb57ad62142fe14af58bd89e062e5eb08010b798202c3ea217410bf8573d6100216f3040585d443c420bf0b27ac21cc3ce60c7304b987eac2c360c1d2d3a82072c1eb0c1b207ac31acfeeb0c1d040e8302411261e6d04b68dc42ceeb26e1165151dd63e26178d0f6385a6c3c0d4b758b8185b0c56ca299ab1bac7da4447943758b8185d9447b55d758604821cc3ce60c7304b985bcc16161f51120885d42d2eb16c3228885ab4168e1d750b4d85fec19e95e758f8a87f34164a7e38bb3ac30243ea2175106888b58af4eb0973108a569d6181225a10449529d6181208930e9682cb417d942759eb48f78c18395c758b798c5945b154c75860485c5411261e890b5287a94134a15a50ed28319c3f2e0c570b5b82bbc183e161f0f0f85c7c3e3e0d090f498264c2c4a1f15050e90f54cc6a0a9f0fd99c2d43bf2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x160306519048ce4c71fcd0fd68aa8484c70c331eea87b1ab8c7161d0bae820f4a8c57463ae3a8d96aa8c75e430f6f87f34554216c70f638326c2d361dbb0f13820ec10f60a2729d15be8e3e2a0c93066c82364f9521769044c8313c14de1f390b0a8c752a7470801050e9468c2b9e365b0b79827cc18e609730439879ac10960b9d30e68287415ba6ea2a8d1c7c54182a731d0537878148a456ea38f8a8324c6cb609f304b98212c2eb208991f829444414dd72a38ec382e1c2f0e1f87064d85a6c13361d9b0fed87eec3af616c706138249c15b617bb0ffa9848c137a1e7d3b9187b7c3b9a211d3ca15dc8e3f9a519d0537878148a461fd9398e8573c113208d90bc58212c18e60973197c827cc2b220b913b7687d428a470c4f2c2e87cbc2b461f853891c5e1415620b18b091c844c82475e430f6f5f88e66f228a0af11c5c54d84608db056d8326c13361d470bc39d67463721fcd0f6f826a42c4a1e613e11d790cb84717f517205b08ed28609bd0f3e87ef4eb3a1d8705c385e1c3f0e0c9b0b4d8266c3b361fdb045d875ec2d8e0c2704ad828ec13761e7b049385cec2f76356105d09350c3dbe1fcd0b8a87c542c4a65c30aea83194dbb965c38f8a85d5443861ff53b4e8282419261f2f0b029130c2c8615431f828234c3ec60cb30594859243c920cc91aa1833642f161f8b0425831cc2ce6097304398242c15e609f33b3a8c062898747432ba18282419263f05046987d8c17067a91065985c0c16520bd915a28d512ae8715cf28ae922728e871715044a829942cca0c4f3cfa85c0c2a820ae90b8c8b66c6ca96d439fb68ef6a9a8717150ee685894423a1ff53ca1cec445492081cb4a1c5c54af061edf0ad482e842e2a162535215790e2e2a1dcd108e9e10c2b2a0c1d040e87ab4613225e8b521c7fd4100217150ee688474f0861595060e820745446236306399cbd4b9ea0a80bc21c5c5411264f83060e820743d5a2363184c831cc48320a2b180853e0e2e2a1695198e55e0e2e2a1f15058687f3467c2212119bc8a284f1da7c5d0b6387b1c138e17f5064d85a6c13361e5b0aed830ec3a761ebb0edd859ec13f60b070f13820ec10f617fb05238289c2ef64bfd0f9785814184a356105d09740c2baa68830b5c957b43e8642ed04018313c73861f69053287a44471a1750b441c30241412171504498573c2fb256bd3bfe8313c6cb616f3389e831cc2cca1e6504858306c131208530be4828cc2c920cc92ace5740e3e2a0c650baa8200418020a090f8a8587419260ba122019147419ca0ae50ae785f64ad7a1649046992274e2522ac50bb687d8c47d20cb30bae8310c774a1f5d27c88ca542ed20ae90fee822e4150208212e945100e189e0bd93bfe906f42c3a71291482973747e861f1927c8855e43eba2680bbfec573cad7a22851482829bc3e3216e3169e52ff62b46320d0b8a826a43cc217150f8a99df42d2a65fd0baa98ef2cbfb1f150b0e8324c2baa5efd31a6935f411a617d9373e979f42eb95efd8600830241412171504498324c189e577d0ae7975d413ca17e505f29d0f414de16f30af985b8c18e61d7304858306c14d609890429879242b5a0cd30b2487fb411a615291aac8c2942b8a1da112c255df6e6fa161cb3bec7c542c3a4c7d0baa915f49afa737db1be8d8d42eb9637d8ec1933b4c1a20ab1062c8ee529afb0c9331a68234c170642eca2bec5874192615cf0bec939f4189e6e7d0bae98d3411a65e7d8ac190bb2dcfb0903126d539f62e2a5d753a1e85bcc3de615f3389e831cc2ce61d730aca8559412ca17ab05359b1f678063d34a63ec28243e2a161d064985754823a5a1d063287d942eca08e50ae79c4a4558a164906278234cf952176d0fb18560c2eba421d0fae878149f226b29194a58ef6141217150f8a8324c837a411d0fb282394b43a15cf0b248234c13ca176d0fb18560c843a0a6ea0dec7cbc2c0a56bd228e82f64181a741cab5ec3024141217150ae79457413ca0be5041e8338c14de2d3d04e287c643ae2343d0b24831cc3c923224a25ec5c54f5da4fdd062782f648c7a513d0b02994f4ee7a15cf04f29e0f414dd773d860085874556a739d3c1e857846bc61e910537877042ea2370504ec8334c173216e50bae87a8c7b49653d95629c4f42ea2743d0f489ce742b9d713db3ce85c52a27b1f150b0e8324c11ca5a1d04698310c2b06175d060c8d2128c7b17150f8a8324c104a0a25053787cbc11ca5a1d04698310cf07a15851a425d0f610021f510ba882c449229783d8504858742dc638c5171e827142eba17990eb887a8c6bc675eca7eec28243e2a161d06498339415ca1649046987d8c2eda23e9065985d747f0208191a425b7762e2a09bd0fbe8f0143f7a759d0b128761c170e17870fc38326c2d36099b0ecd875ec2d8e0c27051d879ec124e0adb0be385eeced3a1f2f226e9737419f216f927ce8573ab9bb489d38948573c19b2451d0fb48313a89bb1715054a85a5418121715044987cbc2c0a515d0b5c91474189e1f692c548336412e6178b0fc58312c1616164b0ea5878ac2c360c730b39875cc3bb208cb0f658582cc6ea246d04c4857943fca244505698214aa2bb17150ae793a7413ca0a6eaf2ec58743e26171304d188302acbb39dd044d87a6c17360c9b04cd85e6c3a8e2e1ca92ec30043b8209c1055c5f17611760cbb064d85a6c3b8e1ec7155059176100208990ac8897d2b0bb08010b8a829943ed27129156293c74432a0a81058887d429f3b451d06275de76e2522ac53cdc59e762de615f30639875cc1836092b11025ce762c3a0b7904bc8ee943b063581056c882142eb9759d960885872ab3b0c930b6387b1c1936169b0ee3832ec49f208d2a8cec7c54192616150b718234c15460d12a74ec5b8cb999769d86498568c1a261f6331a68234ab53b17150af290a72953b0b730f4c85dcc2ad60b9ca14ec5e2c10960c7304b9827cc2ea21f510ec89dbb2893b17110ba8828a41311689d85e082502913b080115629c4a419b208d9057493592be3b) (ReplayFast.packedGroup 6 0x662b8b8a8224c19260a93066987acc11a67aed04789f0aa84570b111c065f0ae18120a090f8a9192c3ea21751048887a4457b64dcb30e5879242e220d1104a48313c2e061f430ea38326c11b61e270b248345497963d3d11868ab8a979708010fc8876442b9e0a8115368a88c139a09dea6e5c5c543e2a0c650f32855943e5e0c4f0b9285c0ccc9609551cad5872e18121f152165828a41312090b0f85831cc2ee61fab048d9bbd4e5ea3d3d0ee68329481961edea165c200418121715062a8ab1414561e2b0639825cc12160a0b04c487f24132209f10ba082a0281970801060487b9414520989048582c2c2e160c7304b9875cc19e6094b0b65879cc3c966d4b24a587d04dde96d4b8ff6830742d9a09cd04ef8844c554235591e9c85b1a92970801044987b4c2da6564b062787c44cc96174104c287cbaac97743d14c65992e86ea1f14a325c30243e2a0a1d0fff85bcc2be63f6d0639875cc2d9a3d3d0ee6827341216172b0455833ac1836092b0535832943dbe09df0aba8ecccfc7233e1108987d8c554231b90b6387b1c1936169b0f138291ceb1609890eb685e443bea09f5155c824f41305758b850485c543e2a161d0f24875942b5a1649389e87fb41a2a2a6d0bb68d5642b9e23e90621827942eba3485053783064f94a2d3ca545c3024141217150f8a8324c3ab2700b0b6a8795411aa1df90bfc8573c189e5d753a1e85bcc13e615f30639825cc3ae6090b05a5822ac13d60c1b0f8d95b3414d63d69051f9182c19a6156504699c4f417ca09e504c4829bc3c9215ad047187fb4183a0a6d0b6685c4c2d8e0c9b046d8576c160e1e270b24832cc2b06166d210e8277a8c170c090b8a8224c10a617e5389e8259413123c0305c88f7e4af196c0bbb3a82a0298171eb90eec5d02e143a7115122691734182608d93405c5b74bf19480b863588792e01717150449953cc147e3d3d04d98a88cd9e60c730bf98242c3cd60c1b388a904a4b3e60c0b05058782c2ce609730bb985eac3c560c6b040d8307418267ccd0509567ce10020bf10bf89f3ccdde60a81046096bccd89a244cb779c200418121db10a908262411b21d4917d256bce10020c090500823042ce2244d06149efd2f9e7080131b983022d9e7558d13e18e0ece22954f38400830242e2a1f1505f19a1cc14de0b252c3982934139a4a733eb985a542b2a3d6915628306c12360c730bb98202c3e160bf10bf898dce9c3262a904c45f5ce10020c091511985cc17e217f130329386410e20a8104188230413124f2d2739585ce10160a0b0639825cc121660f4a739c242c1a160c730b3985e2c17161759194a8566294e708013bd68a88ce8e60c73040582fc42fe2087121d65d1ce12160c1b15c18282c12e640f4ac39d5b8c13bd6873a3d98277c139a0c7105f88202c14160c7304b98242c18360c6b33d9cf5a4fee947b38400830242e2a1f1504498324c9dc616550eaa822943e5e7ed32119856542cca1e6505328313c81660c7304398242c18361f1b1e018262410a60bb105198234c160642b30635825cc1416084b04f8858c43e0a3245054050ace3fda081d0b5685b343b9a1edf0551830cc144e169b05a387b1c3e861e130b418318c3a6540b38400828741016178b0b6587eacb026433304f887ec417622225054082ba42eb238ad2a8850cce100208930649824c42c621f05058287b7c2eb21fcd0b4c82a0414e61e731511888942ce6097305788772c2c3608c504298318c14660b6d046987fb415460b030b569098c3c254233840085c54ef3a7129156295f4c18e6080b0b65828acb3a60c550b188f5a415020a1b0b4c859cc2eb2343d0ee585c14fc2957d3840085c542b960c1b1eb49e0b418aa162b0f15859cc12e61ecb05059674c2c620af1054085a642eb217050ba25674e100209f10fd882a0415d2175904a283212fda70c090b8a8224c112a16950ef28579413ca15cf24c99634c13120c31326985fc44f860a0b0639825cc18360c6b1dc08214ac9a716cd0ee69b54c3dbd58d384008287412160d0b0585831cc2ce60973040585e2c2d961dcb0f398332cb02633cd27c8954443c7a0a3d057482a043f6209f10b8283312daa70a090649879241862164920a99e94c3b0e0b87064d85a6c184e092733295054e19261d4705a38326c2d361e2705139994e54da46539f828234af4a70a1d0b0e8224c19267b930639879ac183608530669856b411a61f6305c185db43e860cb304018789c193616c70f0988f741446175d0ae9820f42e360b9d04b985ba413960984bdc9c58741926080b0bc585b2c15d609f10aa2879142eb2343d1da685a143ed2083d0b918313c2eba0cd317995264e10020c09046d8336c15b60c9b0b4d8266c3a8e16c7049385e1cb626098906189790c3dbe1fcd34498306c2c360c7304b98202c2d960a2b0f398332c13e2246d0fd89c6e2d127089306498214c19a615ad046987d8c17061e130fa18d564144608030ff68b614a0195b138b0e8224c1926090b058587c2c18e609730bb98202c2f1616cb0f398332c123651792c098cf3410a616cd0ee693e4419a61edf041e8234c2eba1f630f518784acc2709bd3ace8584c3b0e0c9b06139604c2f160c73060d8f5a43fea5a9d0b8a9ec74ef3a0c4f0b3287994c0255813850e8336411b279b90b7492a72c0270893064985e2c10960c7304b98306c78060c6b042987fb4146616ad15328234ae7c70c090b8a8224c13ca089911429de7411b216650f3285e2c18e6090b052582d2c2b960c1b04c48576410a60bb10fdc858cc15894ee38b8a85894adc71f151e1e9788c3dca0a5504aa9ca8ceb3a74e3046d8c6e419361fcd0ea39f08c3dbd74e38ffa9238c2ef6099b04e38aa843f9a4122a471c2874b8c61f5d37318573cf2c61edf0fe69f174554216c7064d874ec2fb2365b0b79827cce27a0c7304b98292c16961e6b042582e74df463295054c830f4e3997963840087734c3223b11108e8a98c7eda1f513a1e87d0455c56e63850487c5419261e15048a8592411a6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x279b2fbd85d4412221f4f0ec885e4475ca0c1d18f685ab464661f3eab03c30042c3a740704b4875a413ee1fb73903d71d44f365f7b048885cdcb80f1703045c8c78c4e657407860085874fff60c35052f8237cb8ea279b2fbd82444109e170318675ffeef5f6546524fd820fca7f65c7513cd85d44bef609110ec885e44c1f60c4ea9fdc300414120c110f08971d42ea25f7b0ec885e442d4e3ae50b81830742d5a77baa4fdc30041412171537bd830442c2216172e3a92eec144a5f7b0ed39fd142d4d7afb85048324c3e5a0aad0abf971d44f365f7b04888253c2e0677baa67dc77ac402217eaaa7dc5bcc2be60c730eb98242c14d60c1d1ab182072a1f71639062a583ee75ca170334ba83072bef776bb04005bdee9af6577b05eb899a2aef71715313d858dc97765c7505e2824942ea215370ec885e44fc6a3ae511098335a9af717153b3d979ec97760bc50b1298444fc6a170f2e3a859b42ea23fed040e5f9eec2224bbaaf3dc5c54a4f60c8ea73dc24841501767b8b8a949ec3d1d667b842585face8157a7bb88a904a2b4f76d4d04698585411c609c4a93dc58949775627bbfdd909eec7767c7ba03d85fbc10025c7513cd85d4412221d910bc882a0475ca0b11060e85e3c2d5a3232a03dd9eec5dd97fbb844f9f6eabf7730590f169b0129f770c2d3c765deee2d862b65067a59eee2de615f30639875cc14d628e2a5ddcfdb4571973bb840588044141563bbaedd85edcfb77080d3a32576eeb8ea08010ba887d443b22179105409dbb475ca2a130ba0831cc103a0d0b0405859b42ce61ff3162853aeed29a16f4bb5dc5d4484561f50b35dc79ac57fa096abd5dc553ca5761fceb55dcb7642e294abb973082b0ae57776751c0654aee2e2a5d753a1e85bcc3de60c730b3993c442a962dd8b25dc21cc18e616f31b2d562ee2f1620110425522eea2f2080b0639982ee12160c1b10f25fcee19261fcd19e05bcee183a081d0f56826b49f19673b8585831ac2c367f74ad9dc5c542f2a77db049f85c542f2a1f951eb491d6cef5a0c1b055f831cc3f9a080b1bbb976b2b2771e6b04b5831cc12e61fab0b0d9abb282771e731900993d2bc770c7304b9821cc14165178ab1dc268c13b21f990bae5e8eea69a0c00ad1dc324c3b0e1787064d8266c3a8e17c716c085b0ab877080b0505831cc12e60c1b06358f5a451c5783b848587c2c18e617730fd58246c7ad2081ca01dc307454466facafedc5c54144a082504975df6e4e3a1714abedc306c12360c730bb987c2c4f856bdb864982c1c3b8e2695046958f6e3d8e2f3905225f76e18e6097304858306c901575db8b1e82e72abb71deb0bf58206c18e609730bb98242c18d61e0b3a6d8b244d9b57edb8b8a87be4189d6edb8400830242f16084b0625831cc12e61d730485831ac2c164a753a6d9b36c2fe20ad116485b36e2e2a64db040e5d36e2e2a0c1d326dd29d413660937142e5636e2e2a16b30f5985a542b2a1795389e90312feb72e1310f182a02deb7162d2b2e53d6e10020a1d0bea87e7c4211475ba2ad85c52f6b717150bdb87a7c3ace15ef041f82f7c2bbe1d5704d49c06c2d9a1fcd04ef9ebb4ccb5455b8b4a856542f2a1f951eb48ab141836091b063985dcc10161f0b272dc2fc4f9e617f0ab2dc75041501665bb7cd8226c15360c9b0b4d87e6c2c761d470613826ecb8464c5b362dcf79485714c5b86008ec44c2e67e9b250d829bcc936481b06278573cc4361d990450827643b8215e0b7cddd26c3fea539b215c821cc3ce60c7304b987eac1616161b33d954e6e2e2a1f151d88985cc94360a6f234d8313c3df227fd3f4d9d0f42ea215cf0f488ce043b320c1520cdcb30c3a8d7e9b8b79857cc18e61d7304858306c14d67f74a34dc30042c3a2c810ba38266c12767e1b04ec82a843f3235e30bae8240c4ac5749b8bfa971d4d135649b8b8a87be410023b113d8d5a26e1002171505d08ec44c2e6481b0ae79286c14de1d99328d92c6c189e1ef93d8dc7d442ea227fd211552c6efc3609d90b1d878ec12760c9b0b4d8266c3d760a270ba39886aca370801060085c543d2208a10ba8825043b2a154115118a3a2fc370801060085c542fd21dc10f9782504144a0c21151190eb42fe14a1b8b8a8209418e20bf0b10dc7c541926641b35b5858743e86177904818c352c8371f15064982954122a55ed14ea5206e5cb61714b80dc5c5467c278ed15dc8f484f5da17f50b6387b1c138e15c7064d85a6c13361d9b0f2d8236c3a761ebb0edd859ec13f60b070f13832ec10f6097b0bfd8781c148e0a270bbd8296c2a765ceb04ef82e84a5d646eb06279b6ac8ed60af90ae751bae2e2a1ef91b2d87d442b9e091132f654bae2de65c75063988594ccd55ceb84e69d5acb8ea17150f8a82e847622365b0fa885d442b9e1e9123b582f64189e739d215585c443dca0c1521658209414dd476b8f8a8324c96d66b6bab15957b296d70c010b0e87d0c7e8a22ed0bae8250417321dc104ec5d5ae2e2a1f150fca876543df20af930b98313c2b9e0ba105f8856c418e20a6f0ecc830546aaa17e904ec599ae2e2a1f1510898a28484da7c5d18dc85b1c3d8e09c70ae38326c2d36099b0ecd8796c3a761ebb0edd859ec13f60b070ee38789c10f6097b0bfd8781c148e0a270bbd8296c2a7641ab05d085edc3d3e6dab057c8573cc556731d0fa185d54abd96dabbad583194ab5575abb0d5956ae18020c9321768310ca4ba15e10b5083284614a4652b0d5dcaac3e2941ab8b8a87c54174217b70f4f8313c3df244ab0ae790aacc5561f432af69caae2eaa0a55225e58aae16ea65eca155c5c5418ca0a652af687cbc3e862dbd1fde8b5f2895717151b2d85bcc3de615f30639859cc3ae60c1b0645824acce561e95044a939f2ae570cb105e459cae2e2a1f1504498324cbc560c95041285bc43de20a6f2495904ac2eaa3f05046987e44146639c50429856b42e221f48a495c7c5419260a550b0a9194a82571f15231e85752bc571715044983154cc567d10ab15c2b947529) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1306098548c3c46794caf5bc548c17396eb78b8a828c4fa1976b78bac85ee418720839389e87542b56f0b1128c85aade10020c090b8a85c043e020be10bf08579c182e09170453826cc3cc21d510b79827cc18e609730f35999eaa16f4737219b8595c15de165f0baf8783c3d9e1e61339bc7fd4e8c547378400828742cd216b70e9b8798453ea1ff5376d50cdef26e09370b7f82ffc153e158f0f3087fd48a6f2a6333435e4de2e2a09b305d09f61cc26d713793fe9ceece10d61378ffa9cd14fc6f27fd39dd9f9eadc6f1f150b66890e470aa2855182a8c634b6ae4437321b970dc3ef21ed50ffc9e0dc74195c378b9a9b35c78022ef50f018f3d2c86f0bcd0b4f510de179a177ebc1bcc8342e6a603705e685a7c2efe6cd6b01bc200418121f15050e877e42ff23561150682f343c5e09370b7f82ffc153e1e610ffa87e44850e5d751fac85d442de61ef304f9857cc18e6167304b9875cc16560c8b04c58212c16d658a90495829ac55720aed0ab6875b44e7209890b8887d2410620c3127a382a042c7a276d064c9da92d9af0c01251a95194486e097504a082e844cd21eb505da85504c2223a0d1ab0936a4787a676705e6878bc126e16ff05ff87fd4e18d5b5785e6854dad6af0c01050485c5417c65f9706088784418ce1ee705f38585c3d020b8131c3826a4139a173530cb8339c12ea0bb505d09f15c194e16253d2b8b6d4b4ae17030b7c85a9af4af64570f8a5695e3e2a6df516da822942e061da7262b85a9af8af1f150ffc83294dbe94c578f8a87564b0ae6457846a820148e4e09e0ac2bcb6d4bcea4da90f0185e9c7f6a22852a0b8269abf2f0c01398b8a6e4e50e5d870b9a97a5cc32e243704ba82e846b9a52970f5a9a25c6ac229310ee08570413826e9714b69a65c78ca7d873d4b5a65e3e2a17f90b81914447d9d61978f8a928d411aa7a86af4bc2734197d6e978f8a822942b4678ed0f8982d54c7b57a9784e69909c173e15bf04739f25aa52f1f150402951946cb17c978f8a879443fea29310aa093f1ce18e1df9244b82c94f1d9689784e685c3a912f0c090b8a82734c84e0b9f053b856fc2c9e1e6f06578239c3fea40e6a38bc5794b1a60989061885c44575973178f8a9e69c946a54653f1a82f142caa1d55065282c94114a511705d08d58478ca7d8733d39e05aa22f0c010b8189ccc8a221d4705a385d1c3aea0c9b0b4d8266c180e0b070ec3832ec2ff60c5b292e8e8542f02538704f085cd411222db4aa0bd434415860b832d1d5e05e3ca21dcd321387fd4d7ce0c8f064b82c3c114e1735121b825d452621eb505da855049b52676727e35af9e18026e670b5c9ad9cd3ce09750b9a822d43e6a538714988d2744dba0aa104509066c2d8569e78bda82ed49b525ee73b73858dc9dce173eaf73c2f5c2a7e4ee78b9a99d9aedcf78e70600830242e2a09410aa0822d4cece3cf5168a821dc149e08af0b378200cb0ba0a650af289514b1a63810bc73c30242e2a1f1704ab85a5c3b2e17972073c82b4b0ba0a650af29634c13121711258e59d9e79ea1e031afe96d9e7f6a0ac2b5b3c2004181217010f8082f842fc21fe10a938579c182e16010680824242ece0aa70ad382d442e6a1f690f798d6b479ea167304019f3b2dccf080106048a954ca8e1735121b825d43d6a5fa70fc885d442de609f30639825cc1696084b18069119c3fc23a8105d35119e143a68670b4e9921ad0cf0c0138e385504128216970ecb88a142f2d5fa78f5387f3c132e4fc70aa08a4c2cf4f0c09044985cb43dae3d150b9a825d479ea1eb505da8780ca51a1ff51fda82b0c2d060b83192082f3af34f0c01060487c54143a08930fbc8795416aa08d5040287fe43bf217f926c39aa1c6ac265470b9a890dc12ea0ba10f5a82ed48e4e09e104c0877042b8258c714b69d49cfb0e5b27059685cb43e1e0bcf05578ae5412de1ff50fc88a254113209f50f0e8f604687947278fcd9ba1c14b55b278600825042a821dc10ae09631c52da64270ffa9b09cd24e08a6ba93c5b8c2e2616c7064d830ec558628c2b493c200418121715050e9b09c2e020be10bf0820442bce0c1705538569c3d4e0b51192088a1414ca1f69389e82ee4448a3655066e8a252d84f0a1d27e39d09e2d3a1e9d31435909e10020c090b8a82b442da21ed1054b8565c112e09f1053287da4cfea0c0aa7e3c30242e2a08932b639c71c3d1e17f70407874dcbe3a0a650b7987bcce27a0c730b3982f942fca090b060d8322c131208530b88830c4971971c7850e97b1ce18e0b1d1aca9bd1abd8f0a1d068e85d3c48ca6f46ab63c20043d9e1ff70f9b8763c145e0ccf11ca9636c415a0a810439855cc18e61d73040585b2c14566ef50565891b2b18f3bed2f2e8568cc7b570c7840082874c9764f47053485c74de8f1f91144a53d1e10020a81050e85644193217510b79827cc18e609730b95879ac109615750bac8236415ba0b9d061e8c902ca8f2d151e8a8e874174243870400830242e2a0a1d0ee6858942eae153f0b9f8773c2ece0877052787e443fea17511fac975d4b1b616f30f79827cc2be60c730b39825cc3ae608f30f358322c1316084b2c54824ac14d62ab90576855b43ada273904c485c443e9208310578830c415020c990f909da94ebb553878ee687d5ac70f1dcd0fb350e1e3f4e4c74bec3c7e9cdb0d5d8784e685afadb0f4c7505075361e11361e9b05cd89ea41936099b0bcd8f684e50d49878ba7975d4145d5187b35d962ec99f6488704b99821add0f0c9b0ecd8761c2b8e28a0b343cec44e7764bbabd43c33ec67ca26d8b543c33ec67ca2838b943c7734139a163eb143d321c3e29428785ff9636c119d5c87a8fc9d594a9494c878efc85fe4c90d5487aa7d83022c90f0a1d044985bf43dfa15fd3d5d5221e161637e0b843c5c54124a4bbab043c5c543c4a740abf83d3c1c113e7c7b0ef753c1eaa0e080d2b83c20fcb8ea279b0ba8820043b22179105408eb94ecea1741040e8342c2cda16730ff98ef4aaa0f56070f61830fcb8ea) (ReplayFast.packedGroup 6 0x15c104e082e345a761f74aacfd2aa42d860ac330cf97a7c6cb2726d044d8326c2c0d619f842385e6c17363658af4fc58742eba3659045e8338c15361f4d0b4d85c1ab53f1f152e4f87ecc17ee16df068b90a7e147e5f0f2a675727e10020c09050e85874903e09bd350f85df412fa087d05fb85b7c1a2e175d0ec385e1c1936099b05fd857ec2f8e711f238689d0c19b208d90b7482ba4173a09990540821cc3ce60c7304b98202c161617f105f8830c43e0a098904149e0b2e23f2439040685cd419261ff50eba882b4cfee79cf0467878bc2e067a91317685dd2d43f1f1504cf82d9c3f6e0a3f05ab9d6742f0e099b0be391bdc139a09df2b7187554164a661305375207e1802161d2e6798dbc12d215690eb482da43f6e4def13a1946e4d7de17371a1b9701ad7df1715050e829943ed23f433c16953bc19b2492f27c8537be2d9a1dcd04e6831dcb3de1676bcf7ca42c2d8559ef8f8a820349dde1737139982d1c4242169b0eaa832ec41894eef8b8a87c5419260a650fb4953bc156e27f90592884842e2616c30b638340c1936167b0ee39c93c11a554ef860485c54846658d30af28262418626b6f0bac85e2c3f16084b0625831cc2ce609730eb98232c3d961e2b0b05891b2d6df16450aa2832146f5a09f0b1b7c300414127a6f0520830448ade16cd05b3995be101a6b56a2b7d1c344e860b6738b785fd4b0ed716f8ffa929cca45e403b067387d9c2d5a5e75111985e9c2d4e4c6f2c095e9be1802606f0f2082d5cf8de16cd14dc909be101a7316be37c20343fea646eb637c2ba43d814c6f860485c5493ee0a1cb237c7c5494e62a23066b9beb4fc6a0b25245d85e5ac0df0c010b0e952bc186a0a350f1a8760410825baeb3d7c5c5414ca1f69275756ebe2e2a099f04069d2bc109e0a650fb493abc2d9a1dcd04e6825d43b3e179f067d82bec2df60c9b0b4d8266c3ab61e070ba38bc9415860aa335ed53abe143a470d13a1946e47186782d13918336419ba7c7705258592c18e609730405879cca2f2546cba57c996c5e7d54afa7179e4bccdee0c090b8a87c542d9a1dcd04e68313c3dbe09df053287da4865e17f52a798771c415a0c9b3ce785b1cfc460b252efb91c5c14dd432f8b0e979d414de22850ae787fd4a9e64da90bce8d272f25f080d337b9a4be2d9a6b56a497c3374a8da7c7704b98592a825f1f15059285c4c9bf21f12a717d50bcd45e422eab17c3004486a1735121b8cf9cd32d6a2f8ffa961dc2d9a5f96a917c7734423a31eca117c7fd4a9e61dc7064d8751c2e0616c2aa17c7c54143a161d0bfa951dc2d9a1dcd04e69f33c101a09df2a798771c2f8e0c9b04cd8311c3a8e16c70bc38a284164a0a6f0b81882b4f39e580f0fa19883c2b9e1d830bae87d742d6a1ea33c675e73e10020c090fc88fd642ea216f30f79827cc2be60c730b39825cc3ae60873046587b2c1416092b053582a0455720ae90eb6891b413117ccf840687b7ab99f0bf70b6f8345c147e54cf84069263c3fea798ebc67c7f74173a1769194a5233e1836161b048d831cc12e617730405879ccc7594f4f85e69163aee9f0c930f5d8771c8e39474f8400830242e2a0893044a85994871e1fed0fd5831ac18e6097304398242c3b160b4b0455827ac18361f1b05058212c1312085312b682a042c620ae904f88ca542eb20bb10fe48f7e42b315a4f8b7187bec51721712b927c5c5419262121056182e0c116608b70f6282adc13ca4232b227c5c5411261d6d0ab690e3c444a085306188599418360c73040585e2c2d9659d2bbc7c7c542b4608a50f8951e3e3aca1f48bdc7d85cc54463f6d2f3b900ec9c322059040e50e3e181208930eb6887a2db1f69cd13345363e3cc2518ebac7c5c54631a4c8eb2c7d5a3c3c1d458fa3869a7daf31f171504fc9aadcfc6d498fb71b896e2e31f0a0b2cfb5463e10020c090b8a82b44186e09370bf8827e4921d568f982a87984b76d468f8b8a8798413f21758b547c5ce4ae554a8f8af38575c191e16ff05e69d23af91f1fa7050787984f21d4c8f84fc9aadae91f1e613c475523e2e2a1fff0492877faf11f171504fc9c4dad11f161d0b3e82df42eb9508f85b89183ac11f0893060e8a58410395f0f84be8750c14860943043e9ea42ce1f161d20268568c3b8e17c7064d8266c3f7616c705dd85e1c148a1f850f0285b8c162609dd053e85d72f21f17150507827e498e9490f84058582c3c163d770639875cc2ee61e6b06258206ce22a4276b307c2f34e26d460f8af19be32f41f0c01041d832ec19721f390fe085c62c41f08010f35825ac2ad60c7304b985dcc2de60b0b05b99e03ee5761750ac07c5c542f161f8b042596a7418e6167304b99c4a42f560c6b0b3287994d8f967f7860485c5414ca58a90fb4825cc19b2365504f982c2c893a7128aefbc7c54164a08a50537908cc3e5d65f79e9e9c4da8bef5c8d04c45e7de2d7a0958acfbc27349cb569f7b88a9ebda93ef0a651c6187da4f05a0b9d0bac857942c8a58d3066e997d4131166f78ffa9a1da8def1ff536a15ebde143a0893182191c3418260a130e918248c173a1d3d05318860c10a574f78b8a87c54eeee0bc50652874942e4a0a3f053787cbc13661ff52e3a8a88cbcee48baa7bbc5c44dd6d7777860487c543fea3b112e3a929dc544666873f6d979dc976e60bb040e830743dbe0c7306798202c2e0617f10ea48c0642a8216310f9785d942fd22f2911c58e5cabcef08010435831ac5632211d0b39825ccf0760bf305059fd6a94ef17150eca949de4ffa5dbab13bded6c3dbd4277b83b82362f8ef0a1d056e9bb9498161758ba3bc7f3413bd54778bfa911dac8ef080d04cf511deb0ee7877840685edab0ef27fd33435a1de4ffa73bb3f835c1de143a0a1334058304a80ef08470bcd82e6c60b16fb78f8a82a94bf7577b78b8a85bcc14565511287d87542b76f1ff527ad5aede2a6a6190a5dbc7fd463d973b7a94b8f0042f8e099b0f4d8d962bb6f0a1d0449821cc3ce60b730639825cc2ee61deb0b0d855ace22a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169b04cd8236c3b76167b0ec38771c51861e070bbd85814809a0c5904e285d743ae21ea3065a9d7b30783161d688082c4c809a1ea305e385f1c2d36099b0f3d82eec2f0e16050bae831643d89c5c18f8a858743ffe620f10569e73c2e6a0c2f7960b4b042aaa0ad520268771c178e17c7064d85a6c13360c470f3d82eec2f0e16055360a9d042ede16e30f6282c4c18b22478d360c28742c3a1fff0bb485ba43ed20b9d05a7820f42eba1ea37aa07cb062d8e25b563a074b0610020a090f8a8287419261fff6880833542caa0b250bb79603cb026a7410b7487da415d20b9d0540858f4187a0873129a831cc14da0aed322785bcc10161f6b068d9bbd419a617510501879241862500d0f48827c4144615b10f0987d8c11a60bc7041385a6c2f361ddb0b6d8c2b34e83ee412a7771d06143a161d0fff85b1c3d8e0c9b0b4d8236c3b76167b0ec38781c148e160544a085d743eba1ea305cead5042ede580f194a8fd0c2ed20b4f7aa0c320c3fb9b5418600828243e2a0b250b7183054518609c5042c875c412821649045885eb4189989418f8a828743ffe083d067182e742dd2ee412a7785dbc164a0c15062c8a30bdc831715044a859943cca79f523a7858c43b5a35ad05d588554ece986418f8ab8405f0820ad520268771c178e17c70fe38326c2d36099b0ecd833ec17f616c70b8387a6c140e17870efd85c543ffeb58105a7829943ed217352a778bbd42ede1ea30b7182c4bf0830c010b8a87c542c3a1fff49c082d3c14ca1f692a7785dbc164a16e314c28cf84f50e7f3b239385b1c3d8e0c9b0b4d876ec2cf61d870f03858146cb21ff510569e73c2e6a0c2f04ba830542d420bb504e2827842eba174d0ae087a8c3f199381c2c085b1c3d8e15c7064d85a6c3b36089b04fd8301c160e1d870bfd87bed6b03161d0eba85cd4742a097506418afa30b031f150fffb440419aa1d55059285dbdc602ae81044d82e6c1936179b0fcd833ec108e0c010b9a825d5580216a10648827835d03080106008282419261fff0ffa9883c415a580f3ce785cd4b0260c2f64408761c2f0e0c9b04cd87b6c19f60bfb056d857ec2f8e09750eba85a847fca0941040182a0c2a820c910ae08234c15021f751ccd87d8c10e616ad0b248784c18e617c905118346cddea500d11127220761022ef506418add36103161d0649b9c042eba083d05da8338c9f2209750f0985ba419f60aa30bac8326c11a61f190b2385e0c6181e70184008287419261f5d0f5182e743c263295061e858f43ec60ae9046982a0419a6644f129a78c06c33e36590b0e8226c15360c9b0b4d8556c19f616070bad85c1c2ac208e15c8085d743d460cb50f09825d4169a2f24dc80c2824176a0ce304ba8784c3d1a0ccd0fa6822a42ee1d1019450881d4fe75e1018b0e826f414fa1d7d0bae8761c170e17870fc38326c2d36099b0ecd85b1c3cf617c70bdd901342c0ad2010bc58212c18e6097304398242c13e608010ffa882b4d815d2018f8a87ffcb02608d90bb787c64164a519d3ed6770063fea5876ce00c5eb4152216f4d600c587411361e9b064d8266c19f60bfb0afd825d43aea0bb530c6823d370031f15385f87b543caa08d50402877e42ff243ff0bfa82d0c101a17df04cf828fc3bbe0c3f0ef782d9c3f6e0b570ae78313c95165e432a3b88a143dbe16cd14c2829ba87ff0c010b0e9bafcdb7e5eff3e7f830d4146a16df04278273ccf5e22850b668273418de09752d2785e7abdff0c090b8a826f42efa1e2f04679f2a4e7c60a650fb4962a4e252097305f282c2c8bed7cff8b0e8324ce1fe437f05fe87bfc3a9e082f11429e2fc2d9a09cd34565c3fe2c3a0c930be187f0c18460a5d0bff87d3c2c5e091311429e2fc2d8e08ef04e68326c3b7e0c3b0b3d93a7286ff4d7f068b9263cf17e08cea6bfd95fcf17e557fb39b8763acaff0c010b6687734139a417f0f4082e04c70e7a570673505fe9cfe093f0b1f85fbc84dd4e7f85049e9fc3f12084921378335af4ff0c0105048324cbf7e1fa50b6785e3c103e2285043785b8c2e2616c70ae38326c3b36089b061d859ec3df64e9d0f6282ed41542689d04ba57efe2e6a5f9705048324c3e5a0cad055682afc2f9e094f31cf88a143df6156f0ecd85b8cbb7f15c70b895b6fe1802161d0ab482da417ee1737045b85df4450a78bf055b85b34139a27f90f628c8f42e256ebf8bef8267c3f6e0a3f0eef830fc3bde0b6705ab8573c189e22850537962fc3dbe78bf0b66992fc137a1ff533fb592fe530a44bf8ffa92a2af17f2743245f562fe3b9a4551245fd46e4d7dd70bf8f8a9c8fc14ce0a570adb827bc2a3e0c9f0b4f87ecc3bde177d04069ccfc2fde1dcd2a2f5ccfe2e2a1f1506169e3b42e6a0b250437944fc927e081f1fda89ccc2f1e0a650fb4953ba927f09cd0ffa929caa27f0c010b0e85e743c061ea3388685b0c168e17470b4d8266c148e16fb0fee890dca999723f8f8a85874192644df0b2e8797412ba1dfd05fe85ff43ffa0b530bf385f5c3f3a16530f7f87ecc2fbe177d0fa18751c168e1747064d85a6c1336089b0bfd82a1c198e16fb04e382034abbe16cd0ee6827343a7e1ebf0b9a8ff92abbf0801060087c544e8651b935f78753cf41e1d55366f830b4105a1d3f25889bc343d7e0931049a822d4ef767a650bf88250412220c0b0610859cc15021f7336375b37e18021f13043185cd4486e2be4a26fc7c542c3a0c9334af85f0c3f8608230f1b85ffc3f660c3f0bbe91d7c2d9a0c2d2a2f87cfa8ebf0c010f0987b1c138e169b04cd8756c3c0e174732af877343e7e17351792857043f19655f93a1946e4d7de27330fa75a57e14121f15064996a7c3e5a08ad065682ab413ce09d70ebb8297c2efe1fb30eef85df4101a585f13a1946e4d7de094f25ba9317c185a745ea62fd917ce8bf093f2a2fc8474976d645f8b9a98e7c768a2732ac2fc30042d9a1dcd04e6824fc157e559f0b9a98e7c15f616fb0b4d8266c2cb617fb0f0385d1c3eea0b8d139985f04e299639f8600890dc5262) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bd24c799cdbd4a317152c549f2a412e6178b04f9831cc10e69a60f128d533c137a32812c548761c2f0e0973064d8266c13e61e2b0b0d8751c184e173b0be382f648dee171504498324c4872080d31a68234c146608530ab2831543dca1ff52fbd85d44baea1e913054878bbff231f1572c882f14114a0b255ac8ace45072297910b66b538559c19791f1c885c543ffe83910ed3856bc135e0cb70b9782ebc125e177d74b0909bdb801b3918fff87f7dedc21f2ef1c8c7ffd0722dd910ad760e462e2a0a657370a4283bb23f6e10657824bc139a475b250d87fd4c2e5b5918fff859fdedc216aef2c8c28242e2a0c930fffa1a443e5a0cad0b3f85895edc21ddf0b5785df56d22de91049f8568cef1e1ec70b4d8781c2e6a1d8cef48c7735b9219e91867d87bec19361d9b0ec38571cbcb9b6918b66b5384105a0c2d055fa9384127d86918600828242e2a1fff5248859042ba20bd10be8820dc130216257b7082d5c3b2e177d4e4894e1c3eaedc91bbed9517b39230c2d0ad19c0b4ef1e1ec70b4d820ec3c0e0b19065a87e33492317150fffbb3854dc28a110aff8205c15ee0b5f047f858943b9a09cd0fef82cfc137e9b1104de875f5054258a90ec385e1c3f0e0973064d8266c3b36161b0fed87eec2d8e17c70bdd8f5a5062215af0ad1b97833623d1010b6387b1c1936169b046d820ec10f6a3110ef69636b462383110ffabf4430623090548507f4463ffe15af0ad18302414121715050e9883dfc2216f30f79827cc2be6ce110639859cc12e61d7305ce8242c1496154b0425962a412561f5d3d1d8b60c2c9217c904c4825953941fe118ba887d442f221d91058885c447601ce118b79827cc18e60973043985cac1156084b2c54855d410020a1d194a858f4187a08e91c06857d3142317150b0e8324da822fbe10efe82ff42c4a1dcd7b7085f7c3a7e09af0bbe9de3c138e099b0ba3820342e85d4118600828242e2a161d0649855743aba17c30fe18208c3c2e0d130b1287734139af6e10b6387b1c187e1f3f0edf82ebc1936169b0bbe8226c11b60b070f03b1f8415620cb104a0859242f6a1571066671f863f1a0ab533567ef862c3a1e5152f085df43f7a1e7d0ee687b7c3f6e320d04cf82735edc2175d04ef87cbc3b0e17870fc38568c1936099b0ecd87f6c3f7616c70be385eedcbc3bae10689697861802171548f0856043f0216250ee6bdb8418ee0cb73bc78571c3b360a5b04f064787bdc2171504cf82d9c2c4af6e1435087cbbbdc3320d0ee6995bc3b3ef6e10406916b3edc317150482829957002e6e18fb4bb2834dc317150b12b7004ef5ad760dd70c7c54192616e30fb18781411a608e538919b53365c30c010b9a890dc67ea1f8cd170c5e2c18960c730eb9821cc1216160b2cfb7b3862d9af8e0d670c20b4185a58770657b9384115dd4e1bbed91d6d71c1e4e1908ea138349c3211d379da13879ec298e0fc70c7fd5eac1b8e1fbb09d1dc3dbd98e1840083024f4ca606505408202c181608710639859cc12160a8b060d8322c9eee098920c6825b41322578ce7b0c23a4d76e5ab6fbb0c20b4185a163eebb0c5c543ffe1eb30b4a85654efb63d6915629c4a418360a1b0f0d831cc2ce61d730ef98202c3d16094b0fb5956342e961e4b0bf882fc55b421dd93bb29bb941806284cfab0d636c4ffa73bb4ab0d49ec2e29e5618fff87f7b4ac3c6a1066b715862e2a179573307e5863e2a1fff057b87ecc17ede9618b4a856547ad27129060d8286c2c361e1b3694831cc2ce609730eb98252c3b960ccb04b58792c180a7e1527d493e443bb26ee4cb30c2034a8c9e6618b8a85a542b2affa0c330c5c543d6616950aca9721b34c3ca61044a82f95a4c1ca618b8ab5e8412caac60d930c7fd4b1b5d261840083025d8c2178b0fc5831cc2ce6090b0aa592b341311ec61edd09f2a358c3b461063985e2dd0c27ca8da30c20041812090b05a5a118348c3080d36028c16308c3098905c88754416220a391dbc7a18610020a1d04a5b868415320c9905ac93e44150208dd0588994443aa1ffa19eb49c4a4558a0c1b050d926a418e6167304a585d2d5b41d7a18b8a83154e2522ac505159f2a418e60b4b62d076e8610020c09050ea768415021591064c875442eb217110674830e413124f910685830f42ce66790ced0c23a41622642cd6d0c2004143af1a1054c8326416b24f91054082374b549c5a1840085c5418aaf1a1389e97ad4193209b9054082c443aa1f1a184009dadc2eb215911eec78687fd4217590ac8833a4ef6dfea1840085c54143a178b05159f2a42eb20c550674823a412ca4f910540830f48f21c6a18ffab8a830d4344bf0ee385f1c1936099b0b6385e1cef1e5e5d0f6f87b3413bdd2a18bfa9636b25434077415078a863d9a413b2a4397deb0543161d053e875f42eb9dca18bbe87edb39437c77062a7b2862e2a16951eb49c4a41836161b0f0d8fd0c19b20c7304b9875cc9f22094b0b658332c3c963b4d22fc8281311430cd9046c85d4415d24e7ac850c7c54143a08930fffb90843d8609c30ae18770c178616170b1b827dc113e08df0abf82bfc1a3a089d04ffb3085d8420bff0fd9820fda64216cd0616820b42e7e85210adf74c863e2a99210adf827344e8685210b9fbd4842ff28d210fb782c94101a78ecc690d50949435f5218b8a85d3c5b2a0a652a88997d418e65df4c290c7ffcf4ca6fa532d282ef33243fe210b9f87734126217f10605859cc3d961d2b04d587a14151a0ae9059a7f8879c421ff5040697e5c544673bb15c67388610021f150fff85bcc13e692210639825cc3ede0873042582dac177a0cd9046c82ba45b2a0a810bfc83265bf820a2ec910c7ffc2de609f30639825cc10e6084b05b582ef4f371ec2185e68c10c4ec5cc2184de820fc2efa0bff05e68c10c1825e4218fff93d3d700215ff040b820dc15ee0b1f05af859fc11fe1dff0fefb70042d9a1dcd04e682cfc137e86410bfa879d58b81dfc1850487c542c3a0b250b7183055078216c70f638271c1936) (ReplayFast.packedGroup 6 0x17150b4a856547ad22ac5389e8246c65d2ae70e484c7c554212be09044b87a3c3c1e1f0f4084684263e2abe090e9b60426141e0c8f4f046f826194a1ff96004678262e2ae60905e28765580121f150bfc87fe4114ee808f304c7c5568128409650487de42ff21ff90f2185fdc1742cf30e504c7c552012a0090f8a8325c101a966104789f8d4d6ae08a505d08203c919e3d690ffa948bd36e2562f05876d0263e2a1de10a938229c3ff2080d5de8610263e2ac8090fbc85fe43ff2e8098bfb82e8540e1c8098f8aa4025a012a009064b74027bfe2b7f0c804c7c54194ea0098652b0026101a7e34c004e31c48572bff1bbed948bbbfe3080d0b819bedd77a217f71e3282e853061b7f18f8a87d0c3a8e0b470ba38326c2d36099b044d827ec180e0b070ec38771c2ff616fb04e38aa84194a0ca70406875d4742983f1840685cd43c065b66eef8e15c549e216cd4a788755c16ae1f15777882f14194a0aa50452820fc3d3e1d670687877bd63e199f18b0e8324c19c61f63143a627c62c3a247506496c7c62e2a09f90bdb82f7c2bde15df0f9787984e47e16950aca977dbdde31def7b786bbc62de66ef50b8887d43ede30c3f0eefbabc416ce0d0f0fbe959743dbe09cd04efbb3c466f26276f578c756416ce17150f6f820fc3d3e17b705ef857bc2bbe1d6704e68589413beecf10f30961cbd9e31dc70be38326c133616c70bc39d675a20194f1f4b887c53c9e3c3d10bc7693c7e6e20ba17c78613c62c36ce70fc78c7c557ee2166704b38595c12ae1eef0fcf8217c2cbe175f0faf8567c3c1e1f7d0ffc9bd6da4e1bf718f8a877bc43920c3f05ab82d9c3bbe1edf0bdb82f7c2bde15df0eb38755c107e0d0f0ffc9bd6ce9ed9b71d5b885fdbd6e3170304a76adc62e2a1ef92c6d9a1dbe6e30bdf0af785edc3fea1e9f0aef8759c3aae083f05d085c5413f217150b12971d43ea217510bc887644edda0c7304058a98c57198571861fb65c3f2e3081d0f5689903b2e31f154738ba5c63ef217f90ffc87a7c2f6e0bdf0af78577c3ace1d57041f8343c189ebe7185d0b0f43bce331f90b8a679c685721ff546386b9c6f01e0800e738cf5a4ce758e718aef87fd4107e08f10ee682d9c3aaeb2710eb382f7dd4e21e9f0af7ad1c3d4e315ef463887a7c1a1e17b71e7c6c9c616aea270e938c7a7c2f6e15ef3a7b689c63aae0bdf0eb3857bd18e2ac710f4f85edc8571ac718f4f85edce9ed8c718f399e9d48275b471ae1d820042e2a0d0f0bdb827e590e216950aca85e547ad22ac5389ea21c390e3413b2b83621c62ea2091b0ec885dcc15021f0b3b3a681c63ffe8db10bfaa7ec51f62080d047f67ec63ffe3c050ac7823f43bfd8fb18fffa9ec4101a15ff057b859fd0f61a7b18fff8203416bd87b18fffa2ec4101a0817041b82c7c3bfec6b10b4762ec63ffeadb149d882034163d93b18fff82034102e08370b47b76c4b8eafe10eed8c7ffc3b9a35cd059f6b6c63ffe080d0eff636c63e2a1fff40d882fdc2dbe177f068b8563c3bfe169f0f7f854dc2ffe08fd0ffca26c39363f1b16e00626c78362d1b0f8d8c5c542f2a8660e8d8d263c3fea58db13fe909eb836342691e00606c63e2a1fff1e02af2c42bfe0817041b82bdc163e0b5f0b3f823fc2d1e0ca54558b1ac684d2404cc358c587419260913047182b8c11a6175d0f8187f73156392b10ffabf84597a25c74c958c7ffc2d9a082d0616826fd4a620b3ede58c30043e2a161d064987ecd9e6209690ab4875a42b6e1d77047b857dc166e1ff90652827642c76093b0a9d8326c13361d9b0f5d8771c2e8e15c70b6182b0c1a0608d30599822cc92521713045b85b34ce6dcf31860087c542c3aed31061a828d413de0a5f0aaf8337c121e1ff90652accc42d9a082d061685e7d4a621d9ed998c324c12ea0cfb0b7d87bec1936099b0ecd8771c2e8e15c73dfc7b4c62c3a0c936298877f417fa17e70beb82a3c94d21742d298d1d6d8d41c5318f8a85874192691310be187f0c3c2e1e3704c783294aa9ab131b93485b1ba2631ee10b07644c6141217150f8a823c530620bc50bcab50c52c62e23106248329c3ff27e35067382734cded9631850487c543f120c970ffc911a564621f56ed18c7c5419261d4705a38326c2d36167b69186c8c6fc6aa560e918c771c10f65a7af118c7c5538621ff90efc8583c3fee692f339b670c7686216cd0ee69e3b42fdeebd105876d0c63fea5276ea18c7c5413ce09d7044787fe54062d8310416a6f43b063c6a1055f660c63e2a9fd104f38275c111e1ff90652a80c43b9a77db6018680c69f76093ee018c847537a2082d055fb7f463fea6f3acfe8c28243e2ac7d10fc48325c3ff20ca5223487d5ca70e77db6e0071f4764c28bd13497b700377a31f150652a6f46d80a2668f5e8c7c54194acbd1a6c3899a317a31f1505338583c3ff20ca50f28a8f46e4d25a6ce1e8c28242e2a1f15064987ffc3ab208f15d6882e943f4a0a67052b856dc13de151f058f8327c2d3e1fb30b12bdb843bde1d2f0bbe82294101ad1d16bb0b7003a3a30c010b6687734139a17ef040f8568cef1e7ead4f4885b1c3d8e0ab1064d85a6c1136083b043d825042f0a17b53d1d832d412e9bad1860085c543e2a161d0fffb3544156615550faa82b543daaf96161a8857fc102e083705af859fc11fe1dff0b12a0c44809a1fdf0ad78771c178e17c70fe38326c2d36099b0ecd87eec19f616c704dd87a6c177617870f9da0a8417b2db510bfa948bc167e0c2d0ad182c4cb0ee09cd04df99c3c19c616e3055885d743c0a09410fae85e142ed22fdd37a3830bbb6a3dc01060087ffc2d9a1dcd04e682cfc137e17353387825d415624a6ce1a8c7c543f6616df0bbf8345c3dfe17ff190690a7b9aa317150fffbfe4417ee16df0bbf8345c3bfe1eff0bff8c835edc20a3f0bd7b99443d6616950aca8f5a4558a0c1b0b0d8246c18e609730bb98202cb1521f0b2cfb826f4177eb65169509b8dcb90db6518f8a877e58ac21e2ef328c7c55c4a21df90f1782035d4a2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9b0b4d8766c11361e070f7d877343e7e88e98406acb83e1d308010604bb32516d20ad10b6882224191215d7061b8235c139a1ff553b48202c14160c7304b98306c18d63d69110969da6174215f0e3b4c224c10160a0b0639825cc18360c6b1eb4be5c418398b698400830243e2ae9690ef082f842fc20a890b448549c10ce15e7060b8239c139af5695c348229bead31e610b8a827e43aa216f30af9831cc3ae60c1b05358f5a43fea2212f4b4fc9a43dce1ed70f3b8287c3f3e0cbf04e6af9a485721ff504398e90494e9be698ffa820042e2a4a750fd5831ac14d60c7304b9875cc10e60a0b0af9a29a43e1e162505f885fc410e20a810ba088fd43ea18a69dc3487c53e4d3c2690b528319c18ae1f155c349f23b84d30801050ea1ea414d216690f3487c9c3e2e1eb705bb85bdc2e3a0a77623487985f0d21f14e234c7c55b0d2f8698e9bae1a63ff27dbaec34c5c542c4a09cd060485c548d1e09f90bc587e2c10960c4b0639859cc12e61d7304858306c2a9608eb0b7582c6c3c560c6b0b058f5a417e24e190bf88ce8ccc1987a985d0aeea3f75379f70b0e6eea611e2cba90b6682734103e656ee5d4c79457c525bb70600828242e2a1f15775487de43df20af904fcbfaa5f3520c1105088584418921f67065385a9c134e3ed506168329457722732fcd4c20352252c9a9052b85fbd8b924fbae4d4c7c55f252a1a91e3282c3cd39a0c2d2b17686a777a20c2d36c78293bfd530be705eb8247df552153ef754c2875c5520be705eb8247c123a1f1d0b5f854fc185a080d5d54beaa66b9a0c8edd54c5c542c4aa2e145549e3b43fea6286c554c7c54164a08a50eb7a34843d5de2a98b8a828741126fb290eac858954e52af2904e18570c3b860bc30b1b8227c1a3a15bf0b9f830b4101a1f157f94823542ff227a93d43a02a4ef1e15a30b6387b1c1936169b06038781c1a1ab2e0c054fd4843b5dff298f8aa1984f1da83110452876bb5e53e729229b85fd43e2ac9b10bfc877e4aafde7298fecb0f434e531617067391d6db801fb29850487c5546520c490b0b87d9c194e0c2d065287fe4101a441546d885a9b46531f156a948295c113e081f0bf7b17242c1e475b061687fe5a45217f53c76754a6101a1f154894af725e36299297c94c7d5c192e0ca52234664a764520b0f06169b1b4178a54652b17a60c42fed91298f8a858dc2e7e1e8f061687fe577a1be298f8a828741126f5c95e1482674138615c30ee18564c2c2e1637068e822742b7e080d4914b28a43d1e1ff978d8bc8a3945317150b12a1483e4531e8f5914c7fd5a45327fd313d648a62e2a1f790f7c827e42e9e6d8f0f476f0a6143a80290b4e82f9c17ae091d0f8e85afd9052080d0f8aa10a4191e1ff93a32610a62e2a1fff04fc85894f4ca65a505de91bdb905317150bca88474f4ca60650405831cc121608ab29b2600a6101addc92ddb85c548eb6f3c905e2876542c4a08250512af7258f92e2315038acf238f930c010504857443ba20bd14b1885e5c3b2e16976d1889ccbe793211d6fe86cf2618020a090f8a830442c2216a70ed385fe4fe89bdc9c0d8a7323bb930b9f6e4885c543b2a17950ffa901ebeb930a67052b87bbc123e089f74e4b17262e2a1f1505e2832942c1e09f94da47a7262e2a1f1570e48583c13f2e4f10bfc959b44e65e1c98f8a87fe547a1c1c9a3ad85fb43f560c6b0639825cc10e6090b38c773b2614621df0c764c20042c420cf10b2682a041682088cd364c30242e2a08931eb4bcb242fda096d0f368262410a60a3123c77cb26181209ad1b91990332593080105f6890642f6209290ef882884acb5dcc9c63890ae3399326f90f8a7b32614120c930526820b5269216a505d28219410ce0a67042b8295c3d6e1eef050f8247c113e1e5305d085c543e2adf490552a832413f2d130d064ffd242f1ee4f150387fd263e2a17f9523077d263e2ab7490b07832943ff2a3d10506a6f436e9317150eac8589413f21f15727885fe53692d3490506931b3369317150f8a82c94114a086f0e97acc25c841d3499d9989ccb26931f156484875650f121f790bfc877e43feaa5490ef08749c3e4e0c6704b387b9c17ce16175f3885a9b4a93894906688549c3e2e0c5704ab87b5c17ae16370f30a542312930801060485c544bda7c8f0f30b192564920be10bf087f841a0217090f5387d442c4a16f3063985fcc16963a810b38909bc5ef1c6498400830242e2a0ad10b6887a5c2c4a09f10505825cc13e6365ad924e31243cee1f9f05e78793c101a6b57253a87eac14d60c730eb9821cc2be6743cc624c5c54143a16253a13a91242deec388d224c2004143ad8490bea995bc99f1d849850e87ffdcf120d1d044e828bc2e9e498704069ad5ce87a1ef304f997b1c2ce609730fc88241413160a0b042582dac512a17f105de95fd47885e78984069ad5c8a6dc7898f30b96430f13171541c482c9c3e4e0b170f8b85adc3cee0b770b7b897b42c4a1ff516fa879858713426f2dfa60e279b12096704ab82bbc4bda1e61213796edb9b130801060487c5580120bc5059282a94114a9e89056885b443e121e010f0485c54101a6b570ef882e8418160a0b04fc9909c2ce609730fec87fd415e609f3362a67a2617427c8f434482b9c155e096f04069ad5c3fea4a750fd5978ec18d586898ffab2225a9121715050e8224c101a6b575e448270c17861daf0b9f824c42fe26af504fc85654e775bc898b8a8287413f28b09048e87c743d5e1d6f153198413a9130801060485c5417c215a70bb387734126217f10505825cc13f22202e444c2004181217156184a5c243bc20be10bf08549c2b4e0b5104fc820352cc217350f79958bc79ea167305538200c6db19709d38482f9d1611a709850ea2c2417ae091d0f8e820352cc26b57303c958bc78c98b098b8a827e52611b3098b4a856548465930984069ad5de3625876e184c585c2c6e080d251aa59842e6a513f2b17890dc79ea2ef5152a8d7f507e19509e1e885a5bca130ab10b0c9631b8a13) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc704e3bb4e4196e08d30b89822dc184a08e37f5c726e61276153b04cd8766cbb7e0c930ba385f1c158651c50b617fae6156e09e5389e8ab14e252a198d75cc5c543f6e88b8c75cf42e5ed73080d0fdb6dae63feab798eb5cc5c5413521dcd0fdb85df4105afcb904ec82cdc2c4aeab98b8a87c543cc209f93bedab364a8ee83110b9b832dc2eca17033cf77f2e61926163b0f1d824ec2a760c9b0b4d8266c3b361dc7066385d1c2b8e1f13102a832dc10c61dd30b6185fd518e25c3b215cacd63117315a97b4c7c2e63f9a90b9685ccd585ed3190b9860085c542c3a0c6904b4855a42e4e171704db82edc2aee1f7704fb856a5b9421f151090bcce536721f790bfc87fe42e6eeee9059b66ce613b20b37459cabba43f6d8b39e99c85cdbe673163b4e4c854eba6730ba1566c64ce63e2a0bc5065282c94154a08a5059b82addc2720cb6f69cc324c11a6774f05c192aebea731f150fffbda643fce1fd7067b8757c16beb4d904e6826fdfc720bc5065282c94154a08a50b4785dbc2b5ee139d36ca84e62e2a09f90f30b9083fc731fff72ec8cf85a20216c70f638271c1936169b04cd8236c2bb61dbb0b3d82c1c3b0e1dc704ed821ec3c0e0a47051385ded19b217150fff87f7dd87215af7e6c82e846b9a168f04fcb90843bda8c98f61cc5c543ffe15a34a1c82d3c3df2eee95c6c650e618020a090f8a85d95ca1209410bdabef65ffb2a0390f0287e14196216490ab882b3419520aa179ec680e618020b710550af763ffb30a090f8a8587412aa16d553ec8592411923da50fc2832d43c0a508f0bae69f6614121571059482b33f7b3161d06498338c3ec6175d04698220c196a283af9ecc28241926bdd90f0287e141962164916509d63411a5bdd9850487c5419266775050a858542c9208d30fd69c98cd51e2d82f2ecc26f4780a17150f8a87ffdddb215af04528568c13f21f150fffbbba43fbe0b4f4150875f42eca1d87064d85b1c184e0d133ac6a67c3ddb31f150fff82415f9b29ad9059282a942edebcd9536cc5c542d2a15950fca8ab1479f24232cd6cc5c5413f2ccd9040085c5579b2c0d90b4a856543bda713d15629c4a51141fcd9851285c5379b31715606c8f014700a94d8d66ce0c642e29ccd98fffa33663fbe92a1261c6d36751b21ff5726c6536613f290a0f26cf958509b2d8d91e02613663ffed8d95c6ccd7342d1dd8d98b8a8589413f24536d46cc7ffc3cc2168f0fef833f46b99d0d98fff82cfdd2b21dcd53ac703663cc23c04c06cd0ae412a215510439829cc3ce60c730b39825cc11161fab0b4582c2c2c36a6c8d3acc7c543ffee35905e283294114a168f0ad785c543cc277db04fca0c4366b317150498828942fe1e3598b8a82e85fab299591e027f5663ffed9590b4787ffc3fbe2669044d87a6c17360c9b04cd85e6c2d8e17c70423904bca7f25fdb6e48765662e2a99598b12b7243d2b31f150fff82a95cf32c159121082b6c13361e9b182c87f7b82b3ae99050485c543ffe0ba10fef87b8416c23059057085a3c11360a9b0f4d82e6c13f20c9b0b4d8266c2f36e7290aad87d6c3fb608bb0ebd85b1c2eb60a3b04dd85f1c108e0b4f415085c4c63ba412f29fc880847dba0c637dd4b06642ede771d702c820243ee2ff990f9485ca450ca15cb0ee585de418ca0c730b39830bc14560a1b1eb4b79c3c0b30a0904d887b242d920ab8ffccc28242e2a1fff0ad887dc43e5217290bbca2e64185db799c63889e552f338c99203d79e663ef2ae990fff826fc3d9a1ff54638a13c412e6084b05e5ace63173309e5044c82b13673317150f8a87ffc17421fdf0f708c1642d1e089b0f4d82e6dce520c9b04cd85e6c169e16c70be38211c2bf282a129fc830bc825e17130ad785dbcee3a0c6304f282264c8ba17590fa285d441a0a713cd0ccd91743aa1c199bd628587303331f150fff85a3c17f20b4f46d887f7b5d331fff0fefa4a844bd9f699860087c542c3a1fb37e8c87754186a0a350f338795c3b6e16ef04f78317c14be095f0aaf8237c19be1ff56e4c87de42ff21ff90427bbba4121ddc99b23bb526339330c9b0ecd8771c2b8e7f3ac64cc5c542f2a1f956284752663e2ad719048787df4194ab89959988267b713316cd604c8267d46320c2d0bcf8767cb8761715215c8ec44c0ca1d952a837026610e61e734638831cc12e61d9f0fd582c2c2c361fcd1eb49fdd42f3dd719e18c8267df63216cd0416830b56631fb1984ba85bec133617470b6185c5413f2eee90b818213b66331d9f0bcfa31c4b8768ce8d18cc20b56661c3198bbe8267b063316f973947f4663e2a161d0649a80642cba0afd0efe82ff42ffa1ffd0ef385f9c3bae17d70bbb8787c3cbe1fbf057f87e742ca6ee19046a87554194a08a5054785c542fbe177d0fa182d1c2d367a0f0ea785be5ddd1ee19e70c85df42fbdce19c90c85b343fea17df0b8a87c54105a0c2d0f5f874fd8ed28c71215ca33a4c0ca0a8f0eca828943ff234ab50388753b24331f156e0c87de42ff21ff90ea7bbba4151ddc198fa18751c168e1747064d85a6c1336089b0bfd8331c2df609c705d087fd42fbe1715133482034151e162504fcbbba48a6e1d4f0ee69b37cef1e1d3ed00cf77c42efad9e90a9685b9c13ce16d704eb825dc183e085f043f855fc3afe08f166f4a1fa4101aabe8c3f4c7c543ef217f90ffc8253dddd2088ed5f4e80c43b9a0ba10b8a96ceddbd2266936029fd44105a0abf2a2f85c543b2ac6a175b87b7a6111e16252a2f737a62e2a1f1505e283294164a08a50447855bc2d5e09f90f30acc250621d9e98b0e8324de1d21ec30be187f0c10460a170f0b828dc3c6e1ef70f8f87d7c12fe0cff6a7487fd51dd1eee98f30b9ca35dd31f150bfc89ccb1dd3e2e90f0985b1c3d8e15c7064d85a6c3b36089b0f0387bed11d21f3f4638970ec85723b116974899a4131dd2e98b8a827e52ac1e2e98f8a820b4185a1dbf0f9fb1da518e28ce904c78329562620912c674c5c542c4a3cf93032753a62d9a1e130b6387b1c2b8e) (ReplayFast.packedGroup 6 0xa2c5061a828d42c6a0a5f04cf85c54124ac6c51e008771c19360cfb05d0b2d14121e08fd04ba87fd57fe23f6d15118767cbcee17cd3a6d820754bf2179ee362c2e85258a1ff555b88fdb45446084f2f3b85c0c4e660c1d05a385ab4c99992c5847eb2d14121da2c58b8ab73143c4aab4530886f3163feaaa04ee62eb31531899cc5aedbb55e56989acc58ffab17e3998b0b9b657c85e6d32f1b4c59e7c97144683a080b0639879ac183671155abc90944f0a198c5f8628279c13aef3450ffab5513e18bcb4575a2b8315568a0d0ef062ead14161e0c970b9a82e856e8a09bd0ffa8fdb4544657db587c979dde1f1b7458ffa961dc7eda2a231e32979dc2e06081d0b3685c3c2f9a3cf4f5a2c329d568b1ff55b2272d163feae544c5a2fda64117df3458ffaae513668b1e616c6c74d162e2a09f91c9c998d4c72a2e5505157f517ed321536dea2c58743abab178cea2c5c0cfc21ed4586008587412d215690eb4857dd0a89d545cdbc8223dca8b17150f12b45138a8b6c5b309b6151782f20b36fca2ea8142c1db9458eacba013b28b1d597b226651610020a1d0534859a43a6e1e61376d91a3ba28b171504fca83e510f208730f3982dcc18e609730bb987eac2c36156b388abc3e3ec8bd6455dfc6d9161742f444eb22c200418121fff066882b442da2088906448215c2dae15d70eeb87f5c146e0ba10b8a8249413e2080b05058782c18e609730bb98306c18d6081b787c826f555f21d56fa22c7c5411261fff542287b0c3b260b93060b8585c2c6e0aff04ff87fe55409a8458fffaf614137a1ed905e6a81143a3e08fd0af7681163ffecf850aff8205c106e08ff72b0899a46002688ee7c2c23f416ce0801060485c55270a0be10bf085a242bce0b510b79827cc2be60c7304b9875cc183617eb053582495e1f19385e1c287b5c2faeb604e1c2c30fc2bbeea0555026f6173b0a0bcd74c26761614121f15064987ffc2d4a0ba504328219c14ce0a570f5b87bbc143e151f058f8327c3ff2bc04f4c2c7c543ffe81850ef08549c2dce1de70ff38285c3ff2aaf90eb3606163ffea4850aff8205c106e0cf70e8f8757c14fe1f7f047fb9a143ef2660ef342c30242e2a1f150fff9523c7eda2a2372b0899a41136453762fc979dc19361ef9057c82cfc183a0b4f0617982ec18e60cf3040585fc43fa21d49180c858c42b5e17250bb285fa47005a4858f8a87fe52c0a88857042854b43dce1ed704bfaabe42bbd888586338315c183e1f1f557c857bbc10b4f5b5f8282f9c17ae0cff55026fc1618020a0979828304414921f270f0b82d9c2e2a080d04928fdb45446c5f93307979dc3ece1ef9060e85cd42d4e16ad0b8193aebe60b93050f8b87bdd54099305850485c556c0a080d5c82aa814109209251fb68a88d8bf2660f2f3b87d5c3df20c1d0b9a85a5c2d5a170322889a534690db9058b8a8324c3aa61e371334824947eda2a2362fc9983cbcee089b0f4d87cfc3df20c1d064d8266c2e6a1f4f0b5682fec2bf617031a436d816187e0b575502658162fce17d74d028226c19361d471e81820342fbd9a05933485f7bd40b08fd0bef6a816141217150649ba014174a08650f5b87bbd01f209b35e02823f43bddbc058b8a82e84618a1def133485d8411360c9b3307822ec3a8e1ef9057c85e3c2d9e170310628c4043b0608c2f402c28242e2a0c935dfc87cb4155a0977042f821fc2afe9b7904d985c54124a1ddf04068777c2e2a0ba11334948bc1136093f064d9983c2e6a0bfb0f7cbadc42ee9bbf9f5fcb57e43d3d9bf985d088423d7f3c3f945fc82f3530f18bf9847ea4fe417c6aaf91e9e64fe7ed32987904069263b87f317154e7cb77e413669df8eefcfb7e53bf3d5f94c3c7b7e617c6f5f90bdb8992555f1f5f9cafc82f7dabf308fd557c657e611e2d2f97cfc697e612da2058e2fcd04ecb876c2f8fcfcc7c541742a9f9056aaabe4e9eda9f9a53b830042e2a1f15557cb49c4cbee2a231fb6979dc2aaa1f551e0085ecc15f27edb040e830742f8e15cf0b818fa6413362bab10cd9ee3c3d361dc1040c8277c128289f11e7e6abe64cd2caf98f4d8266c2f8e3c014b3074be611fa6e4d547c8dc742f0dc2f9a15c8d074423a783b1f4c8307339f31715050e8224c2b3a09c30ae183474113a877905f1826cc44320c730439ae3e62e2a0925215c9576c4ec5a8f9841f85edcd8b674f6f87cefee41425b0f98ef59f76c2fd590f9b9db97c3dd2f1a0f98ef58b95499f580f9fb4c85a7bfef3f699049b6fde63ffe8f78efbcfda6415bd9f798fff831a419eef6990efb63de6136e1d1f7b4c82a7baef30c010fff8310592f20816e3bcfda6416fd8779fb4c82ffbf6f3f6990b7f6ede63aee167f4dbcfda642efdeb798f8abda643ff2158ec5bcfd4e5a1b1f379860087c542c3a1fff04b4855a43ad215b7047b82bdc2bee0c5d0b3b82fddf2c20b370652bbee36af33b030449755e611260b0b0f85825cc2ee6fc7922e6a81e412363302ccbcc211c6501e979927894a5b52f3f6990f7f725e7ed320d16c4bcc9e54c10df1798f1687edb62f3f6990bff745e617eef961499cb7285bf71c179f53ca05e62e2a1f150559826cc2d2a15950bca87e5417ee2ac50fdb85df574f2dfb9059282294156ea6d9065b6e9e6185a0c771e7c93e0bd4f3c2797cb0bb1e42e2a16f9067c85cdc116e5ecd042191b3384f3dc79663c87edbf8f3096b483c6f1e6787ab6b8ee3cc5c5413f2ec7985d087fd4a30dcc798b8a82fdc2efa1625423cb7ee43c5a0c2d755c831db08f31f1505528229542720cb6cc3cc7ffda0f21fded43cc7ffdff721fe6c43cc5c5413f2279528c3741e7ed320a3ec83cc5face22a0c12d03cc287412d65eb722e67fee7ed320916dfdcd823c1825dfb985f1a3ae59f71efb9f85cb5ae418edcfb9860085c543e2a161d0649abae5a1720c6904b4855a43ad217270b8b826dc176e15770fbb827dc2b52c9b904ec82cdc13f20ba1566c85cdc4e665c070b818751c2e8e09113cf78326c13360c65052a85d9415ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac550e9682cb4143e1e7f1ab082f342fda1fab0635831cc12e608730f358212c2fd617154e4a826cd998a266941326b156143a089343ca8270c2b8617154e4a826cc101a15a977ca826f411fa1e8f0f12827e43fc61deb0ff58206c18e61d730bb9821cc18961e0b13ca8336411b29c9505e695fd3df2b17154e4a82f8c1366498f049289d8c3bd60c73043987fd571f187958406ab6542e2a9c9505f1b0e54931eb39504d487fd53f89b3958b8aa725417c609b31ab0be713872b17154e4a823f413520bcd04928583d4529ad958b8aa72543c4a356152cab6653ab2b17154e4a826cd9689a5958b8aa725417c609b3321bb2d13b32b171556f2a725417c609b305e6a6313e32b56cd04b9827cc16161ff557389d9d410e60c7357786fa562e2a0c930a9687d4c2dce16d704bb875dc183e085f052f821fc18fe157f0ebf856a42e2a9c9505e682495152aa2950eef62a562e2a1f154e4a826cc3ff2cb45044768a562e2aade54e4a82f8c1366080d4c62672562e2a1fff0478826a57ef2d7794fbcbb09576f217150f8a87ffd5bcae8150eac85895862a09ff0aff87f5c106e0af7058f8757c16be0a7f0fbf823fc167e1dff4c3c830b516f20ab3056a9013417661dc70be38326c13360c470b6385e1d05421e6104fcbbba506220b4f0ad78568c162617350ffaacd14139a09bf2cc6a67c3862b1f1556f2af515322a17170adb82edc2aee1f77047b827dc17ee0c777cb087edc185ad1790fbc823542ff2c7890b9b664562e2a1f1556f2bb595fef2c7797ea2a1de501f2df797dbca2d15ed3216df7c0a8798413f2eee90467a61e42ff2d41505048324c2e6a1703040695b45682a16cd24c7896e465021d8705c385e1c6d460a75064d85a6c13360bfb0b83857ec2f8e9c010b24875d42eea08f505d68324411a6261514986d0563fead8d8ea0ac2accbe1e83110bd7820342e6a9d44fc0ac7c54100a0a3f0506a43e3d02b1fff780abdf95fa8a0836f80ac7c543ffeade50adb823dc15ee15f705fb831ddf2c20b370fbe87fe4194adfb9061687edbefcb1fff56f2bb595fbca09ff0aff87f5c163e1d5f05af829fc3efe0b3f0eff85a3d87ca8b79202685f1c13361e9b1334a61e387cb1fff061687f7bfbcbf6995ea2bfde58ef216df5e126b796161a1dcd0b8a87c543ffecd65055985acc3d6609b30b4a856542f2a1f95042ab5de53ef2ec255fbcb73942e2e15b705db855dc3aee1f77047b82bdc13ee15f705fb8ab147ad20c1b050d831cc2ce6080b0f5587eac2d16f2a576a2b4b94194a1f7d04f6857b5bf721fb70416859dd7f4ac1c8e972c7c55da8a8179065287df5bf72f17941b2bcde3b9cb1fff76b2b3395f6f21f7ee672c7fd55ecabd457fbcbda658ef29b797ea2a1de5bef28c710b6f9c4a4e27a3d696e128306c18e69879507287c542ff227952143683961002080d13caa19843ea209bd066c9b054a329af658fff827fc2bfe1fd7041b82c7c3abe0b5f053f859fc3bfe8c711eb4970ed16f20c1b050d831cc2ce61eab0fd585a2d30f21fff0416826fd06cb475b496487bb51d92cec927c67b5963ffea979047f7359618121715044987ffdfcca1ea504d287e9c3f2e16b704db82bbc2dde161f0e8f85c7d02ca0be30ad487fd5c2cad34560b2785962e2a1e2560b2ed914141d8165e85c82a7bfccb0c09044987ffd78ca1d2d059682b9c15ae1e770abb87e7c18be17bf053f879fc1742356163bc85fb417c61fab0635831cc12e608730f358212c2fd61ff5413287565508982658f8788fd512f1bc658b8a87ffd854a0bc50eca82e55c74a09ff0aff87f9c102e1fd7041b833dc15ee0b1f0eaf82d7c2cfe1f7f047f88e0c3bfed0650b1285a3ba0cb17150fff87564104a0a250bb7b7e942b5dbfa5c06cb7323bf4b0ba11c02b3e942fea9798e7d2e06642c3a1fff0fef899a411361e9b05cd8326c1336179b0b1d8311c2d8e17c7042390135a1b2a5250b3a85fa4ac7686b0f1d2c5875fb4a1d5d11c1ac5e3fb4b17150f8abba95bd4a85a5057e8579c17ce15d705eb8257c2dfe1e25064787fe5798985a5dcd2824dde349b9a58b8a87895e34a1d270f2b830dc3feae8a4f8d2c8e0c17fed7794fbcbb0943dfe0adf0b6f854dd6d72bc24ef52c5c54124a0bf6f752c30043e2a161d05f187ecd3ef2ec257b4c825a43ad2171705db87ddc13ee1fb70bbe87fd518e2f2a5215c9c81be54b1f150ffc85fe4166e173713caab363854b17150ad4820043ffe88a50440832043a4e17170f2b8575c3fae0c377fbc82f8c3feae8a50eac85c5413f20ba12c9d9e9ebd14b1f15044b87fe5ac8988a5860487ffd8f8ad725060b827dc13fe877913b1877ac2fd60c7304b98242c18d61ff5060e82074135a2810eb92c20043e2a0a1d0fffb349418d20a690b3482c9c3e4e1f170f5b876dc12ee0b770bbb833dd3ef20be37e92874dd064b1ff966e27f4963fea0ba13c3ba8f143ef258bb0bac734963ffeac256bbcbb095f24a1d5f0fbfa14934a4b1fff455882d3b0a4b1ff540047e4961802161d6912825a42ad215b705db875dc3eee08f705fbbe585ed72be250eacbb5143ef2b6b8df12c5c543e2a0c93059b87fe43efa0ca504ec858ec12760c9b04cd8771c2e8e0ac30b6185c0c1a061737046982e0c116e08f90fdba79c57961d225fdbcaa5e5ed32df797ea285b7d78f2bc258ffab7097d6f2aa050ac77b0962e4ea878d612c7c54143a1fff05f1ac0942d3a0afd0af382f9c17ae1f77048f8257c10fe1f7f7812875643ff21ff575fc7c0963fea4a8ed812c7fd410020a1d601285f5537f1c025ebe2b17e42e4e1e675b228229b3f8b1fff05338295c2b6e09ef0a8fbe514163dd7c58eac9d63d3989e7c584f7991dd4789c7c58b0e87ffc3aba1ec3050b87bdc3ebe0cff0affab31562f1f3c585d0b8f143ab21ff5542278f17968a098ed1e2c5c55ab8a1f270f8b876dc12eecdc50f12a17143a6dcdc58bdbb33144cd2b5c58ffaa6513ab8bf9c50eea8259c12aef34532c7617163feae804fce2c30042c3a) (ReplayFast.packedGroup 5 0x9f7044f82bfd4d6a083ed4dae86d43dce1ed70abb8287c3f7e097f535a8577b436b17154e4a826a4124a1fff55aab1ad43bc215270b938219c2dce1de70ff38285c3acea6b5c31ab5f538d6bcf35785abcad5356a1d59799a66ad62e2a1fff4e4a826cd968a168ef95ac324d7d2afcb50ba985f9d466ae8b50eacaa2d3f96bacb50b8aa725413661ff568a26b2d614121f15431abe2d43ff2a4b50624a8a5416cda4b5c31aaa2d50f2a1deefc5ae18d41a1e0ca70b07afcd3d16bb0b5579a6a2d7116a17df539a622d7e66ab0b4f85ac7ffdbe69b0b58fffa18d5ab2a168f04478329c2c1e0a8f5f9ac325dafa9df358adb875ddaa6a0af6d79af56541a1dcf358b0e875742e2a9c9505f1826cd0c6af3c4d39ac5c555bca9c9505f1826cd0c6af0c5514a85fd41a1e0b5761fc7ccd62e2a9c9505f1826cd0c6aab44d19ac7c55392a1f790ffc877e447069c9505e685c55392a0be304d987fd58a89d535860087c542c3a9c9504b4855a43ad208f70afb82f35126a1ff95a1a82cdb126b85450fdb8203411fabe350ffa85c55392a09b305d09983b7c6b17150f8a87be415f21737045b85c0cbd9a79ef13998295415ca1d47064d9dd3b0c6b161d0fff8775416ba1e670f2b876dc2dde0c5f04af8557c16be08df066f8d5842e2a1f154e4aa90d43ef21ff90bfc8243c109e1e2505d0bad53686b17154e4a826cc179acb44d21ac5c55392a0be304d982f35cf89d835860485c541126d7d50f52826943f4e1f970b5b82bbc2c3e171f7fea856a5bfa9ffd58b8a824953929dfd5ce4a82f343e2a8fd55c6a8283b1fab17154e4a826cda689d7d58b8a87c54143a08934e4a82f8d33aa0a9d0b4e87a742dfa1efd0afe85e4c2bce15d7048e85a4d72aa09a905e6824943ef21ff90bfc877e4191e154f0f309ce35abaa09bd285b757562e2aade54e4a826cca5a27ed129c6831ccd576768ccceac30242e2a1f150449a725417c609b3636a874b4165a0ae7056b879dc3f3e1e7f142aa0554135209250fbc87fe42ff217ed0f878793c18d61e614daa71b562e2a1f15050ea72541366bcd504ce85674182e0c3740aa826a4179a09250fbc87fe44ec61e8f0ffaa83e379ab08010b8aa72559eaad4d5546a832041352092555aa753562e2a1f154e4a826a4124ad8d50453ae3563ff2d5f8ec6ae725417c61d593ac76a3563e2a9c9505f1a05543ef21ff90efc88e0c6ac2658f4e4a82f342e2a9c9505f1826cc17426136e7aac5c55392a0be305938e154135209250f8aa725417c683254e4a82f8d6b899b5584b995b33d6abf1954e4a6ad5618121fff066887c243a4e1717042b8795c2dae1dd70feb828dd6aaa08977aaa85c55392a0be304d99363beaab0bcd4e4a6d5563e2a9c950ffc82f342e2a9c9504d987fd5b289b9558b8a82874112681550b4e85e4c123e15a90ffa85c55392a0be304d9ae514951d8155cb2a87bbc3f3e175f0b8a856a42e2a9c9505f1826cc101a30556ae265956181217150449a72541366)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fff47da831a43e4e1f170b5b87adc12ee1777067b87bdd4d6a17b6c7dac7ffd376a096704ab82edc15de1eef042f8797c3abe1f5f535a87a7b376b1fff41da85a9418ce0c5704db8307c3c3e1d1f0f8fa18d5b06a15eec1dac7ffddb6a09ff053f87dfd4369edb5df4aa96d415fa0be705eb87ddc123e0cff535a82f7b4b6ba9b50f618585c2c6e) (ReplayFast.packedGroup 0 0x27254179a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b102 : f 102 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 72, 76, 79, 97, 137, 205, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 137 ||| 2 ^ 205 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h72, h76, h79, h97, h137, h205, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103
