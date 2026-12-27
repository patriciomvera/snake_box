import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 20342374506501) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 21442020368391)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615582834823)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 12550643867) (leaf 14698127515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014032031895)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044227608610) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 33538124849165)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739076749) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384971431) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605737)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64324987297813)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702322573477) (leaf 134702859460773)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 97926681115943860034904130)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 1630279) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 128107132035269) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (leaf 1712209)) (.fork (leaf 53331750412305) (.fork (leaf 132505178579145) (leaf 132505178579089))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045589)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 117112149942421)) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232641372183) (leaf 65427317907479)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 53332287348761)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538582734) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 70925010280529)))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 16309346531)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630988))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 1957999) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773452463) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))))) (.fork (.fork (.fork (.fork (leaf 132507192107217) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721)))) (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255266907)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315707)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727731888189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424097) (leaf 4489633))))) (.fork (.fork (.fork (leaf 4522401) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4407751)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407763) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 117659287601196)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 14698266670) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x885a8b2e07ff91dc50942072d03a681dc81dcc0ef603bf01e011e0c472b1ddd0fff23b2a39d80eb2077603e001f080fac07d907dba1f788e561f4a1ffe47594527839bc0eac0ee707c701f241f2e87ce231a918647c3c3ffc8ea80ff703f803fba39dd11108e968bef03a203b181dfc07ca03fc11cac3f251d0d186c0749076783c1c1f3c07f923958fcea39da1d041d7e0ef707c783f781fcc472b1f8d05446216a24dc0a400fff22ac91ca9085c072a0396039b80e800e8703a321d200e78c6358bf9468d234d83ffc8e4407e66391911443c941326383432798888471a432d01d148caa469e4264c69da38aa1511885a866d02bf41b4823aa15158c6a470a44f711c35120e44320e7b4635234eb11a03e2518d40f1a8e5e078b469282a2a3ffc8d520e8e03b283fbc0ac446fa42770279c1e9cae1658a7054442a2a16e10b72864e47ff82c18885a866d231a91b350afa3df1109b055003d4c2d9f551190cc95a3204f005e702dbd16dcaa4a47a72f98c0b5a0ce603f6219510cf40d060597819780b4c064660be82ed81eccc2f645238f6b80b9a3dc22b170544432723ffc160c442d4336918d40afc21360aa007a9854464332568c82f3816de8b6e55252f98c0b5a0ce603f6219510cf40d060920a16980e04870560be81b441b5c0f66436801c401bbf0cd608ea8545631a9111013dc46a24483c432a31a91a751d5c0f968a7b469a8d1d465a03f2c66487ffc69187ff918d488a20792478f839781e2c0791074f45fc83ba01df08c901e0688a21e360b728c9e47ff81878187e065903a501ff10a888b062216a19b41f9e8562057f111441e4e85f62334a13c81e7c8605233281ed10afc1540109b07a9846182e201515a2db90fda8b471f3122cbd5a6cb8580a88c42d4336ac0584fb9bc582a2310b5190c066d231a90cb18864057d03c6a3addf6b41511885a8c860336918d621741515885a84ee04f7013d02e34442d459701511885a8c860336815fa157c10050a8a85b96216a1294094c094e04a783bfc0f080b2e231d227b88c443b5e84fa8eef457f017d80afd09f20b728fff02ad02e5c0e74075803ba81f041f5c07da07db01f711f7c0fbf0892015158c3c89ee03c621511885a866d0597432a82a2310b5190c066d0597436a823a215110c9cc5fc4294014a40e6c075403b901f000f9007cd230581272304c15110a4110b68a8c054562ff81e2913dc05444583110b50cda0afe864f05446216a19b6180415110a8a85b84327310b5190c45c242e081708170c05f802fc82fd8194e0e8603b082dd80ca00652229ea24dc165c0520027702abc153c055202aa027b813de04f6027a02bf80ac40790479ba1e95085a21e022e5a2f3858e00fd65105913fc67224525629a2a97e1bd41511160c442d4336870bd386821df06730a97d0e6411d10a8885454327310b5190c066d22d3a1678167c0e7f03af01de80faa07f20ab7912f1126e05200277027b809ec05b5478f21e690d6a842d8ab5054442a2a16e1885a866d22ca22e1c0b880e8f03b3112f1126e0b2e0290013b813dc17a44793215f9ef7c10010a88c42d62b69162c8af8880f049b814822acc15110a8ac42d4643019b42bf009370290115fc0e5c89ee02fb4333a216a32180992b7e60a8ac42d4643112f113dc04f60b8d044905bee442d459701511885a866d057f43688200215110b70c42d464301288128c0e570ab8024dc0a40054442a2b10b5190c066d21bf910b5190d0d2e0cec893208e88fff044b011e41cac074c03aa81d601d7c076203b223b388a8a074e62a301511885a8c860336ae088597442d82a2b10b513dc0b2e02a2310b50cda057e8401054442dc21939897885c2065381f280938057e89cd05444583110b50cda0d0603588359c0d8208df4238216380b1829ee42daa11485a741511160c442d43369144119cc0d06035301ac41ace06c1046fa158489f007b154f730bdc0b1a0f3742daaa97c5a7411d1160c0672068701ab05ada85810683ab23c0ce8047e46a70a97c0ac20f37627c10bdc3d8c1a591a5c8ce6033a019c81a1c0d075adb04004583113a1080408a704ab811c11a0c8d074673019d00d58067902c0820b9591e8dea0800c4e108e905446216a32180cda42065bbd44d946730341811be84704e9a0118408a4404e0800847442a222c18885a866d0339034381a6c06a10356035780810ad6d42c0811840d08ac8f02c8a44a40cec047e427c8351c0a60218042a62321c51a2133a0a88c42d4643019b4895887c203ea81f742248156e0290112bd0afb0de6885a8c8621032df7823a215110c9cc42d4336912490b3c0b3e03f904490165c052002daa359d0d6a8ce6033b019c81ade069206c701511885a8c86033690cae1c0c16e10c9cc468461b818700a88c42d433682bf80938447345e7017d81e4c8a3f04f3019150d8a8d8f43642339819dc06780339034980d0c156904cf21339885a8b2e430705446216a32180cda2bfe029005e910d8a8ce60339015f9efcc2bf888a605446216a321888b22bfe222f224dc0afd0dc60a88c42d4643019b422490d020a88c42d42fb024dc165c0f16886511242227444982a2310b50cdb0caa0a88c42d4643019b457e10caa0a88c42d4643019b4165d0cb20a888c9e42ce832d80e800ebe077b01df01f1c07d607d783f7c1fce07f4024e110b5165c0fc742a2310b5190c066d057f432c82a223ffc11ac09371ef48f77c7bce437b1eeb015110a8a8fff21e621324147c43f407fb81ff00ec8076503c081f301f6e07dc03f803fb81fde07fd5e1322cd87ba08cd602ab087a119be0e46439221b440da80714071f01c4865a8042d04f30e7d46842079d47b3218b4192e856202bf10ca10b2a07ec50e8b7d282a2b0be487c2874c03ba01dd81dee0efe077f83c1c0f0cb3610777a2cd87b3484ee02aa013d86fe21db60a88c3831ef60f76485f43dd81ef40f75c74d207e102168279873ea0f3f5e132181415fc43cd42ca055515ff415f9d57c3ffc879043ba617d076582a2a3ffc0ee80eff03c0a1e100f0cb361076ba17d413dc05261dee22cd8777c15151ffe438321c403fdc0ff8076403e603edc0fb807f007f701ff50f24852602a2215151ffe438a1ee822abc43d08e46439221b440da806ec06d381c4875883c265ed107a9109a484d151c00edac1ecc857d0ff9853bc1e9c879d428e81ef56e2a853a052f9ea787ff82cd83f34e9a485f23dec1eec81f861bf43ffc7b3c3fbe1e3c95df7b3909ee86b7057e1ee9903443ca41cb1e1143398dec415151ffe077603e101f641f6eadf744f7436787ff81ce01d5c077407c303e58842c1f321f0c2cf386cf057e85e5040042a2216e1869484a204a301cb40e9a077521ada28fc86823b5a0a88c33345e70470113cc04cc434821a491a4c8ce6033b033b80d9206b506c7815f9ef9415fa0ddd0d010ab40e7603ac90d108652b7de0a888a3f078ba15f9fb7c10050b72c32c42af02af81f5e0fa6619b815fa12f417d886541e320a8a8a4754a5057e851b057e0b4305dcc54463df1168cbdf282bf42e682bf42bd82bf42c482bf42068216baaf823a219390a500529029501cd80eac0772077381f040f9207ce1ef4a15110a40054442a2b0c000f14857e0c5f304c509e004f207c3a15580a4407a043cb217d80f6cae0d459781f150c6c20055714234fd42d27a9a0a8889e609c7a837c40ec95760d453a690ed505b945cb3d9b83029bc582dc23ffc0b8c966f0bd542ef5ef6b0b1078b50ba474d23dd3479faeb152a8055a6190c42c40793c2bf82a22151585b28745216fa27b88586397a0a8885202134a1cf50bec41b41cbd0544615fb0b280a4007e560da01e450bec16f4438d21b501c0e3e5709208f8c47ebc15110a8a89ee216121e45147f083a0a888a3f8369054544f70f0803c8c5c6885750ad20a8a89ee02fb426982a2b06d01d3c89ee2134a17d875bc1515855c84ee04f7013d05374b00a080084016134b0818179c40f320da0b3b42a803df103c6a323d191c9025614701c411c4e878e4368836b80ac40b2f038101b580adc856a0208a10480810842809058b4645b742d59eedc10050b72c1712134a1284094a04a604a70253c0e98077403bb03bdc0ef8427d5ddb427c9ecb0ed782a22327909a086ec437721b440da80e46038d05500201e061a430ca1814180e076d465ba183484921dba080285b96123a15680abc0abe03ac01dd41f0c0fae07d781511193cacf307d322b790e048e07436881b501c8c071a0807818690c32984a060383cbd2a800cb7430683d1913bc1ea658a7047561192241c09080e560396839d80e82423d457f073d8ace81cf5846c3e570920839f93d4d08a60cea867615230490473f411d5843888960241024180e9a0759075f906d21144a19211243a7981a68afe0acec21f96b6a74d01a1caa32495b15089f2b849047c621d76842a8755077301f081f1e41b420688f16a102a16741d7c0ef603eb1081883683c7e0ce486754677a33980cec067806b381b160d4c1325fb7d074083fe0fc603e910725099305d20a8ac1e94264905cc82e8875e03bd084e91ebe8d67435b2291c19cc0cee0339019f881e805445f2a8aa4c0f349ea6748f41cd20eda1de81e3ca13a46b3a1ad519cc067606b781a481b1c042d0aefa8ce820030761101d070a160c41d1076b02bf82b3a12411f18878ea0ddc1b4a0c89069883948eaf078bab7902a2507181d6c0eee20da078d857f05674837641c15704074ea0da0f95c2482078e5bc0ab895710410010b7084a204a303b59085a2a055bc5054444f30f7bc78408672433aa33bd19cc0676033c0359c1b2c06ba10153df2823a216e10c9c8b3e059f81de80faa0f1e509d2f0691ace86b54673019d80d540d6f1140218940b8c8bbe02ee8578823a2132482e6417443af01de808f0213a46b3a1ad10d6a86b64673019d00cec0cee0339033d80d08067e0200215113d4c1601446fa11c109e408a7043791eba0763ef8875781f55fb7c100108e88404020281018085c085e042f811f00e54072c073701ce80e803bee0397215150992073c60a9a2bf80a44159d039a22c182482073e4231018d816acb88e0800847460989034510bc085f039e217d815fc41355e09a403d0a888e4643922fac40da206d40398a1bb01b4e071202780134909a292710447a7fcc1cbebde30e690e66607a0f04d15fc1cf208e885444327214a00a52052a052b03e1d0bec0afe1f2a904641eacadc61ee30f928710007a04a77813450884054c425d0f67c27341511820241134807813c855261e5a0a8885b847ff81531317c8d4646a3a18980ce80676034e81af41b1c050143232323d173e0bb60bd5054447232fac40da207a04376013c009a4854c4c5f212a01a8c86262cf33dc4201f0cf7433ea19f919cc0676067701b2606ac100108e88fff044b811300eaa0ebe03b101d911d9c0544475b2148011bc85f6057f01a112b3a0676035a82db916ac12410eb90d8e035b3df287e783adc08ea8544464f2fdbd090a0a570296014b40a5c0ee603e101f281f3c08fe0240819607bda8c8603368afc0190c14ab204b21b410da486d64368836981b5c0702038c01b740dec06fd071781c781c4e21f803e2215150b728b0602b10add47b8a0ade43e322b387fd437814234819d80d5a05811f7483db90a44051545e386418200a15110a8a85b943e2217d88092851802ab0291c0a440f5747b7301850da2070603880f95c0ac4406647032381d0e0a8da6036a036b80dd40709038d0377c0c3486194c25018081e5c85cc452f82f180c1804d0457301e850972853a04ef0106040488b470ae91241200721f19114e286471030401437481bb00e040718030d261280c0440540208a12e409a0884f7e0f041205639000415bc8ace092081f196f02bee9433b01ab42c0c10050a8885b95fe0014807ff68409020902b1c804887104388a1b441b4c06ec038101b740dfa071e02692134515bc896602f282b381eaec001092081f1908d206411bc0a14540cec0f6e435681605f74d00701eaeaa5244b301bb51b4c06fa045b8a0e82a230004801c870546d70377c09a484d15db58ed503fe60f2e43d0aff507b74100115bc9241056701f196f028676033a81ab40d60040842c081184891c100154862a39022a8e9c554281022080284115fe783d5d7fc286ec43772377d0da206d406d701bd40e200e2e038d01c147e0e840142dca1094109e0ad604eb01731183c0602185f040142a221345109e04c104c301e851edcbfd0436881c4076d60f2e452f827786e7e1ea6444707027e0f3dc21fe607ed9f83c16e50dd886ed4368836980e20071502b102b7915ac05cc43012d339fc0010050a8a84451fc083d5d7f4a840915baa1c090e088705436881b541b5c06dc0388036fc1bbe3db84269213450ab0041a0ff98f6ec08d411c6080284115fcfa377d1b5c070556eb054442dca134909a2b732167401304130c07a147b7214e87f0486d1038301c4076d605cc479721808158c1ff7452f8381940488da605a381b600e12043c2b7b070256eb3dc256eb040142a221478146e0f5747b725be07b4486ec4376a1b441b4c06fc037d0f7ad130c0465144f047542a2232797df085a002d102d181dec07d607ef83f9c0caa3dd44643019b47df2159402a2a16e51f8e8afe1fa3215580ac43f4b438421c250da20da60388038180e320ade430ca18690bc440f215ce8605079b255003d4cdda21f8ea1360aa00fc547e5a86ec4376a377d0da20da606d701c400e12070502b1016e515ce8ade4301017310ad207ea45ab0a8c87d762dba080284d24268a15887e3a0411425a010600834096602ba21c290da8070c038e018c02c5410050812084f056f238197e068da60384bf0682dca1b410dac86d106d701bb00e04070807138134909a2bf0602e6217940ac42b7a0b72860205d78ae78200a16e50e0487054368836b80da0071006ef8dd00208c32195f7c10010a8885b85f6f22adc0ab8055d03ec02dfc7bd08c86033681f490bec156e7dcb37814231019d80d6044a615fc159d092083e9d16ac0b6e4822387c9f6b2fb6c165cf09a0bec0b2e1d348f09915fcaffa0a88be071f62a19b4151e0549054b02a5c7bae3de71235052d0247a86cc433c01a283d4cdd067d543dd71ef38e9a4784c85f6057f05674426c15407d7305444f533eb282a2249040fdc8b560f5302db9546439f46e830e46439221b440da806ec06d381c49daa416e17d00877d02de817001ddc91c0057f056747caa054442900fa442482056203bc22b79548c8ace033b01ab40b020b5605b72f8446b3c15151ffe37f00b44a17a81ace86b55ed0833980cec0ede436483638148e2c9316e3080183b8416e10c9cbe7242fc817e80fc885f6057f056742482056207eb22b79159c43160a8abe4e1f28a14600aac0a471efa22bf82b3a15400f5305a185a320b6e5f310b6f82d612b6823a2a92916ac0ce6033d0341808e084890937a229c24823d7a54862a397c1d0da7436a01c90201ecd720a88be4e02903e4982fb087e17bea96aa0e253dae7b9f05445f198f7d5201e8e46439221b440da806ec06d381c4809a484d15529049c476a81ff303d721e6129de0f475f0487b9857f05675f13ca64c548ca864033b019d43d4c2d190e9a02db9256c2dbe08e88544509b055003d4c2c42568c813c854948b6e45b7a339816ac067a0683011c10912126f4453849040f32bdc61ebd0ce60354015c9c3e47a982d2e969e151924a945b7c297c5272b3c20a8885b8432721710186e061c05bb82df87bb08c860336849e519cc067202a2214803d4c2a122f490fce07770a6e96a14ef78647c1b155430363a0d8a957655fd3a690fa33a690ed3041144b31fb787ffbde29d3487e087ff812840f00ba690f0b0a5f55430ee707cbae9a43e8410051ffe040e1ece8e8e9703a51e85b74e9a43face9a43ff4e9a43fd41df00fe2ba690fed05455d34827b83ca42c19dd54f6c90dd886ee436881b500da00e46038d0b71881ac12c1ed2c2cbc9ec41c912112b71a0e0487054368836b80da0071006efbda282a2a14940b34239e1c0e8705436a036b80e340ddf222705b942692134512ce55f2080287104713a1b441b5c06ec036b013456e1e134a44fa04d256e3374696e92a52831306fb0b44c7adc3514e9a47fb4e9a474bc55a55b8ce9a47ff41e1966c23bb31968bbdc9ec3a15110a8a8cd6033682a580f0c8eef42fa02cd877b88a46029201dc575bc3b7e0a8885455ea421540154e055619b0a403d147e0e464723a1b441b4c06f9037e8f53c0b70bd684318814500ee28c67031a8f47c7a4a3d0542e32188844e48c8f4b70941e823a2f06878743c3b433b01a200d520d5706b3036782a72bc5442b90f1d40b6a8b5602d7011f979208ce60362819190c420c4705078edf82a2213c413be076d43b728941183e892a0a888a3e1ea20f0c0777c193979febd0f464f8f1010a8889e602a2af47c7a4a3d2d4a0f219c90cea8ce6033b01b141b2c0c8f56fb0f0901dbe85210ee3054542dc2b9f844e40edf42e3214840c6a1dc61ade86ba4673019e019de141e43ab202a45e7835bd0d7086ba4673019d00cf00d060362033bc283c2e01046fa18e1117cf2820c9cbd091e0d0f0e80ca885ad386b05445e6c880a813cc3ce95e79016e179b2141e10153cf582dc2f1010c623ccf1e6c880a879d496c81e79050785cfc2221113905c68339219d559120ce6033b01a880d620d96431516c81e72233980ce422544a0f2272832721a401ace06c502daa19900ca88d96433b019d4283cadc60c9c8d6f435ca33980cec06b106b381a201b2c3c47378d064e464f8f32d0cbcf0d20b70bca54673019c81a1c0d6f06c381b24283c202a173f0b42c1dbebcb60647a363d5ad60cee031c234982d90860a08e885b8431081888784805c643b8a2efc2d902daa0e208f2a011be91650b6b2daa0baaaf28c2384359c0afc2dbe0a7204501e488514823a280a9179e06b8435ca1ae90ce80676033c01b100d100cef031c211f9283c8a6e44aa1426080085b8433901a041ade141e10150b9f8191c86c646c7a1b215ad606740677019e00d1c0d260343011c111be88c74210813352e52862202e8218b8200216e10c9c8b66032f032f80c8c86c543632363d0d908ce6033a033b80cf0067206b7833fc1aec0d260343050784054218f4238210502f64041502e9013350b8c85de02f0057c8327219510b5a05b55e23880a8191c86c54364233980cf0067203433c4186b7a1ae919cc06780683033bc283c88ba78343c3a1e1da19d80d10b83a0d72f0560d928d964673019d80d8a06b978292280433b01a200d6ab83e0a88878642fa028f878540b3677b90545452701490772a3b7e1ffe3c1d0fcd05b85e0e064e87ff8efb43a34151113cc156957153a690fd106350633ae0386b3a1ad519cc067606b7836384054323a0800847442a221014080c085e042f823b877da866d02bf0efc00e5cbbdd467ba19f10cfc8ce6033a033b80d920d2e035901ad816de873c50098e20055260e5f5cd00134909502373097a8b4e82a2228fc77d8151274d23a5a13cc088f467ba19f50cfc8ce6033b033b81ade06c906c708a010d6c202a16e70c8e9cd0088f82a223218776e3bd743963bb582a22eed50802854442dca1284094a04a603a603b9c0eec0ef7077f03c1c126e0eef5de08267c1dae842d1d62863883b6c1bb91bbc86d4036a8c205193c871a0392018653fbc186a77688afe1ddf049c74d3112474d30545428c01498148c0a4e029203b5d0ee2bb961dbf054547ff8e9a40e8c076403c003edc0fb83ac042ca81fb177248518029302918149c052403c921ef51eccbade02a222798085aca7675fe113c1896aae0c1c7c8e3f439021c850da20da6036a01b540dc20dee037e01c380e200e46037201be81c2e071506ff837781ffe07e65da903d9975963b6942a223ffc27b0857d1db581e4913cc042d1d27b21e82a2a13d5d63415111ffe079d42790e7d40f24b71f4f5324f6119ce86754677a15f40ce80676033c035580d5206ba1daa0db447a74151513ce8e020a88854547ff818b47672079d42790e7d40f24b71f5b5ea7a9927b089e70673a19d519de857d07a7219d00cec067806ab01aa40d74db460802847542a2a14d46fd8041142b50ec4876443b2604fb0283d0a1084b6045b01219119c0b2642c2b23782dca11a07614898e2229047542a2a16e5153e0aae1d8a812190918150342842159013ecadcf0b990475446701260593c16e5193c8c77031d01731196e860602b218e0823aa1515193ca15642a001504090c8cb742d4899cd5bbe5c66179c143f42a2215151ffe3ae707b3214900c5a09e602a2a3ffc73ea07e643ceacb510be40535038821b441c7c0e4e064b28759be9415151ffe09f71d658eb61148c0a4e03deaeb290a888a8f02a482a5c2968141e4faf054444f30eb0c080085445d652e9e0151e054905b3891a829681c44657b051d0a8905445d3c050fd2876eafa24e01346746e151274dc16e61ffe145e4897ba6a9d49815f9d5ec279995cccd9175723ab75d57943f82770eabdd3bc15151ffe115e1d5781e490a4c121e1d563aa082a2228f813ccb10a1ffe0710438921b440da80e3e03920c4b461f407ec43deaa1914b2415111ffe36bd1d3623d990da2051d07230b10938c684f00390ae8447a74ea205374854547ff815f4085a0792429301f9917dc121e3ea5054542aa07a990ce486754673019d81ace068806cb010b41ffe07e65b8c8d9590afa54e6085a50fe0a8a8fff03c9213d40f3ab71f66c90544422a81474238417b817cc17320dd80e3e742732d40fcd040142a2a16e50ce23a3642ad01578157c073a03ac01dd40f820f8607d703ebc0fb40fb607df03efc74a084ee027b027b81e5eb9f50f192cf374990544454b02a5dbf541515748c078c42fa81499d1d413c957c4e8e01f4c8b3602b6a381d0da8071a030d2151113cc39f503028f2f87d322cd9b00c17d07d3413c5c5a4e88517de0e8703b101df80f9207d907ef01fe4745685f40fcb3a29459b07e582a2ae88909dc04f604f701e7173ea1e462b501f966fc485f41cfd216740e800742075f01d801dec0f8e03eb03f7c1fce07f4741f04d25b9004d1836a837791c042358740c2aae42a2a13b809ec09ee079b2e7d478fc15110a8a85180293029180a480f1f47bb21ec113cc042d1bf7342182dca327973e6861e061f30228216b8b482a52d198200211d170d039af440702258112e044c023c811e811ec0e5603aa81d840ecc0806023b01d710b2a0afe1ce5815f873aa8d064342233980cec06c9035a848f4bde415110a8a88de451f028d80a3a074e475321d4513dc801a0a888545428c01498148c052403a723a990ea288de46832341d0d088ce6033a019d81a4e06c9067b034b80d3a067d06a3848f46f86042d04f3015f90454100108e885455cc7a217810be08f7023e039b81d0c0e8f039f216547336387e0e5d05444279013c01cbeb88e0e63042d02a222798088c8cf7433f2339819dc06c9035b048f40afc5ef272d2877a07c781f540fd285951cc227a990afc06724822213a82bf010010a888545509d2359d0d6a86b64673019d819dc06720342019f852c807ba45230e5a81e3c8a3e046fa11c108c2040844130577c224ce1f42a2ce595149e05455c3f2dd98200216e1725284a204a30251c0e5a074d077301df40f0405bd03bc2e551085a05455c3f0ed682a2ae5181dac852604f7015110b2a0afe10098aa4c0ed884f202bf0da0954bc1511147c0595023a215115bc489e6034821a450d248d264673019d00cec0cee068701b241a5c0d7f036101b381a8e06b50342848f411be9d34023825e5d0cfce1cc11ac392342ca016540f8cbd3e0800854542dc2e431156e055c02ae839d80eb207d803ee82dfc1f4eb88d078ba2cd80a4c09ee1c28215f416ac387c48af10b08200a11d50a8885455c73a13b809e404f004f30e3c071ec8431021902198120e0e5e439821cc92b140b36029304fa8c2542bf871e2389547570e21d556c3e79c4a415150e880ec603e503cdd0f4a8790459b01499715c15150b70b8ce43a203b180f940b7602df03f59166c0afe1c6c81e4113dc7cc60a888a3e19c88e34c46c8857e56ff05454523014901eeeb2a60f6305445c5821324147c38b31c5da3b3c1f3c0b36057f015157180855415c192f682a2acd6046c8b42102920f679c5a0b1090afa05455b42213d809e8c26609acd5260e920e7e54ef30fb823aa15157148890703a483979166c052604f702bf8404236970e6105455c4c23ab81f3c07c65c4383c5953bc0b3604f70e2410afa8d9215fc38941c4502cd8acf415151e4c8b3604f73556954f85b7d5644dd18805c151113cc0a3e59cf0545427b0d9c9c34c15110a8a8518029303c5913ccdfe608c4237a0dd89542544d052604f729e9832723ffc0d540d5e0360015e5216a8b1e422116e7821682bf8166c054555da23ab81e2c852604f701ce1c28c50942a2c11d50a8a8c9e42cc8bd3d149e0a570297039b80e700755075703b980f840f8f03e503e780cac383f5c21010b41e2c89ee057f016e56e5a1fcd1c0fa13491c7e87214a73036980daa06ea03820d6bd175e15c60a8a852602168f1682a2215150b72b81d45270e09509dc04f004f3013c80f428f1647972402d29cc06ec4376a19310da20da6063b81c401bce05cc4603012c84df4e0881e5cb78a6e3f0545427b02bf8ff7cd9292a847f060a8ab803078b2149813dc380d1c072e02446c686d103880dc910da80dcf06ff92279b8f8f2e82a22e02809e43cba6fe485801b252dcb43f9a06d10388127182a221324147c09e602a2ade2909ec37f91bf92160118d415110a8a8a46029203db91eaeb7ee653b18493095042d68e70d77550c06bd8547815253ebc22dc096aae8e0a888a8f02a4848f52968246a036624939ba0cde250b283795075b03adc0a8ab7b6428c01498149c052407e701f480e78078d43e237ce82dca327918ee063a2ba7054444f303bb80fc80f8707e301eb9085a303b4547815256bd4151109e2054443272297c6e9084a91ba48281d14ee09a7032a219750aa41f101f9e0fc71bd581cf40f1a85f502ca81f896f38140d53bb04c9039e815111f9c07d2077701f901f0e0fc6039e01654147c07e25bce010b5424c39190e4886d1036a038f80e2423f9625b054544f703ad81f9c0fc603e903bb80fc80f87039e0dd383c6cd5247974dd946efa8eb607e703f180afc07d2039e378086cb373687c383bb80fc8a6ea0a8ab773439c83abc0faa07d803ee81f781e2e89ee6e6b054547e783bb80fc80f8707e301cf01d6c0fce03c6a27b96a14151109e429e759df07e407c383bb80afc07d207e301cf01d6c0fce02168151113cc0544451f084d8089284484220821fc46f48ce6068305e70b00c151509dc04f603cc210b5aa4c50a82a2415110a3887620dd886ee436881b500e2049fa5b26100259d017320a88aa520873213491eae9ff3028e8297c53603dba247aa91a0fa40eee07c3ad4282a2213c809e00f2e480587a1837621bb91bbc86d1036a01b540e20071a0390a168837701c8021cc84d251bb05b987ff8da5d0afa37191b8aa2bf87f7c3ffc287e079442fb07fd87ff8dc3415fc07fc03c081fc5b85c2598098210461ffe0afe0fb9054442a2a3ffc6dd68556055782bf81d1c076503e601ff50f24a1e8472321c910da206d403760369c0e24238015290134909a28f4e47b327fcc14be07bd429d014642968a9921ffe36995b73a2bf83e6415151ffe36c742aa02cd86d90854547ff827b813ce0f4e50a9891a519ee8ce6035401aa81ade2c5355c1816540fd885b842b901588646e8adf422101734159c12e10af50afe0f25054547ff82bf81d1c076503c921498166c36bb109b34199b4f8da89529415111ffe113c02ca81fb1625a8e3e4390a1b440daa071006ef08e0054a404d24268a3d391ecc9ff3052f814740f7a853a0a5a08f3557c41bb11bbc86d16caf06d046d3a1b440da80e3e03921f9087ff82bf83fec15151ffe367203c301f840fec0e9703ca21ff50fa20ff603b503ff80bec09ee1b41a14600aac2bfe1b4130fb9b3e368082a222a599ac4aff80afc29e70b6faac58807a39190e4886d1036a01bb01b4e071211c00d3083d4c15151ffe143f1b1b01ff01d1c076503c081f300fb807f107f781e490a4c363f466b02abc43d08e46439221b440da806ec06d381c483d4885946cab139d65b72b832481054447ff8134909a2aa5211c007fcc1ecc87bd55148a6c47a7410050dd807020fc62134909a2857142b82389d106e084f228f0fff059b015f86832a13642ca81fb15702121e5755040142a2a16e5193c86711b08a1294094c094e03ba01df01dfe0784076ba27b80a4c099f437621bb91bbc86d1036a01b540dea0e46038d01c840c3486194603832dd199e06690e22819310edc859458a7040142a2a16e56b908e7703ad03e181f5e0fb607df82058081a05c803c6227b80a4cd7da193c856d43812381d0e0886d1036a01b541c8c071a03909fa8913da1c091c0c8e07438221c150da20da6036a01b541b5c06dc0370837580df80e460375037fc0e340dbf03908377c0c3290e64269212e56bae859c08438239d0a0c5aea193cb5ca065ba333c0cd2147c4326219290b3205040282814552a1e11a618ac0b360c9b054542dca32796b548bf702fe017f40e8a0ec703c8a185913dc0526038c21c650e3486d106d301b500da0070903770381c21ccb5ab09a5040142b8215c53f6c87fe0ac4498e0a8a85b9464f2d6290c3c0c3e03a501da0171e0f2744f701498440e8e3e471fa1c850da20da6036a81b400dd40dde03820134954a0358e42ca0ce2587dc15c10ae29fb6056384b9823aa15110a8a88d61ab321460152c356b1abd0d5d5120e0e5e44f7083941cfc85955aaf047542a2a12081d3c89ee397305455ab7227b809e80f160787abb21629cd5b10b288d920afcb4360a8a874203b003c7d13dcaab60a8ab55f43a101d801e3e89ee02932aad823aa15156ab08482074f227b80a4c72e6669c35545d95054542931fb182a2a1ce01e2c89ee02930111446c686d103680c3ed0b288cda08ea854442a2a3ffc099208d61a93a12140e700eae03ba03e181f2c07cc47cf81f450ce20a3e19d101f111eae85f4029202bf86a5e338661f7054542ca0b8b946c88e3e427a01b440e204e960802854442a2a16e51ffe34e6466b02a9c0aac0aaf19b08d3b40ff80e8e03b281f700fe20fef03fea28f8684221e843f323d991c8c8724436881b500e040e3e06d381c4865a834f742be82cd80c5a0c975678216540fd8adbf463b822dc0b98841142b2015a856fcc3ed08028fff02ca016540fd8856216dfa15b5116e8d860a8a867103f081fd81fec0ffe0afaafd982a223ffc692e078603f081fd81d2e07fd47fb03ff82bea33a203f421ed56992866c054781524247a8d96433b071a1179c34cc196a8aff8fbdc151509e833630f5305455a5ca13d00f528afe1a60a2f3857fcb14e0a889c684e39a19d80d20867d0673019c99aa4ba11179c10254e3421c410e248676036881b500cfa0d4706cb01c601c9c06f20392013500a88864e464f22bf844240cb746630195114cc054c429c815f855f0844850a9810f438c41ea60a8ab473428c01490148c34761a4322cd869068fff1a4003d990f640edf03d681ed00be8bce21ffe07e659d107ae87ff8d20068fa3d9a0a888a5f19cf32b999d103d790f54859514ef0a5910afca1921ffe07f159d107b0823aa1511193c8fff1a2fa16800b4407f1451f0ce881f8e87b042fa02cd80c5a2e2e471fa36981c2e0562161f0401423aa15111ffe3445440f81134113c089f03b2a1028147c33a2075ba1d490be80b36031688a795c5c8e3f46d301ba81c2e096f42b2058982a223ffc6714339d5a0101ff00f0207dc07f7828f80b2a07e643f62d089179c05f2196a271a10e2087124713219d80da206d4036a836580dd206f9071f01c900df0123d1a1083d990c5aced20afcd08213eecae60b70856216ce8d065682605c642e6b2378224211250882087f021b021b880d433dd0cfa8ce6033b019c80d5006aa0349071a10ae4040042dc25571176e05da0255057a02bd415110b728c9e59f88cf3517ee05fc051f0ce880fca87b242fa0b8b90e4086d4038d02bf830b4100508ea854442dca32790b940b96030f030f8187e074a064b228f80b2a33a2071f238fd1f9e87ed43da21b441b4c05f4036801b840e1c0e1719e7a22dc116c04114243215a8119c2c9a0b12856545e905b959d9a17d017ac0bdf0777857d41f4c059519d1017310fc487ae438821c491c4c862d036881b500daa06e9037c838f80e4806f819cc8c9682a22ceb1147c33a20777a3b7d6040b8ba674a054447d301cf4147c33a2196c87ae8afa8bd3d66ba854444fb8297c61f284a965a10544451f0c3ed4614ce1a0a8a8c9e431e818e813ec0cb745370982510741a411a4c8ce60677019c81a1c06855adb0594671129de670f057e66d10b3659eb054447ff819b0151e05491512048f529681c440364a1b291b2e8ce6033a033b819fc0d06034681a581afc21d5434c81a5408e088df59820269c402c201b05ff960994f385b7c553e2aca0a890fff0fcd0544454b335b82a2a3ffc0f0286710f0d0afe45fb0afe40270544454781525994c15110cd80a8f02a49f7b99a8a15180a78cd360a88b31f4299334282bf29e78200211d1668686904348a33980ce80d0e06970891023f4cc5ce39cccf919cc0690199a9c738200211d11a1c0698023f21100088c8436026c140f8200216e10d2c32ed425e025dc132c1be7420421738086c1bd0088d123d4e22052d00d9286ca4e4c233980ce80696034cb30482a221531388814b40351271cd19cc069865f70400423a216e1660c0408443f025dc088c8997443702558135e047e4df3a343d0bb4067437cb04aa021b22a48200216e165e284bc04bb8265837ce840842e720028200215110a98b2f152350841912ee09c70204210d82234100158ea8997443f13049974a265d10fc0956599b040042a2216e10d2006a20e39a265d0a9889560255014c837ce840842ed1be4838803918fc84c1751c8c86d1071f2e2e82bea9e782dca17b40be417320be83bbe0a888a8f091ea71100d928d9646cba5d04133c8ce6033b033b837ce8696034e034dc0d2a16224fc084f984cf2133908908957559f054542dc219391ffe329d461b018701e0e0f9e07df03f9c0ff20ff759518ca940ffc867107e722cd97a7c7fc54b242cb82e465e92179c0fce42fa01ff9165c1723191d05b947ff8b9f861f207fc074701d940f0207cc03ee01fc41fde07fd43f32c3ed0b28059602ca81fb162fa857d190f22f380bda05f202b6017310e2087114389238991c4e86d106d301b500daa0dae06d7838f81c9c06fd06e301c900df006d610f4013e8620686904348a1a491a4cb1100673019d00cec0cee03cea34d80d92069d035a81a1464aa8c9e592c032dd0c540c0f46db0cc6191308f913ebc100508ea854442a2a1939193c8fff03dea13e4148c063d11f8032590a2a862103150117408d008cf065ba11b50822848646630114008720654420e214c4095014060b72b22d1896a87a11c8c8724436881b500e0407122b1705b9471f21c850da206d5038801c10ac5c15110c9c85460298014c40ca886c94922ae4d82a2a16e51ffe2d9d0b268ba7c0ac40f4e58fa0c7c90aa0055610f4239191c8e87244368836980da80714037e837bc0e2404fa18ff8c6fc0f7a863d028a2325d098c4fe60b7085b947ff812a0095804a902e321e750bb205cc462bb1a4871f257198df4100108ea854542dc232791ffe312d42aa81538148c07bd56c909b49637e84ac02548255c0b8c840845db817680ce495ba4673016a80b642e3c467b834181afc06cd10ba21970089086000487011484316843d0236a188408ba0649431d032dd1c8e872646d3036b80dcc0dc72c9d31885ee105b842dca3ffc1c7c8e3f4368836980dc20dee037e01c401c2e0715027d0c6540b9885cd062b81719634607bd56c9055712e8204a803cea30382ec4100508ea85454523018f414fe1744428aa1314119e04114243211680b502c5a0a8a85b847ff8176418ee05c642560c6205ee007bd4523029fc098c5d120a8885460298014c442fcae7d445382d392cc406b14abc214098958c5cd43d08e46439221b440da8070206d381c48e99cc5b51c7c8721436881b540da07d520a8a8fff1896a29180f7ab161436821b590da20dae03810389c9ec43ffc0afc2d9d0b268b6485d3e0562136923d3962a88710436881c082b8cc5411c8c86d103811d3382dca3279627a05cc42ec815a418ee1be742b6a19250958070243150265d0da20cb7425d01c580c1c4192080085b8464f2173418ae05c64324a55710bb40bb7031d0255c196e8408432e0b8f0add442912ba2a9220b728bce02f6817c80b9887104388a1c491c4c86d106d301b500daa0e3e037e81c900df021e8027d0c40d0d2086924673019d80ce40d0e033eb10682a2215151ffe0a5f02548bdc00f7a94a04523018f50ebc10010afc164d51a5054547ff89b48099c87bd425d0291847e08bfa0afcb3c2292c327a0a8ab05a455782a780aa804f4027b0c3790afa0615057f01f941f4c07e847e383f3c0f88073d077783adc1e8e8798548cab3d128f205940a4607b98200a16e560e0b08018660c2f50abc0abe03f0a3cbd1e8caf234a3c816500b2a07b842b6ab96c3ea411d10a888bce02fa01ea51e7e9c73535f8297c09521c684e22219d80a7806885add05b9464f2c2c4613c85fc07fb21e710f4c9479182e216500b2a8b820b728c9e430f030f80c4005c907ff23cf90f50864a4a3c8c1711c7c8f7e42ca81b440fda8dd6037e23ea984d8aff860b83cfe6130305c1629879582ca01654611687a1479721f1928f20f6e431e819311c7c86d1038813c795da21fa90f488f36497b251e40e088f76436a818f40e421932080285b942530253c0f0c876d43b7217d028f2305c43b8a16500b2a1434028a25b2832641f941f4c0eef03f423f1c1f9e07c4039e83adc1e8e87984a3c81ee560b88594182f22f380afcb6162918057e5233173e0f622f9882a2ac0ed0e700eae03ba03e181f2c0f9f03e8a19c40f8885f4057f015110a8a8b3611b221588148c0f6e581e0c0f80f8c95d00c2503cb914be04a95ee1059502bf28578301154382a2a16e5193cb02c45fb817f01fec867103f2a17d0185c871a436a0381c166c4bda0a8a85b9464f2c07d0c3c0c3e07ff219c41f9e85f4059b0192525f81c8608ea8545464f2bf790b4005a205a301d080ec0077c07d781fd90ce20fc742fa02bf86012173e0f620be601e6c8b3631c5040142a2a16500b2a07ea51b2215545fe60562097b238191c0e8da6036a01b600e120e17038d015d10b10984a0417a1fe82dca76180c34861957f18b9390e048e064368836980e1c0e1711ad017310bc40c77279f07104713a1b441b5c06d63c6d054557eba19c40f0c07e103f42b72d742416e55f4e8bce17dc217d00be00bd703c301f841d2e05cc438821c490da206d40384038380e480afe02b1032790afc0ae60b268b6145d3e0f3f43d4a181437b2a36f15cf054547d301cf41dde07e8475b88fe50e2486d403920b5510b2a07e2535321544148c26e50f73040142dcaba1d5eae84a5025302538129e0eef57c785cf83d882f9803b6a672d59fc15110b708a5f025485d044544af7004cf2bb40df3c16500b2a077942a2a2bf85f04076d4c2521c6521228da602a88379ca55415110a8a8c9e452f812a45ee007714a1a029182122064c430d238f9180e06d1037e039185cb032de08e8854453eba9e3814ec047e42290bd6c132e86904348a1a491a4c8ce6033a019d819dc0d36034e8351c0d0a59b6142e050e028025998236c100508eaaf3f440f010c45e9c8594039ea2bf95da486c82e7c073d57a4a15f5678415f850ae2a2b473f22d1c42861837039aa1cc15e6a9b4a0802af2a420803add5e6e8594097d22bf95d5c2bf80afcbcca08e8854456b105b882a2aa15c2ee6075d518608395148c2a4d1d4f040142dcabbcd0abc0abe02b0020597904151114be04a95e11054447d322bf85dee0f2f452f812a45e10859402ca815b50fa8870247032381d0da20da6036a036dc1c2e071a0a74a18650c54a87a0b70a1b20b9f07b102e8a22a24bc2a2679173c2cf94693a1a5119cc06760683019d43e088c623094871a436a0381d13dcbb305da42d57423a215110a8a859402ca81e610fc48a5f02548bb6d0afa288d4723259340da22e9f071f0981d148c2d7a55d807b982dca850c0f72947907a3a15f8511a9ca445c716b2857f0bb216abc2e784630acf9433b069497608bb1d0afc2cf042ca2bb482bf0a2351c8c86d1038c0181430d415150b7085b942be8b3d10b28059602ca82bf80fc4a88d472321c910da206d4038a01c601c7c07120852229180f7286050b268ba7c5b240c2e56ce83d1d0c1805cc42e68159818aeba0608008474422104b8008908cf7433e219f50cfc8ce6033a019d819dc0672069b01a740d0806a4035b0102127a6895702d7059b423f41e180fc207e8457f0aff80afcb7ce0bb085c64254155c85972df48200211d10a88864e42a3014c05c3205b646b3a1ad519cc06760339034381a3c069803550361c0d920d9f034201a4808fc86544b3d81021114e09570236a5570132e88be0493850c04bfc18f40e08939d0c990544464f242440c32860d033481db90a280771429d27d782c013d88200211d10d948d964366219d00cec06780346019d40d14047e445f011b5284288a70443040882a2219390b5c05ad170ca53340ca88452029801b2519cc0d06034801a713d6c15150c5a05240c9b14e60805aa84ca434a5910c6c18de400b0676033a9ea685b72359d19cc6d2250c817730b430b46454569d34095b0b6e823a219390b5c495a3d4c8672433aa33980cec0d670344036580afc54e63b0c0619430d230180c08afc6085ab7c20b70864e4633018d00ca886220b8d2d75501521ae50d748676033c01a2019deb5b60a8895f85bad2de81e2f05b85109864e90d92d6c82a22279858deb0020800847442a22225c0ecc07694238227996d5415110e720eaf0ab7010b413ccb39e0a88842d04f30997826f292e874301d840f2087fa45972dd5839b01e29085ab6b613ccb1be085a054444f32c0482dca2f7817ce173208d0b67a0c9c8b6f48860b6e82f8018500c220c2605eb9bd98807a39190e4886d1036a01bb00e247fe60b72a1e84316839190e4886d1036a01be41c7c0def0389028590a1089f6431e8325d174c05ed0b99054443c52279909a434190d0a86864d02a339819dc067806b7834980d90202a5a190b2e5809064043cb040046b7a1ae50d748ce6033b019e019ee068806778a978224415110d208691434928f9019cc0674033b071110d6406b50298014c5259c11d10a888a5f0e34212a40cec099e4abaa19f40d1023d6388905454523014900f72a7d70f5d2d0b51058b5381ade8c8f467301a416a9c870c23f416554e1c80a96a7411d10d8a86c84673019e00ce40d0e03430b55846fc297c2e8a04a9115121719132e8a76050b89e38173c218008fd057e59df08be114d847e82bf25a182dc22679099c85d111232ceb82dc219392e4621b206472323d0c4a0c4702e322efc0c64170d0ca9054442a2ab4c50a30052602910291c0fd087b943d7219b40afc21360bb98b465526c317c12ce176208e8857e08af084d85a1e177315c2aa81d5a322a4a45b722dbd19cc067a06830181408e084890937a229c0f5c84b0090906248c2d410010d6886b5494805a780ce806761519033fc0d08a7820a88854a0b6faa8e967584ce82dc2193944160c8f4647218d018cc05c64311019510d928d964366233980cec06780683019d54e2416e1173e201b5467899782cc07e282beacf2857f0fa6967822bf877745b7d5c2c5b7c553eadbe1ade953e0d7305b84647aa32064741310873410010b70855a055b015740b8a0e7603ac81dd80f8407d503eb01f600fb207dd03ef0201c0b780b7f02a2ab3040fc08671083101f490be8b3220a888cf7035106f4555f8111a166c0545562981e893b0c04f40e2e2ba982a2219b459360474432723ffc0afc18b14b430aa7c56e8aafe02382237d0cec090f08a721a000d7a0456468721a250d14aa324673033b80cf005ad033d01a581ace069503660195116de91840623817a8647cb1e45930844138f70474423f2343919cc0d675915064e4647a3239188c55ea117e1d3442d60341922022c7e0afc5a260b70864e4339219d519de8ce6033b019e00d8a0d96035d080a8191e8c8e431203119101c22980b4a047050b5058484cba1399135e09ae123504468597ac5c8200211d10a88840502030217810be0e86074783a590e5c866d02168111919ee867d4673019d81adeab3258a42c4a475781f000fb007dd078ba1e89085a057e4cd7040042dc225180ee40ed642168576d0afca8165882076903fd01ff80fa007944216815f82f38ae160a88866d161e21e29085a84d25872874e4216ac028200a11d5193c8562160124bd90e048e064368836980da006e106eb037b80df80706038701c400e2c0e46039401b600dd406fa03848385c1c6e0ae609b802b9d0aea85a805a7810f10830082f0243232dd124c1c710663027d8141c15720216815111e1e8790078721e253d4c93975361057e0b6f8aa7d5b9c15f83fa616df154faad282a2a16502ae0156f0ab7057e057de2bf00acf213b8155e09ee15f715ef95f68c9e859707d1859707f68afaabec83069d7795f402cb80fa207f63aad0400423a215150b7084f4027b044902bdc8b2e03d4a1da40ff407fe03e8010b40afc044215bf0854c25c00448467ba19f10cfa867e4673019d00cec0cee06a7834580d1c0692035e871a10d4806b609e9a16c80b5a05ae09cb811f910dc09174228811485740840845db85a0d12ee801225ec8545506d215515c1c29d84f1c047e4229021b8b31cae98eab4ae34200c707d0c32860d5483054542aa0ae0497b45a40482c862d543504004204216e110fc09770224233dd0cfa8ce6033b01aa01ade069202b90265d099c8b9f02e321768821c15c10ae2856a24a32a63152a0abf856e8867656e3115e154faaa083812550897741c092a844dea56f815160ffc29e71e7f04f4027b016e10c9c85f802fc82fd9530c2cdc97b41a208a0415110a40aa820a888a3f519d2b6c47cf0ab103e24ad6915fc0fce109b062c508908400443f811040810953410a02209816dc8d0f45ab019d00d0460aa56968c3607e7a84d83162aaf80224210d01e7c887f0220854d055702dbe1c0ca155161f040142dcaacf1094a094e078383bbd426c18b1557c010d00eda860504dfa5eb4c25410050b72ab3042af03ebc1f7c21360c58aabe008680f2f43029a7d95848ac581f9c2b24109b062c50890aaf8021a021fc08822afb0f310401423aa10c410ce213602242abe010fe04410398254d00c0a0b6f45a3aaa38200a11d50a88aaf74218821980e92213615502147455f00e674fed8730823aa32790b400b4607f3884d83162aaf8021a03cd90c0aaa8e0d8a91431b1d04d90a9915340302885285b7ca9982004151155beaaed47630aa810a3a0a36028c01ec5400c3dde0a88aac947678aa81426c05180290011210ed4887f0220883942a6817bc0ebb054455670ab4455408518051f06f2141ca078e509b02d580890969116dd1bc855410544556507908210040882a22ab2879341a481b1ca33a147caa8209922ab71562a14615504aa750800a1360c58a11210868087f0220810212a68043605b7a3cb9168e60e20b70864e461b8187016ee0b7e15550aab00ffc8afe059b2364893ca450c93e415150a300526052381ff91ece97230c8d061a4a918576829d23cd8b43160186832450c342410010b70aa8e42510251c1ddcaa7c03b622bf84026184a438c21c690da206d4295b21360200211210892887f02208102146f495340bdf2209819cc0b6e4687a341816ac067403411171823a284d831628448443705e7508e8864e468721a2954648ce6033c012580d2c0d67036602dbd0b5a065449cb832f84db4112152361126479a91a61ade96dd0d730f37552e87a58981854490a015e882a22854c48d28cf7433e233980ce81bd84697130383482450c3494134939b813460a88851d051b22018f822341919cc0d0e03649539864f2166083e41a200d6a0d9642b9067548082166864f21c410e2486d1036a01c600e4810300c350d064342233980cec06c9035a848f4bd3434390d148ce6033c0359c0d98123d16dd0b6f4bb9a30c82a221474146c1eaa0dd8924b0ddd16a90a8906c94366233980cf0068a2ecf0c9e4387039182abe32de1c7e939b142d0ce6033b034380d92a31e107c237a2a841bb20d8a8d8e4364233980cec0678068701ad40d0c29f348b4a9f582a2213c83cc4100108e8869043492349919cc06760677034380d6a0685109d0a7cd53ea8470444b916982a22a7c45b74151116dea13a033681da4b5c416e1191c86464bd202e7831442cd815fc7ec60a888cd7033602a3c0a920a9612351fdc8be105eb02044a73c2a2415111ddc07d2039e03e1c1f9c07e407e303ad8126e295342ca0166053821f8a151e0549054b02a5c247a94b40364a1b3119cc0678068301a2811bea89208e129b3436821b440dd8071813000a6e52a807a9a22bc299314b58a5500f30900b1e8f298902bf29af852fa223829d14b494d327a990ce486754673019d81ace068806cb283c82a22151522bc286414b201ee553180798427905b7c53262469022423d1d087a10354260029fc2e901c6219ee867e4673033b81a1c06c9035b215c881121c690da852b20800854442be884d82a801ea608af0a55050c80f4751c021bb10dda86ee4368836980da806f5072781c6852d6079854b0a10f40890888e42a50237d08e084615235054442790100122bc0449422425b7d48dc1511146c046211bf0545464f2a564527005b94617213b5180c55f20a8a8c9e42a682a184702563a3184151222782364484c215f40e4286d506ef0a52852681f8a0a888595149b884d829cc04d24268a7fe4470007984ff981eb91e8e87b9452f814743182853a3d4f291c470305444279053983cc45f1021488721436a8377829cca4b6116c124a09a484d14ffc88e003fe614ef02a223bb80fa4079847a3a1eb90f72853a028c8297c3d4e91ba0a70557a086c57a2104c102208e8847542a221515193c84c9146322ab8153c0554027a013d81e8e879850a9891a519ee867d433f233980cec0cee068701a600d540d8703648367c449806b6091e81fa151ba865c0533032dd48d4853c029d011f90f72890e02d3031d80b6c8b6f42d5016500c988e3e436881b840dca070e0394012190cd48c1705ab08e983f1411d10a88864e432a214f448d48532023f25b980880143043c92140081104bd04bb8a7e84e309a782dc280a82c16a2804647213390ba2879a0d6a54e60a88864e544681fa12db0066d0bb98a24119cc06810687035bc0d92202a05830a2a51a0e86844343219d00cec067803590351c0d6a06c805b7a3239447e323e080088df42382a24851400408420a0a26543ea582e08008474422f0108408fc84ce4244950b8200211d1080404140463a582d092886060800a87408e921d54bb3a63850154100108e8854442a2a3218509007b945230a125162e0595142b8a1c9151e0549091ea52d00d9286cc4673019e01a0c068a046fa11c13a681c7c08fd0400423a25dcc50c808df4238280283a6804610204211440828047e516ba85f868321a1119cc06760687215e86872343d19cc067403480347c132e955c12ff0400518505dcc509c8ce606830237d08e0846145ff0d0e036485c710d08867642bb26a60fc5283b03f12165408c408df468321a1119cc0676068701b240d6a123d42b90400423a215110a8a864e464f29aa10a9c0551029201eb94f4c27d742a4814c00a620a5f03cc2a01519cc0672068701b241b3e16e6023f21951117c0cc6065ba1810502686b5433b01a100d24046d4453827f8294210220b6c8b6e45a3816500c5406624727a36980e320e3f0617219250c100631199d040042dc234180d20069c06b389b494fea046d4230022f8299a040844ab8265d2ca06f460800864e464f2229c13fc04fd04cba1660097a04084673a19d52ee694cd433a019d808d80d3f06cb014450ca88631066302d78196e85b6431501810168e26700c93040042a229005388814b413e0a33981a0c069c035109eb50a9888a7091ea10210d9484bd033a0265d2d8c8d3f027f20268200215111a7c06c9091e88a890a988d4646a3a19d00cec069d034209eb5114e046c0204212f4132e84fe143f04004236a11800810895704cba1434280411d10a88864e42a302a3c14ee0a76029d03d1d4e58278e023f211484f2004704bb3a1a1119cc0676036481ad4206c19520b2805964eeb040042dc234391a1e86884673019d00cec0d06034801a701a7e0675069b89b492c4c1be74de8a1770176c095702042118008da84fe0a250475464f2243808a4048653b409d7d0e2087114368836981c9c07294ec30c9e438c21c650da20da603940393c2ce61476196f05b842dca1939193ca73f4673035bc0d920654432e01698196e863a030682d7c185c866a45ff01ca10da20e3e0324a5afc0c4205cc4330217641b3c85c6433b012b00d3c281e0b728c9e468301a400d3806c10236a14380a1809974b63258880a0484a902ec831390f3085cc432e184c8200211d10dc286e246e321b441b4c06d4038c038f80e5207121380011f908a405981387a1b251b2c8ce6033b034180d3806a2033a834dc08da966d42301ec58327232790ca8865c02d3032dd0c74060d0324a30b925a6062105ff016d92920862e0b72864e464f234390d10868a4673019d80cf00d06034801a700cea0d37036607c114da49626032a2165037ce865c02ec832dd0b98863a062b864985e708fe50c9007104368839384da48690467301b24247a057e11f2015114798240143cc214c00a629b360b70899e426727b2509588f8a0c9c8c9e434821a4919cc0676036485b980d6a065442db23318168e1514196f047442a2219390a7409760a3c89005099c8530029881a4119cc0d0e069381a601a7c06c9023f226980ca888be04e72331c51341511147c05454b64098190a72054d054f898d447f2260102bf09a5d1bfe86d4039001660855416e14cdc85cd133e03d1d0b3024120855238f90da206f0026a8630519ee867d5235233980cec0d27034c035bc0d2405c6532fa5571097805da44ef047542a2a32790a840a860243232dd0c02062902cc016a4215486624acc0e3f82dca17310bb299aa426c63060b3010aa471f238fd0da20da606f701ca00dd406fa0727a65482a2a3279133c84ce4e39812a012ec079843dca26f90a825636080085b8532203d1d31828cf7433ea33980cec067206b781a480b8ca27542dc22e7d31fc151514fe23c903dca27d930741515193c98c1433ea19d80d24099744bb051d837921ee60e2087114389238990da20da6036a01b540dd206f9037f038f81c9c072906e301be00afc17c445e702f7c0b3023f003dca27d84c1c84d611e483d1d12ec04ce434821a4919cc06760a10219f410fc044011bd044983cc290300f5c862d02842283d116e25be281a42924bfe8dc6436a01c4847f2059827c3057d209125a045e702f7c17ac23f9438821c450e248e264368836980da806d50374837980dfc0e3e072701b681bae06f6037e81ca40de406f80892010b40b30054442a2a28f84bba0559452f246582a2a2a982eb6057e11f4811d5193c87ae427d096f10c240c270a3b032dd0c74066a424c01219121c048d0b9b826790d2086914349233980ce8067603390343819ec067d10a0126f92d6096b908ea8c9e4a3b032dd0c74060d0deca19a90c0a0498026a0529ca5143d1d48348f4e0a888546052f814c00f30a17e43028104812ae04b80c5195758b4318d982a221515160c0598089e04244281a10a451b2290481c7c8e3f4390215f40da20da6036a01b640dca0dd6037801bd41bdc06fc038301c380e5006ea037d01c240e2a0e4f06ff894680f5c84fa028e04490085a255402aca95ad09c42381061728db817fc07984baf212a414be043d0aff8448823a211d50a88864e47a3a13544900252103cc2630519eea46a4673014c00a620d0e0364811f90ca88926066301219091a8fe20a8a8a5e0553010010802847542a2a16e5193c842d129728ef814de053807a3a135449000486465ba8f4d388814b405af818e824cc066a42e6218402a0e05cd0df3a55710950095702ec226fd08108419389f0798426a09485490c05b94e22051a5488c9741025d06f9d13ae85cd204d0f475240051e428d287b9425d018f4b6bc18b42bea0544449b810b40a888545526fa2a3c4a1e8aa6492f054542dca32790ab2a504510909348196e84d51261893102e64100508e8847542a221939193c8798527003d1d42a6053a029e814f048d287b9467ba19f90c7a0ce60677034380d9206b6023f21951121c05a6032e012190b6c8cb7449784b4d29d88a2e4427948e926c85b982a2a16e549648aa612672934849ae15b30b99060c11b4a7079116e04c62ad10c9e5109032dd0c1a8dba0b728c9e47a3a13544984079852618173144240cb7460ba36e860318d882a22854c48d28cf7433e219f948d48ce6033a033b80a920a66029901ac80d6c16e62b79047542a2a16e5193c855951db08eb114bc0536029a829b81e8e9c440a5a012190f308cb74e39a2d7c0c740c1702e628e980b9a09f60df3a7158aae411d50a888545464f29219476c0536053708eb11e8e8486465ba14e816be063a060b88e983dcc1eb909f4248051df0135015fe8e8608e8847542a223d1d4834853a029e0176418ee07b94b6ba1455097408cf0b632121919cc090e299d14b41235091a447003d1e47fe1512080084494224210d9015c1511179c05f50a1fa2f5847f28a3e038821c450e248e264368836980da806d5037f038f81c9c0dd7037e81ca41b8c0724037c08fa40f5ca44012232277c09e224021e8f23d30e2203d1d133ca3be0254879882a222a38151e047442a2219390f5c84fa120d21388477c07984254871a1133c8676034821a451a4c8688034a034bc1a8e0d960673019d019dc09a7069b01a740d0a21544b36811f914ec053e0a502197432a415111e8ea3ea029d07b982dca19350c98862c20c70de646f3a1b441b4c0e46071f90aa82002151114be04a90e22052d0479a15630204210d8224c8ef83cc4711029687b2619ee867e4673033b80d9206a428bf11490b730c9e471f238fd0da20da607230379c283632de0a8a8c9e42a0818f4196e862a192d063d447d0c9e4316832590c742212196f0544453b23de8677a12f80cf006ba0b8d06904349233980cec067d02242112510fe8dea10dc0448424a847e8200252d03888099e42672255d00a452e42a24151114be1c44389d047542a2a3279477c854d054301508196e8486431501810983c11d50a8a8c9e42aca29bc0a7004864b398cb782a2a32790c5a23af02aca8eb114dc557a08ea854542a695f4823aa1515193c8559429b029b8b96c1005119e0b274b93a1094853c10050a8a85b9464f28e3d0c20150711c0a18300c1a05cc465ba159814dc0b4f02ec256f5083025ba0a8a85b9464f230b90c040c0702e6232dd18ee0a86033525d79294e0b5f088915bb0b73040142dca134509a484c20260923f8200211d10ce40d0e3fbb064d43262179093ac193916de8b6e42d210af85a7955e83028c2e82a2a19390cb805382b2f05454bb225dad0a9a0a7f2bd9231446c10dce037f122782b5041191af08cd8ef843279196c0caf11ab8fc782dca2e9c0ba8530a0802854542dca76180c329e8c436881c081c7c1f8c42b8a15c10c9a864c4388a38990aca05e20316836980daa0411437e838bc0e3c06f80427821380ad40c1e4321213e814fe289e08ea8c9e4296014b40cb0040142dca1f11462c1d24430ca1c410e2286d106d301c081c7c06fd038f015c50ae0864c42b2817880822856a042782139186c18140870636e1a6e069e29351cb04ebb07c4836821b590da20dae038c038f81c4e4fe2144e190a1acea2270d6b0544454781524247a94b40364a1b3119cc0678068301a28b8e4229c204418f428a410050b72855e055f01eb50ada862d038224e74326c15150b728c9e430f01880171e07b4517321935453c8535071fa25bd1b4c1baa0b728c9e430f01ed13770939c0c9b05b9464f22fdc1fae87bc430b218f40e34a17f0c990474515088ac045968ce606870345c08fc87e2445f816b0110e24ba08008544468301a800d440d6710e2a237d0a988402115fa74d03f1411d108fc8d0f433a01a08118ea2b442a224e5d14cc0b574475064e429a232fc16ac16d60800847442a2214f008fc8d0e4673033dc0d2021c5420a02098132e84e5088d222b0a89054444bb014e914c418b40c9a939c0a130400423825d2846fc10010a88a28b4673033f81a0c06900351011c1132e854c44ff0105022b411d11a1c0d36069f011f9117c141a427c25cf8442084fc132f06b906c7080a8647c369d2d545bc2080285b942af02af856f42739135c269a133c84ce4256a014913421b151b1e86c84673033b80cf00672069301a190e9c15150b708c8f4647218840ba20625031882679340a0edf50fa811c111be87714228011740a421a070a1315790df305b84327235bc0d92880e0a8a8aa70807a62844df41ae4405471a20a8a85500807a57544ebc35bd19cc703210dc0446443f01390402c10220cbc862a08028514428aa10984c7c11d1387c047e42daa34390d108ce6033b034180d62067510050b4e823a211c12d2e85ae0a9894b403512351d19cc0676068701a10b8e4151113bc88420b70864e42dd018c80ca89c7a4364a36590d988ce6033b019e01a0c06752d3f0c47440905454603a1d982a2214e90fe4151514dc0c560a1106c85104219e0343474d0e44415150ce205f50c950625032a218c82e343df924581ed2106e12e608ea891e0879054c4a5a0351d260c7c120b7285ec02f885cc832721a411a4c8ce6067701b241b1e0c8f46472319c0c6a065443111c1582a2a873864f42efc2e342638517411d11a1c0d170497047e8f6221548697234bd0ce80676036303618e3a429b8c284297c2a64188464b4303cc28434180d2004ce50c1899e862f83038096c176219be066e196f0d06034801b14438a847044cf227fc647c33f81a0c578208e8864e4e34271cd43528676034821a4529408d2f0673019d00cba04dd469b01a74121e5c921ade86b9435d233980cec0678068301a2019de5c7208e885444327271a139300676032a21a201a8e053d386d047442a2219391ffe05b5424a011f9114c045202440243c189e054c426d019980c005b8a08e884704b8e05a5cbcf449902a2411d10a88864e432a22d390cca09160a99206b08010bbf099d150a16dd045242d906d40e410400423a285d119cc067206870102108fc887f02d7138a823a219e819ee126f4224219d5088206762d811fcf08e10489169d10ac1a0f067419cf064d4fe7064c8339219d519cc067606b38365816dea13c16dd06c9035a82dbd16dc8474432722d5c0b58458222565e361b4c385e09525b2608e88672433aa33980cec0cf7034401125228c11220c349bcf05a381c6515cc0da60384857682a2a1660148c77c208e884494224210d4bcec11d12168193a08e8864e42cf02cf82da433dd2a34624208e885444327211f4149e05280294814a814ac0e6f03aa01d580ee407c007c701f200f9207cd03e7023bc0ca20ca6051f015150b70a0d5506f81f410ce220eb427a013d80f4087965083a19c919ce8ce6033a01a400d2c0699100d86f9d0bb880720afc83da080085b84351235191a8e8ce6033a019d80d300d2e034908058403604084df3a25dd00e4100141de0408500b210d81a5c903b08930977043f011212a12139a1f0e8afe106d083990b284bda3e3672e60b3220d94723272910da20c77225505444336880a90a9894991adf15aa0e0505990fef842a92864707e0a88854542dc2819c40ec07d0433883e1d15fc2096105ea19c919de8ce6033c01a400d4406ba0267215310b8c84bc03d0213d0fbdc1511414820a504cf2133941688d6f467301a89041c10010b7085b942e32710c0bb2097e03cb210210c0a184a44ab8805d0e308ac62d8f20860a89040042a2a13d009ec07a043cb271a10cec0d2f034d0805808108977043f04e682bf080ec411286724673019e819ee0690034b02679403604ad0437844982a228208133c8692433b0351c3ef61532080085454256012b412ac0f56420421e590a6a041d030286ed0c25415110cda054c43512351d19cc067606b781a481b1c20292c1708df423821084082810220b28205c02a2a2cb80b2a059603e823e1d0ce22057057f1df082a2a13d84076879645b39c8c82a2a16e1148c052403db23d593e001ec9434821a4519cc0674069f035bc1b0e069d0361081010b7404ac06370140108d814460b7085c64627012f8404a140a08008545427a013d80f4087964e34271cd0cec0690433e834bc19cc0448500b019c810fc1022280416e20b709bf942e88c8f8f8305b882360a1f82a2215312bba2dbe3fbe1cb0030ca40892a3853e20bb4273a0b70895604cf217384db46f147ab412a8086c136a12ee10220da08da7436b21b440da80dae038c01c901c4e412208008470446fa115092245be1000c1188288c579112ac265e086c13763d3a10ef4368839182090871a436a01bb821cc9cdc09a504014563012d03f642b7a080294380b731ed04a4c0d068c25210050b728718438d21b440da806d003880381c0ae28570456302b1c0b988ad608231faf193d0c0720af17c308111fd5089305454c25218140a6a0719493904e0821b021b8b0f4100108e8844c0c6e874e8b3305028fdd05b982dca1b410dac9c1c4368836b80e300e3e0713818650c9a9fb80c9905b94326a19313f268e07436a01c680c32861a42f0968a84578a0e8200a439909a4896604278411864f27e8d0e208712436881b500e300e3e0392018650c34864d43262198482bc16e53f1886d1072307e610e408721436a01b540e34070421c9064d43262420c3f2694a80c3305b942b8a7e142b8416e5193c864d4fc1864c82dca1c081c7c057142b8219350c9885d605e385cc831603158849416e1095214790de8a269c0b9c5b260a8a8fff058307d381fee0746074701d900eca078007cb81f301f6e07f107f701ff5247a94b4059b01b250d988ce6033c034180d141ea60faf214902e383d9a243c0fff0b8e03d990c5a064d471f21c850da206d5038801c10e99c7a910da2071009771d338f97a1ce41cec0eaf03ac81f000f8407d603ec01f740fc0923d459b01b250d988ce6033c034180d141f31078ba10b408e885454eeca29180a480f6f4f6887ac82a2a1498eecc11d10a8a864e4f762293c0a540736073781d500eac077207c701f200f9a07d0459b07bc03be0852603c5215150b708a46029201ed91eac9f000f82234191a0e86854673019d019dc0d3e06b781a741a4c16220f64a1719176c05dc0a21040042382237d114e5d260b7086724673a33bd19cc0674033c01a400d380d3f035d058880b8c84be026722ed8288415153bb285260216878a82a2a16e10c9c9eb645c3017e017ec0e8603a201d841d8c07ca07ef82dd80b7c07fa459b077653b0c0526029201e410f62842d0b9f07af430943cde3b9411c21ffe1ec942f4a35dd0d7c8ce606771739820021339133c84bd04ab8408834b234b919cc06740339034381a0e5c721ffe151304cf226d90bd294281a5d0ce60d310400423a27ab1112e044c03b3048f50d928ce6068308de8f0f27a601d2c078503ff052d0080084283c4f0401437601c0809a2857142b82213c92341b410dac86d106d70389c877c2cd83d0a874003a101d801dec0fe70ec3052d00c329e880aaa81b400e20109049621d3382a2a1498283c3c7e080084744f3a210b810be04300395039b81d1e1d86091ea1b250d948ce6033a01a580d32760e0a8a9e69439c03ab81dcc0f9e0a5a0761839ee85260a0f0f168200a7984396006194a7c27655102e040c3bb3054542dc21939148c05260292079290b880c37030e018741e4c8f6743df250790ce48ce74673019d00d380d3f0280a1328288410010b70923d4a5a01b250d9486cc4673019d00cf00d06034e01b040d18068a0f1721288094805bd0a7c8ede8200a36d80e04044a42b8a15c10aca0425082304004a0f01e250f109e26046f2118010ac102208008474446b8229c08a40408423f21078a10c11d50a8a9e094241024180e54074d076781da9247a94b4059b01b250d988ce6033c034180d141df0429205c703a9416e10c9c9dba42e2030dc0c38061d074781d241f3c0fe705bb82df80ffc8b360ef1234191a0e8ce6033a019c81a1c0d3e034e877a4396006194a7c238f90da207100723104882a2a29180a4807be47b3a14452c22140a0a8a88df4238277650a4c0524079323d9d3b8e773a243c1cb0030ca53e11c7c8721436881b540e02071003821d21823a21515148c07be446fa1148117c11fa08008fff068721a2119cc06760348035dc37a2867502f4810502ce8102208ea923d4e22052d00d9286ca46cb21b3119cc0674033b019e019ee0d06034c8357c0d5a068a02c08762d085c0907024201cb41d2e8b360ecc072c00c3294f8471f21b440e200e4627970545429205c70733c16e51c7c8721436881b540e0207100382015c127b0742e080084744eb82217810be111a0e3086d103681d76864f218650c34860805ff013a039380731472fa18340c080c060b590cb7838c21c690da206d403880381ce99c15153aaa9d6a477b01fd90a48743e3ab807850200211d10a8a971c046fa11c10f6a852107bfa1180117c175608110545429301490166c15e70ea1872b49f1474813a441d3943882389d0da20dae038101c601c7c06d6030ca7509166c14f84326a3b980c5a171c1eaf04014e9b015c50ae085650208a237d0ad408bf0fdd1d3203e884f89165e07ee445f88df89240401859b074910e349cb0436a01c800c9893fc0852018c41edc87c64463016b02c84186539e8186a3a38327a3a1c16e608e88c9e423f274251dec0caf03fb22cd83a140619430d273d10e2086d1071f019350c5a171c0f6105704885049740bc42b5e3a0816e60b729cec0e76a2cd839ee8718438d21b440da80710038e8381c0e4010a409fe019310c848bc70ae10619430d272b421208721436a81c100b72856203011abf83c29cac864f2196039749cc903c2873610e30871a436881b500da0071003770134509a49cb14200a16e512cc0967246b06194304018340f529cd0472321b44399e43be383e8710436881bb009a284ba022104e982dca2cd839600619430d2305c29f08e3e4390a1b440daa07100382017310ba815c62bce72b2166c1cb0030ca53e11c7c86d1038803918e0fc5c703dac41b427d490bc2f2915550e210400423a2237d08e08451048781021107e111a0b728e46439221b440da807180389040f030d4100108e8885e021804dc82dc21b251b2c8ce6033b01a400d721c684267226790e6284bc2703073609c7a71a10cec351e080084744362a1b2119cc06780339034380d0c047e42382237d08a249120afc624e0c9c86544364a33980d8206c503140c8f84cf22558e37c2d7c119e505e080085b844cf21339095404bc04bb9c46833a81a480d72099e44ab1c43859b1098864f27170196e9c1f430685290388c1c910da807120812818690c045aca080084014254012a80a128408445b81074208c10010b70899e4267212a812ac04be025e870002e3418344ebc51942a2416e1381a171a0b708d674df986b5823a215111ace8d6e4673019e01a1c06a509c8847e82bf0b6e8255010d8133c89b749c8069182a22151509e807a54dec214c810dc04dc4697219d00cf8069106a301119099c84e50a991025209106f0037a95a0836821b590da20dae038c0389c204a186a0b70869046932339819dc0d6f06c785e902e346ff4200410010b708d06034805c5937d608df4238226790b8c8421020a01ae90810867819df099e4267212a812fc10220b7087c803e684e3d0d448d474673019d81ade069206c70171937d0133a31801ad60b7086c50b8b22efc647416e11ffe59c60d32273e08e885444673a19d50ce80676034c81a2008fc8440029e04e98bcb05b9823a215111a1c0698023f214f0088013a21ffe59e2138e26de0e0c8e0f436881b540e300725286d0541196f15f50b8d0794885785b58200a15150b7284d6027b014d4375884a504a701df01dfe07840d4f09be82dca32790c3c06200a110401438c21c650da20da603680379c2f0e10460a8885b9464f26e3517de05fe074381d880f920fde03fc85bd10e32871a46d301b50126e0de7070381381137c8434025801e4525ec89e6021681650166c0ff6433698b18200a16e5355e8434021c021d810ee1abc0dbfa2af81f7e0ade4381263f8703c100508ea854542dca3279368a855502ab01538148e05240c25244900e308719438d21b441b4c06d4036801b840dca0e1e038801c541c0e18e00daea30f8187e07680208a121934246d2a0a8885b942e626d35112c072a03ab03afc1d8c0ecf074f21da913cc042d033682cb8c58c100508228ad615bd0c9e465719768356035780b0216420a8a85b9464f26c69186c061e061f018800e900ece078301f380fbc0fe603fc0449036608cd6033883ff9165c68520a88984a4c3881c650e348f2746d301b5013cc0a3e021681be81c0e072002842283d0c9412f64228012a01ffc85943427047542a2a327932001adb438c21c650e348e364368836980da806d50370837b80e0c0e46039401be80e120e4f070381ba0201e1850065ba6be8090c92f64543865b50930676a0802847542a2216c4112c044d0227022780e540756075f83b181d9e0480050721421093804b0031683a790ed489e6033682cb835be84a0459b84728ae201d410afc044231290401423aa15150b72984a4617a1560201e8e46439221c950da206d4036a81be40e04070803890383c15cc0ae74d5ea1134113c18a04284212d80b0c05cc42f1056d8cb692f6823aa32790b400b460573a1c251b4c0e06038c84bd930948594066b193c823aa1515193c9aa142d001d801f5e07f40c1ba60f119ac0556059706454cffc69f43514876835310de646f3a1b441b4c0e46038c98fa8d4721b440e10071802baa6129201e8725457321b54707c1c181c8c100f057315c78200a151534b01a7642ab061290e3087194368836980da00de70bca84118200a16e5157e0fbf0c57a571d2a821c2208029a6b0270a12d4082286d046d3a1b440da80708070719718200a16e5193c8de646f3a1bd10da20da6036a01b401c8c071906fb01045309488b7025a8403d0c3c285a0802840d0d2886948348e99672aaf1a480a8b054542dca32790c3c0c3e061f81880195c1a4542ab06129257e571e0a8a9a400c25215400ab068e20e32871a46d301b500df4070907038689c284468800a1088b60d12a6848345286d1037281c181c3c19750cb8a1c251b4c0e0615bd0702038404bd9161c2bbe08ea9a1a024324bd92a361b860df28df6436881b500e0c070a32e30475445b02c38090c8aef4aeb06e1821a1a0c8d0284708597815a8119c12f64593250c4381468241e4e84b0312b054444f318b2837ca55e428b434190d0a8ce60677035bc1a4c582e0a8a993c0ce5224d80ab00a9f0c2525bc00e308719438d21b441b4c06d40370837b80e0c0710072301ca00df40709072781bb81c0e1271023aa32790ac41971443b8121925ec84980cea26140196e996e4587016182efe8508460b95ea82a2239980ea207b107b383d581ebe078844f318b3821a18b18200a151532e005620cca061292de00718438ca1c691c6c86d106d301b500daa06e10378038580e200e4606db81ba81bce0e1703770381c0e00055949388669d10ec19a34208a1609165e5486193c98384c6382d3c65bc11d50a8a8c9e443b021dc08b80486454381508196e84d505a7826f90b14862e09710401423aa15150aa00cde0807a39191c8e87244392a1c990da20da6036a01b541b5c0702038401b981c3e0da707078371c25ec8b2f0cb8a21d810ee0411424322b79080285b1042701094c5142b982bac65b42aae638a15cc2b9e08ea8545464f2158832ce18d730950401423aa15150b7285500807a39191c8e87244392a1c990da20da6036a01b541b5c06f9038401c600dfa0da706f781c481c1e0dc70617a2b9815ce857542d401618161c08760243228590a108411425b027d90b98846604c7017845174100108ea8544464f216740b400b4603a003af81dec0f8e03eb03f7c0ac409370573a1c251b4c0e06038c830bd0c10057e097b22cbc0fd48b5605b72359d19cc0672068701aa00d540572057b221fc08108856306b0475464f2641c3210190942d001688168c07b042b101164166e63e6320a6406166e56a20f688b3731eb054542ac0421d218e612a166e63da0dbc8dbe436881b501c8c071a0807984a8573a16212b8a1c2a31d263aa0b728c9e430f030fc0c400562022c816250a10870d46d70df7880798e6839221b50218243563094871a436a0430486f452a4c254404035cc12d818be1762248a34fa282484421d3f04e04bd6861a88cb976e825b09be838c21c651c6c86d106d301b540dc20e46072781c0030a00559465ba2a1c318e8877090d15c40c5ca36980de20de72eaf04f002210448833b03638647c11d10c9c847d047781944c55c1515193c8dfe038c815650cd230ba0868042d02bf06240224c10050b72855e055f857589c7a35190d4a8674033c01ac81adc0b4e16df043409c305b0093510a81bcd0401423aa1134113c090603b401d49201e8a0e472321b4437cc613c507c6240447c62402244181431121eba19ee867e4673033b81a1c06b609198b6e8200a11d50a8a8c9e429a812c030ec8da603788379c09c289be4218814b809aa860c0261030b924ce267e0b7286ed038c8267d178c30ba0a8a85b9464f218780c40074a03da214d409600a0f437ca1be91bec86d106d301b500de006ed038c81bd0133e89be4ac804d58c2ba1b440dd8134a0b72871002e62159818be05d84c27071585a79392837d236980dda134a196e8c062b190605215d0c9e438c21c691c6c86d1036a01b541c8c0720037401c000c98922720cb0545479b21fd90ce20afe02b101814a92c608d19ee867d433f233980cec0cee034081a100d6c182716dd04744237212508b8c11d116ac05ae0bab1171823a215111ffe17be4277015200a9409e6027905d9d2f848ce60683a1a110d0c8d6f0364819d00cec0678033c81a380d3a0d4e036101ad40d900b6f45b725f18111c8496023f211440b4a05a605ab016b4242c17e80bc105e142fce97e94bd20459117de0efe03e503f7c1fdc87e447eb2484815fc0b2f02b1056bc2b8c5f2cbf2c5eec2dc4158412bc20ba0a8a85b8432723ffc0a048a07430e812b822c8978205f781f281fbe0fee43c821f911e6e8fd643fd2484815fc060502cc819c40a4c10910c3505b84327230dc189c8b7622c90474421a914482cc140d821a847e8200211c12f640826111d04004bdc847485ab0b6e85bb02ddc8b24112108928826021a811f9124e04962a41047442382237d08a2092708fd12720e330400423a211c111be971c041f95f785b7a5e805b7416e10c9c8c37030e064682d281690b734122422b4110423f419c90cea8ce6033b01a2090c4122423f45e502e6412d4270c1c410e2486d1036a01c600e48100f0c31054546f701bf0145c8a2f429084fa825a821d8270c16e10fb40fbe0b8d05b8461b01fe02e3415150b728718438ca1b441b4c0dee038801be80b9884b6062f95f28339219d519cc06760344176788df045b52a3c2dba08ea854543708567cbb2434181ace16f916df0401436801bc00dea0411426a14a7837801bd409a813b208ea8545424f024fc243413542704114423f411d10a8884ce4349234990cec0cee06a381a140a98848808e1045102300408836881bc00dea55762e7c5d061bdc06fc027d051482a2213c4095255720d208d264673033b80ce40d0e0342971c823aa1515193c84a8025481e6109c2854d0537814e0090c8cb7431d02d7c335410012e2015121bac06fc04c78a2e827c85008362a1b2119cc06780339034380d0c04704b0888df8290054482a2a14d8116c285a08008544468301a340d20047042672133508285bea080085444364a36590d988ce6033b019e01a0c068d0348019d40d140470446fa1339099a84140b08813c44afc45a45b741c411c4e86d106d7142382dca327917ee05fc185f06d046d3a1b590da206d406d701c600e480e2720450cc7182d04744327234380d9242ca0cc019520ce48ce60d8b0672433aa33980cec0cf706b381a2089f42cb83f441515148c16cf4a068429109f48e3e43688dee82a2a29180a28940d0852259f037e459902a2427982a2455082e643ffc0d200d7704cba1339095817a60d1011fa0b728c9e45d38180420ca19260a8a8a4e0c9b0544433682a5c0fa007fe03fd153782dca39190e4886d1036a01c600e2410260c3314f0201f0a8f02a482a5c247a94b40364a1b3119cc0678068301a28b4bc359d0d6a8ce6033b019c81a1c06840200211d108e088df445301150b06c1104aebc1c410e2486d1036a038f80e4855b6174e173216de8b6e42d7125e833f2546019dc533e08008fff0597016540bd20568442304ce83688e3e844301178a5ec5994280c1a401aee155c02f4899e821084ce85af81834966417190bd28d6f46730d7782a2214c008a4054c4236a14010a1813e61a0e86740d3b0a5f136d044942dc233dd0cf8867d4673019d00cec0d1e06b781a740d0806920236a5570132e899e42e3225fd173c050d140d049a090d054442dc221fc089092e0067ba19f10cfa867e4673019d00cec0cee068b834d80d5006aa06b781b240d3a06920352015c8247a162d02a6258980b8c897e0567813390bb415ea08e8854442a3014c008fc843e022f1421825605889132e8a1709f305b8425601405173c267a08008474432721951296806c943662102119cc0678067b81a282af61122080084744453811480810845e08fd05b84abb899e8200211d108108456421081220121e04dc2bc90470490e88df867ba19f119cc06740693834b8134e26da165c3a5a111c890f08ad0a3e0a890a7f02a115ed8285228590a4227da165c1e52165c3cfe090c89f6045b050884fb231f8335421fc204410010b7089462bb705b842672265d173e257e08ac11c20a8889e61e3d0d6e433c06a58200216e1094409971dad087f2a6906d10e1106f646d30e47865ba1731286a1c920b728718438d21b440da807100703817310ad215b62a4815d60da21b420da81c320a8a860d0543030b90ab28e36436a870085730aee85a705b68ad990268673a19d50ce8067606ab01aa40ae415e2193c86020617218349b9c1c090da2071007230403c9edc1b440e2049360b728c9e45fb817f025ec8afe0703a5004617c13504ebc150824344bd90e0486d1038803918201e49361b4c393e0ca8866242d693d487ff81fc51e3e85f61f8f0c2e427509be86172181065bc1834617449a056fc1515193c87104388a1c490da20da6036a037980dec07240a0d832dd0c1a525e09841732087c11fa18ce19520da21bf219cc343a2ab855ce293055a608929492133d05e80b8d0f264ab3956685970785859707f5859707e0864f219350c988c5620cb12d8080109f60a1115110f3d0f4f4a70225d83df4100108520997421004488aac8c9e83068cb7826a09d682dc226790bb8265e199e06680b25100f47232546c97b410050be8102549f221c410e248e2742b101b440da80dae038101c201c1c06d602b7215a8a94452a430d41b44388442a0807c19c90cea8ce6033b0359c0d100d96091e854745b7c1511152c1157247b0400423a2359d0d6c8ce60677019c81a1c067e0204211f9086a112608228ae6043b05758577a18690e128da60e33056a0adb0b6e423724c1835ac45905b7442a071f41b44381433980d9248f60cfc92bc067701ad85b74181033141e4109521ec61e4c84a91ecf047542a2a24bc0932156616de90ab0d25103d0d31104416df05b9464f2315c0c54407208ea85454a7e82c59123e048c0ab3047542a2a123809221566189c1406193c864d4326242410c540ccf0389232dd0da81c920a8884f202780795864f219a0199e2c9e08ea858949f58b0f871f21c850da206d5036801c40a5f415110b70864e461b818700c3a0f4f43df23d9d0f3c853a028c8297c0a208501469f2339834e41ad85b7c343823f411d10a88864e433aa19d80d100d96023f219510a600a7729690475464f216800b442c3e1bbc49c608e88d0e068b8508423f419f928e88cee033601a902a6415110ce486754673019d80d440d9628bf071003771271857f07c4830289be897b2490c38d4100509d8842413af04ec46d306f6822204ec825e8997834821a4519cc0674069b01a7409f2140619cc1a8a19cc19ca150c13b20c9a864c4315031d865bc19f50cec1a4a0d6886740d9d060d060b898f872321c910da206d4071f01c489fe416e50c9a864c484c2315c1c8c85cc4368817900dd8439a0c1a0c17099110ad1acf054444bb014e8a34c18a8180e4dc60a88864e467ba19f919cc0cee036481a90247a0654453b854c82a22297c09520997434821a4919cc067603648351c247a15321ffe07fc074701f301fde13f50a2a85101288a421e08028545464f215600cdc0cdf065ba39190e488726436881b501b5c06de06d38371c979437191b8e86d406d701c489ecc4400961c3ffc2876079242fa078d87ff817d417dc1f9a130c0987247f100f0c3506d40e250771431e87798a0087208368870e82dc21828199c8af74274a1638a13c14680a7415320ce81af2143c05e018df04f604f70f0e837601b58916416b84974349c0d304fb20800842a021604088a0a054582a2225d80a74287e0a8a8c7f02a094008302014e0270410b411be916a0891040844bb84e6864f21c410e249079436881b501c7c07240326219350c74413e0bd04e620da81c6a24cc0b274517215a84c7c16e50c9893f70c9b0c570b9910900c330c57031e05cc8200a38f90e4486d106d701b400dc206e0084392f284d304e68248045c838c21c690da206d4072301c8084c41654165c1fba249a4bda0dc28dc74368836b81c7c072621550afe0926937f8393109882dca15c50ae0856424d10b470b6d047442a221939260216da08ea8c9e42d0816882c9411d5120e0484057f1048823aa151509dc04f4027b027b813de0aaf02aa04ee1120e0484097b24bb8165c3a5e08ea8c9e49d2a16800b440b46047f82bf808028562097b238191b4c06d803848385c0ae885884417843c896b24e69165c059503e8a1f1925ec92c4214906d50e430e3f46d306fa897ca4bf89c042f3c2e3411d10a88864e42990299889443178331414c82a6419d0697411d10a88864e4294014a42a6410010ce40d17035401aa80810892e42b9010882bcc25582e3444909ba42bf80b72857142b822b1893441c090e0886d1036a839180e4242aa25e24d5e196e862e05a786628200a11d50b728c9e481d01808180e05cc465ba15a40c7c126642f322d7c090c85a802ba2247808740b164208a25bc0c60898e04fb0a0e82a2216e10b728c9e4597028f80f528f3f474b01f400fc007f503c281fe80ffc042d02bf0110808908cf7433ea19f919cc0676067701a600d500d6f036481a480d6c123d02b902bf80ac412f64381238191c0e86d106d301b500dc20706038701c581c8c0709038d02b982632903a03010301c0b988cb742ec815a40c7c05c642f322558982c11d5193c8ae7430b22d1c0b500b4f0304016d9090c8cb748178410d0b540ccf07bfa2b38119e2c9e0b52198a0cec1a120974265e095410220a64086e09b912e842d3032fc845c2cb825e21daa0daa070425ed05950ebb0b2e02ca84bc43f742bf892041939197e0cbe09bb110521190afe02b1015c50e048704436881b541c8c07212131064e435401aa80d920572032a2182857b418242e3410011a1c86884673019d819ee06750224210a410ae10221e2c0e9e057f12cb8327232790b5405ad032a21970196e863a0cd50b2e03ca216540f1c913708522497520621c8608029137088d0448884642b990e3086d10e0d0cf7433ea33980cec0d0e03421169823a2193916ae12af4673034380d92458208e8864e468301ac40d8a08df423821634091211060c8d04744327216900b4a1297023f249d11a1c86640673034180d8a047045838646823a2193909280b5e046fa1951215a341a0800847446b3a1ad50d6c8ce6033b033b80ce40d0e0342019f811be8470424a011f908a2090f23d70e46038d102287ff81af41b1c49da1ffe0d770362817a832242eb82e6411d124a0193a1b4c379e21cc923909a5040042a22102110fe088e4224213c8437c15a42e64490838d418f8182e19aa14ce198208028ade42baa213c083010460b484966165e05714200a2cbc923c11d10c9c85a5023f21a290b5a0678036606548563841182d201694894419e034541c091c0e86d1036a03918824c15c52214056508230ce61a0d0461081106d41c0f06d40ddd0b2f02b1057182e6212d0208c15110c9c8cd7033606548200a16e5096404b102e621310208c33dd0cfc8ce6067701b240d6c116416df0401487321349130c09660823047542a2a32790b620a570296023f8090204a00ab30b36227904004224a1121104c083f08110cf70683115082dc219390b7c0b7e0ca9054445e7046f823d2120a0905a19b48f244700902415110be805f608e001e510cda11fc468721a2919cc067806b381b140d98474e0800847448f1045a408e088df45b7a12501ace86b6423f2339819dc04510487819c80cfc0408441f888e82a22148023c885f402fb079483c6a17d43f4415111a0c86844343233980cec06780364819f40d6a06c808e9a1528152c113a16df054443272472c0f1a87e407e7017d423881fa20a88864e42fa017d80f2887900793019b4191e8c8e48860b6f876b217d8777410010a8885b8451f02798232e11994673019c8235086844342a19d819dc067d069301121089284ce44cf21080104e46160800847442dc211c111be916d424a019f508fc8676022881a48099c894602108408867b834188b6c10010b708d0e4344233980cec0cf7068301a400cea04484224a11c111be84ce44cf2211c082c09460811047442a221939147c09e60238211210892848902d6811080ca889a7065f832f80b48086f44db212a422b4151108dc8470451b08c782a2228f813cc454221321a1208e88470446fa1224092811fa08e8864e42d7016b408fc85a60ca9054443272335c0cd80a96054b819510d9286cc4673019e019ee0d060345011c111be8474422421125124e090f08fd0bdf05eb05cc880004118220021b823f416b823f433980cec0d0e033e81ad416de913a16dd06d6480a1137823a21121226211260da08da7436881b501c7c0724213104960245047e8389244010da80dc6210f06d1071f064c831b0591823f219510d1486780d99049c0a890b56163f111a04732441508c806e1483081b441c7c42620dbc86e04368836b81c8c07222131109a15bf054542dca27b821cc84d2430ca12d0873c19780cc819520b72857042b8a2b5884d419785a7411d511cc88e74232105a86730d5e8200a11d50e2087124713a1b440da80dae036f037180dac08e64473a22b808b004864232041182dca1bb00e30061a430ca439909a485d505e305cc82a2a27b8268c15c10ae28619430d217880ba8173208028718438d21b440da806d00370836f81c0e432a08028e46439221c990da206d406d701b780e040da706e3815c508229087218506e14368871885ab042d520662dba106c239e08028dbe070382399109c15c20e30871a436881b500e200e460390108385ab057882d28169008fc8b5e0ca9104416dd05ad0ca90afe0c350ce60d9306740d5d06760d6b05b948500c9e83688e4682a2a2a1c16be126a0b72864d43262315c831c19350c98863a063b832dd0c5217320ac817320cec19f60b728c9e4326a19310c540c5708250cb788410c9e82dca19350c988c5720a510880823054c429e047e836a0da7822c08e7823aa1515093a093e090d1059193d0718438d21b440da80e460390019350c98862a20cb0c9e438821c490da206d4038c038f80e480c2e4326a19310c54415e193c8718438d21b440da80710072301c80828c18e865bc31dc2f3431dc2e642bf83e9411d51c8c87264368836b80dbc0dc7208d08ae090d064c482b0333c65bc16e50c9a864c4314817842e641935209c0661196f05b94326a1931174e06390b99071a030d240e830cc1219115c239e19cc359e0a8884420278011210af4903219ef0ce619ef06020b9906740cf905b9464f21808180e40720b4c2dbe0c34902c0c330d67467306aa836a870486038cb782a2214e812ec13a60b728c9e4306018340b988601196f060c0b9905b942f802f5c2e6416e5193c861a430ca30180c0805cc460b8cb78200211d11ffe0f9707db81fc0809c36b8713c102108fc8675433b068882a2a327919bc0670196f040142dca134909a284b1025901304098405cc4208a389d1b5c1b5a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14208 18303 == neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14208 18303 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106)) (b8 : f 8 = true) (b12 : f 12 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 72, 76, 79, 97, 136, 205, 206, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103 b106
