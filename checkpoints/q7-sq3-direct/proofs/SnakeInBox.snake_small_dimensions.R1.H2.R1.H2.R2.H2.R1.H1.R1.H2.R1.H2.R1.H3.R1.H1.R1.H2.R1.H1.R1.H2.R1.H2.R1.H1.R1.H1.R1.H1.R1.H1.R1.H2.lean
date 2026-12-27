import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 118482109704489460334379140))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 1187857) (leaf 44531361898509))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 33538124849165))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 130304812884139)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 1433647))) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987297813)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 134702322573477)))))) (.fork (.fork (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161703))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 57730333810761) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233316286277107722) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 113813212455051) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 130306960662733))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 130306960629901))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 132506252353741))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327403610181)) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400518164) (leaf 119311307530389))) (.fork (leaf 134704470319253) (.fork (leaf 134705007239381) (leaf 134704738771141)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804250415315) (.fork (leaf 119311441748119) (leaf 135804250415303)))) (.fork (.fork (leaf 135804250415255) (.fork (leaf 135804653068499) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 142662397308512430458470552)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 68725718556701) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025179297))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 1941613))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174039094307952623788) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 141303419347177)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 149916247450678124604948656))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 136905775456473) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607285) (.fork (leaf 70926889607277) (leaf 68727732084845))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 2089087) (leaf 70927023825007))) (.fork (leaf 70927023824991) (.fork (leaf 69827243729007) (leaf 69827243728991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4276487) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (.fork (leaf 4292879) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4276581) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4440523)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 117657945423896) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 117659287601196)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 11677687854)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 131953475846196) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 131955220676686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff03ff81ffe59cd321a329141fcc0fe703fa23fa81fd60e27038a039b81cde0eca076583d7c0f6007c207c301fa00fd3903a0ffc0ffe3215190890a120729075903d380f60e3d61ed507fe07ff039a81d8c07ae07bf81fa5c7ac3f6e0ffc0ffe07ff96734c8180fe607f381fd11fd40feb071381c501cdc0e6f076503b2c1ebe07c207c301fa01f5ebaf60fed63dc31ff190191ffe0ebb720063c883ff03ffcbf64626347d9a2c5b1e456734162c3b6e10be63cd31f138f55160c559a242981ff8c55c8acb31e796734c7d44b004284838280f6207b856cfa2eeab24d67341c1e0f4e07c383e5955d88bba04e743c687ff81f601cbe0ebb03d503dda57f41ff81cf40ed703db01f201feecb00bf6563c8442f98f34c5648e6a076301eb81eff2c020bc20e72076701ec80f892bfa0ffc63c4476717ec87f7c1ff8b39a63b2424e037ec0e400eb2075b03b180ed28edb714102b2c634e40b8304007188b8ce311a16ae862443ff17ec8c4c68ff6071781c601cec0e7703b501ed01ed407c607c703f681fb60fee314118bed0ac250cf03e923efdc70884e00271027181e1c877a4284181c50bb805da05bba371d1b948d3e0351036fc0de20d5e06f58188517b62d6ec5fb0b5643ff088c04670611431ba227e80a100a0f028301de91e6c8f474ff00d531c3492d6616ae87fe31b1224bc5adce144474f2356d1abc85d2069f01a88433206f106e503f2d0c42861025ff07fe31a338d48c6ac0fcb42a118c7d1b8e8d3e037883119c6315efa16ae8610060f18d385bbc1ff8c60c077a4ff0631683122371d1b948d3e035101b601b7e0debc6170b574623a18910ffc06214378a37991a7c06a206e381bd00dc2631f07e5b84b01d3c877a424d18c1842da0b7742ed181c509c80f2644470114119668594064d82d3d19fe068202cd02cec5cce0c66455ba319cb2ec2d5d0ffc631817b20a87d0ef48b8fc62f07fec2bb630616ef0b5643ff016f016d4acc87186a18481e8e84fe5dab07fe30ae8fcb863321658169e8afa0555057085ab21ff80b7805dc05b53821d09c80f264447617186332321b07bcc69cc1000b5743ff18ad913f405320533014b00a100a0f028305f111d3c877a479b23d1d0d4409c6036e18b250b2c05aa42f602f6c1b7e8b774787234f8128c06a806b9035e81b4e04ca316a030fd0c2062b30fa50b5743ff017480b9c04c143e9226ecc228608807dfb52f87e5c18910ffc62bd03e9382201f96d5b546dfa34f80de80def11248c66831221ff80fa4e08807e5a307859e156d616ae8c4649810621b0440fcb83ff18ab01cec076903da01f1a58042b2cc5206293314b18a78c544629f428481ca41e9d2c0208a4072a072d4b0098d3e29b853701cb00f4d2c02b39a2e6b2dd4839f80f712c020df407060384cb00871f83acc1d6f2c02b39a049c06fd81c801d640eb6076dac69c38c458ca1902817a85946dcdd5d6f07fe07ff16734c4ea849c06fd81c801d640eb6076521da51db68acbb7550ffe3131b899dbf640fe607f50389c0e280e6e073783b2c1ebe07b003e1625383ff03fd80f8c0feec4bd07fe07ff167340ff8dfb20fed07fe07ff189440fe88e27038a039b81cde0ecb07af81ec01f0c07e875ed047045aba18910ffc5fb2071781c601cec0e7703b501ed01ed40f8e07ed18515c34685d2061d82e1c187c6224427001388138c0f0e43bd2176816ee8dc746e5234f80d4406c906df835781bd62d6e02ca01808169e8c664322016800a6c8a2b120d0b5743ff188300ef485da05bba371d1b94b1a7469f01a880ac250cf06df835781bd60fbf56b7088c00ffc611207e5a1508c2ba2a6e16ae862443ff025ecc3660b7745c781738173661ea44978296c5adc8e9e4357235790d608a06035001a881a9406c4037c035fc1bdc060206050319909d20c8a44f982cec1e8ec5761f9707fe30e8a345d46700c9b07dfa19a8a19e4b970c05236fd1a7c06f4031221ff80c040c0a2e9d231991e6c8520051f014001e4ccb351e8f062443ff01808c31a866a708a0326c1f7e867106939433c972e180a46dfa34f81b4e06f42e9d231990a300644063d01480147c056042f903c991e8e888604af89b685ab21ff81b8eb1a7469f1433c0dd00fbf42ef28ce0c2280b8f05b53869018143cda0a00bc9616ac87fe30a218571a19e0fbf70c22271846701fe0308a1864113f40a0f02830130509808f364f3b0f47b0c6a16500c0585ea16ac8b5743ff0301c18140b77479b22e3c0a00bc9a0ffc077a42841821d09c005940301185e8c2c661671f97062446e3a37291a7c06a206df81bc41bd64aec169f0a8602f80e605305886614663232780ca40d060340b88685aba301c16ee8610c2370b5743ff0301c16ee8b8f150fa2c2874f41ff8634e615703bd21423039c2d5d0c4887fe04e3181cd13f4052c028303a791e8ee08807e5b56d51b7e8c070301034f852f02dde0ffc1f4a14cc053403ff1821c0ef489c603e921ff8162c60ec07e5b848c188c86f146f3382011a7c06a228678356c0de806e107dfab5b80c4887fe02ca02d3d16760c6645ed83c395df23a7a0ffc60f616b71828c1f7e8562119c1843c0c4486f146f3234f80d4406f40370e1128335267665aec18910b280602c00308df423821ff8183c061207a3a13f85df88650065b0198830581993022823c39111c04460793211e1120e0906451f816782ebc0594169f0d5b46af21ac11a7c06a206a501bc41b940dee3037062285aba18910ffc0aea306ab83055adc8e9e46ada35790d608a063044034f80d440d4a07a3a1bc41b940dee03112307c0c2381aa0ffc0c464378a1bc9c1008d3e035001584a19e06d606d903efd159c0542111808ce03fc0059402b8214f02a64100116ac87fe07ff9828c1f7ecb5802b101508446023380ff0030280a988f3642800bbf10ca00cb60331060b02da68451464d210601936066a067b013050b8229eea19e0b5743ff182003014cb1218d3818891b7e8fcb469f01bd0c1240b77430883d1d09fd82260c4887fe0302018041e6c8c6642800307c1e8e8e9e424d457683ff02c580fa4e07118d398200c0fc311a0de2ae601bcd0b577039ab5b91ab686b0469f035280de20dee031138160be74301c0c045f860ffc50cf30348fbf85aba18910c200c1e1c8b0b7783ff03a7916aee05756b72356d1abc86b0469f01a881a9406f106e5037b8188c86224b5f25f3031242d5d0c48dfd92fe602ddd171e6013062321bc50de48de646f3a34f80d4006a206a381a781ab606d6036f01bd00d5406b206b5036c81b2c06e1035c180d118b4059403ff02d3dbffe0b3b1f970470431221ff818cc859605a7b80a4120c859e07e5a2c2b010c1005145c055605ed8246908bc08bb10ca5ea5823821ff815d42a1f45670169109c4057242b8223c8092c0f0e453f0726c45fc2d5d0c4887fe02ca0301c0c040b7745c797ffc1f968610031121bc51bcc8d3e035101bd00dc20c66459d8b4f8238218910ffc0aea05850a87d09c20f26425c17f9818cc86f446f521bd91a7c06a006a3835b80d920dbf06bd836f81aec0b4f58a590608307014800c4486f146f32379d1a7c06a206a3835c81af40d96035c106083122371d1b948d3e0351036fc0de20deb0623218890b28060219b18b4f83ff17ef41f96862442ca0301c188c86f146f3234f80d4406f4037082d3d1676547215d405940603814f8188c86f14379234f80d4006d606d9124387ff96734bbb0897b04e717b890ac20acb056501f581f5c07d807d901f681f6c070c070d0397c0e60075e03d503d581eec0f7707dba1f311f54850805dd02c5816ac8b5747ff97cd1171e0b6b1aa788224bea45f66111808ce016d4df80469f01bc40c44861007d5a88c5473c100508e08624434f0356c1b1e06de06e701bd05adc0c665aafa37990d440d9603708e5dd18ec0b4f424b016910c20330c020b2cd0d0970bc920c488fff0270813881e368782425c0cd0c131c898b4dec210051bd48deb435001a881af606a1020b2269913fc100508e08624462d018380c4486f14379237991a7c06a0035101a781ab60d7206e701af01bac0d9616b70cc3072ee841642908148017bc84aa04832265810fc26aa16ae86246f7d08ce0be165f2805bba371d1a7c06f10d05a31c862342d590c4885bc05b522a18be3a0c07062321bc51a7c06f443b90b57431223ffc18b41a0b45c5034f8188c8d5b06f32b5b80d44074946cb01268640eb98102900f1b85aba189117ac05e905bba371d1b948d3e035101b240de20d5e06f5818895adc0c664643b20785aba18911ffe04e102710292c1e3687826f72234f80d9205e905bba37290d440d5e06f58b5b817ac0c6642900b4dc29b42d5d1b8e6a0608e08fff2ce6979a0bda65ec7421b01200090206fa070d21c581c5c0e372f400e3a823823ffcb39a0452047f023fc1be60730473981ce80e7c5e801cff0fff2ce685d84bd768708039603d3c1eee87c107c501f28bd003e5e08e086246ce6979d1bd3c8a1a03ad03dbc0c5c0f72428402ee8bd460b5745f5a375d1bb48d3e03510371c1bcc222916ef33430257098b85aba2e3c16d60bd705e5b4b0831236734bd20863007fda1420177417654378a37991a7c06a206ad81b860abd6734bd145e85471f839a8bd0c39fab39a0dfa038881c710a11559eb39a5e7f43b203b3c0edc8bba5d8f59cd2f3d22ee8203087f2634f5e784d3a5507ace68ba5daace85081fe70fff03eb03eb80fb007da07db01c301cbe075e03d503d581eec72661ffe59cd058307929b39a5a47023836734bcb68480038b038b81c6f13beb39a5e58458b07faace696794b39a5e4e4229037cc1ce6073e073fa2ee99054100111be8b566ce6978a9081208a60453811501c7e072c039c01cf01cf40e7e6aaf22ee80b1444f14397239990934056202a10236919748cbe464d819480d100d17033f02bc971e00a9b42e48b6a82002237d16acd9cd2eef97821101e086f0439037e80e100e2a038c81c680e38caa245dd0162889e28e16470f212680ac405420b64a32cd196ca905464d819400d040cfb055b2172054dd6734bbee0b1607cb01ee00fe20f9707fd83fe80edc4a506b91967340fa8c4e642e90b32183bc2d59188e87fe2ce682d980c540c56076783e280ff00b5a05af83fcdae46058a07df23a6d0fa08fca424d015884460054217bf0a9b827111280903659cd2e5622ee84962c82a1ffe59cd2cf11770109c009c6039103bc80ef88ef6077983bbc1c8c0ef7077523a981bfc0ee703b9037fc1dcc0771056582c5a5dac5d840802862447ff96734ba66882b06fd01bf81c7e0721075981d681d6e075e43b203b3c0ed80eda020801db91d4c8741456581268140c0b1618d3902e0baea0bd71791a1d510a68053204e505f111d5686a206f3031190c44dd774559060291b7e8d3e037a030280c040756463321440183c0c1f0be001d851d5eb87a4f23918e91194457604af819a90ca0046c5c1b8326c196c0ce60679834aa488c3afd5df23aea0ba40eba6eb803afd5df2be8ab39a0ab22eb1a14d05adcc5ec46ada2c281a7c076146df816501674169a2f88cb970c0521a8817ae0dbf4370235680db80754469f01a800d500da7037a01ac8ba708b0a03b0a165016745d3c2ea5018850a5966760c4886020633259250a400a570290828f8a9de88d608eba2bfd0aa8056e12350624460f106ca5c4a1808310d67348bd889ca0755abdcee3842d5d0c488fff2ce6973fd0bec0bf205f9817e80c600631038d038dc1cf4073e03db01f200ff00fb647fda3bdd0ea08acb024d02818162c0fa76e89a29985adc86214baf8d5bae80b2e5c0c42850603d22e4b48aec0fce67cfa2ce80b2806a206d981b700ae48aff44578118023641f855df292c61ffe5ce707d701f600fb4070c070d0397c0e6007aa07ab03dd81eee0eea6e74872650ac20aca03e623ea946701fe044510fff05832b0face682b2cb4945cdc422901be80e52072c073516ea873f414c93be56734b9a48a6e070781c241cb40f4e07bf83e1cb3a23e5ab39a5cc2077901df11dec0eef0723037f81dce077206ff81dc4976ab1a7029a014ca52156734b8da07b803f901c701f2e0e3a073f83dc81fe60ffa18d3902e0b8dc849a0503172150ba407d46e5581f895df20bd70f130ab222a082d5db39a05942c8485f11301486a206dfa1b701a7c06a806d381bd026e01a9545c782e680b9c0b9b25c503ca95ee65c8d427301e25b8e08b0a2a5f0fcf83123673417ae05ea25aaa1e2518cc86448b9d59cd1791a2f5c2f8c0534052d01e251e5487d4577c8a7e06ba44bb125c6a60291b7e8d3e037a171c1161457881f9f08de6d9b046eace68751ae3201ee81c2c07d003d483e7ae33414c85f5c39781c2f6746b79e5bb76e2da14240e0c072a03d301eb80f63674616ac8c476e20a2f18178e05e4038b039cc1ecc0f8a07eb81898af7e0e9b605c0c69c16141c6207e525f180f24a863172823ef90a68053296250b576e1223d3c1edc0746458503d6d0b285c2503d622ce80b4c8dbf4370a1b891a7c06a206a38371c1bcc0ddb0e3102fad0a6805320b1e231190c205f3a5df25db2b838870a03e081f24b5bc0f7a4747abbe61004100508e08b576e06a21d81c6c0df745850387d0b280bd70380abbe40e1c8b3a9c275c082e04967451fbf6f5a1cf76f5ab7ec071e2ce8a11c10c488b1e058f8164411f6550746dfa34f80d500da706e38718817ae511723af047045aba189116145bec2ce8a2c7c0b22550767090fc78200a11c116ae88aa0455822b81cce8594059d016991b7e86e0469f01a801b6c0dc706d902bf90ae2857242a3017185bbd6f48b3a2871e5786873287dda2f5c69683c2a086c0df3070581c200e220e2a038c951482d928df6605c0c69c19668cb64503071881936065005eb85f181a2e0cd703802d73038156ec10a120706039501e980f5c07b1b54f5ba7438b039cc1ecc0f8a07eb8c69c38c459ce5ca104004200a237d08e08fff2d3016e01082408270240038d81bee849a050316e4c0e1ca230119c0158870176ad215645b884e312371d1b948d3e0351036fc1bd65aeb429a460298d1a14d00a6409ca258905dad1c0cc8a61c3f5ad8455916de91cf60f6e03e4daa78200a11c10c48db1a450d828781cac0f4f03a321268140c5b442da583c5913940beb46eba34f80d3c0d7a0839226f912bc0886022481059105c5b5c1aa626634bb64100111be866a466ba19b1193606500329032680cc00cb6065f02059089c88de4237211851554bdcc11bc846e6d9ba175070384bb12ed905d20e3121b910dcc86a006a5035ec0d485b31078b2bdcc11bc846e4bb62e1e99276b5d20335267667d1c1001080289ca0839226f917ae095e0216022181dfc84c0420b219a919ae866c44170326c0ca00652064d058e1197c3c4b102d0401423821891b5bc5aa7445581158103e071e424d02818b5ce85d205d9071891b8e86e446e5234f80d4006a206df81ad81af606c4035d037acb5d68a5b0533014d0b5eeb9fb427d2307c8364392d12ee2f7304f90237908dc8e4f44af81188118e04c04c05c8c48312216a90b528596210731a3429a014c8139404e625890392d0e48c8a61ccf040145aba14e814ec0e5b28ae4b078200a11c116aedac02d54a29cc14ee0e5b03e4810381ef4cd7517b201ef99f3e86a206ab036cc0b28057042b8a5abd1814048a117f0400446fa3ffc1edc074643d62bbe409340a06111808ce00ac41a620ff00bbf111bc854e4328010680cb00cb60228a121021f56a911cf631a70e31167398d1c100508e0da8c45d9071891b8e86e458d3a34f80d4008aa0455822b8103e0732436c01b381b6e054917b20399d0b008594061d857298d1a14d00a6409ca027316a0509340a4f0c1623a1d6ba43a1a16aeda694503169b80e640f0643c72c69c2f88a9f81ae9124ed0d441a641b01a37980f308b8f0c3c8c46919c0bbe40ac42efc55330efa85ab21d294460233802b103a193fc0389e166453b3823821891163e0591071301f041fbe08fb2a83a36fd0dc48d3e06a381aa01b4e0dc706ed8718817ae0f0a4be30475da5ad6734160c5a46458b07f282002237db39a5a2e420481148114c06fa039481cb00e70073c073f21c89aabc858a071da1cb91ccc849a0503015880a842a7411bd0b564623b688d16cc0c56071501c581ce60f6607c512d7877956734b4408b161c7559cd2d0ea2c587cbd6734b40e0ef60723037f80ee40ee603b8921d1ae46074243ba23bad0934056202a10a87d4332b98102e903b7d1394c68eb39a2d5c020036734b3e0880f070581c640e38d4520b64b2a890b140cb3465b238591c3c8c9b0328015880a840d17067da790acf7167354ccd6734557859cd2cf216734b3ce0b16b3c759cd2b91a2c587b942c587cb52c343f143ffcb39a058c038801c480e680e6b076383d780f8007ea07eb03f780fac87f1456582c58634e1c621791a14d25ba4237d188e87fe07ff03ffc185e58f042c602c681636058e062b81c400e240734073581d881d8e0f5e07bf01f000fd087ea07eb03f690fdc0fde0473023a8189c07d6658001930159659734270014d014b409ce04e5013981ddc8f1f43c22281c6326597b18d3d99c82f54b8985ab22d5d0c48d97e4c05236fd1a7c06f403e725cb43286387a433535e20193605ea02f403f191a2e4b89463322ddd0b080608061382e3c186e87a145b522ff8c0b43ee90f9c972d974f0b06074ba1620093408de423721f39931c3f1ab2628b062b9183ee9641485d22cb52138817ae1e120c4887ce42b11651d20308dc74372237291a7c06a00351036fc0d520d7b06af01ae81bd62d6e02f5031995efe594b078fa223808a08cb3464d816200d040fc642a1055a829002f5c099429dd349b07fe07772281c3eae8588074ba19401f8c849a065b0341c1a540542022822a6d1566888e033e22f9919360c1703440aee85aba1891634e2f236ad9017480f9c8eee44e30281c0b28590562a0964240b54cb7d06dfa1b811e3e8d3e035001aa01ab60d7206d381bd00d64137005bba173817ae05ea25aaa1e1118ccbf54474ba22bc09340b0f93432d6e681a2356d167d332a16ae87fe07dd2158817ae05e803c222ddd30c6cba705c7819401e3e8d07069512e1917cc2d6e4559b47e40a843f1a08008b5643ff03ff81ffe58074205012701274093b024f01bf01bf60e3e039001d601d640eb6075da3b181d948766076701da51dac0ed704038202c16bc064c056596228634e40b82c63b63285ca09018b19309ce03a9221a83ae562cc2f8c0bd7075523a9d4af40beb44e701d49140e097e43352335d193606500330019c43058589045d7184482e9040600ea4875c44e30281c12fc866a466ba19b1193606500329019800ce20d36065b033cc0d32182c0b7896240b1368b0f0e81061c6c4b83af90ac5607e0c48d7ca25be83aa917ae0ea76507c63484e5013981d54c6344445828dc26c42c18ae460ebe6c2a2174890a6075c42b11620109c16136b08e584f03123607c0ea490184372237290d4006a203548359c1af606f806af01ae81bd62d6e02f5031990e80849a2c2f01d810a840a9b433e233ed1936065005eb81980196c19931d4f0aea059d960e42a148eaa42908fcd90c10057c22472fbf83ae21588b0a084340e81584e42714827ac24a273809cc07524503aa4196cd961190a081d02b03e07526c21212683a042fad1bae8d3e03a02371c1bb68d47037101622c164223808a08cb3465b2326c0ca0065c03388197809b0846e428c828dc467c2d5d0ec0859402f4015080b508b7742cd0960134888a0b04470c66475543ffc12fc8bae03352335919ae866c466d2326c193c065003290329c0cc00d36067b81a6419fc182c0b78830e93ea6854e45fd0a7b85ab2311d0ffc0ffe07ff95ed916cc05e102f102f180bc80c56071501c580e700e73076783d981f140fd707f721fe016b40fe643ec32c000c980acb2bdb95fa109c5206eafca8e9b458787d0abe10c69cafbc2e5044e703bc98f652daa0ba41018077921f4196d457bf074db5f301f7ccb7151180158834c42d6e42a7296340b2851f91f9506246be1ab5b9a0688d5b462d02cf81a7c457586254b7d96e7572307df35ef509343a6e0ba42a6e0fa09a62074da16201f94a58d479d05041d370b564623a1ff81ffc0fff2bb3216d00bec0bee05f7818a40e320e36039e039ec0ed80f6e03e483f7c1fe40b5b02d803fd91fd487da658001930159657682bcba141074fd5e19139c09ca027303bd91d3e8f274787a1268af188b0f1f4d0fa6420022eb89689272e0c4885ea8273576f02002c69c5e46d5b207d3217481dec8e9f424d02c3c186e8d2e434ca1a69193606520653832680cd80cbf0b2bb31d0260c2c18964eb20a42e90a7d0186e9f441f4d04e205eb8f0f846fa311d0ffc0ffe07ff959190a12050a050b0285c0a180e0a038301ca00e540eb307a581e980f5487ae07afa1ec80f6887b60239011d018960c4f032602b2cac90570e2b9115d0d09c0c82aae7c2f23458315c8cae3c3d5e139c09ca027315c740ee2878a43bf2618d0ca006700673034981a54103d443d15cac70f4866a464dd68c83ff03ffc174e0bab02f901798136484be133d0b06976d09fa05038cbdd139c1dc6878c840044e70272809cc077143c521df9111c18634328019c019cc0d26026c2a73081ec1748ac9607a8431235a81976c0f5742b115b2d139c10184372237290d4006a20354835ec0df006ba06f5817a818ccd6f12b7aa138955b42f2c17ae077e426556f082820e8b955c95b780f1490e64290026f9349a895e04b7022180b40079c42282322919668608064d833b827b41001111c04504659a1969196c8c9b064f019400ce20cdf067d8cbcd09b0899e42a722a6d0be0084e635f077144e30281c3eae8650065b019c0ad480b5645abb5a9d1b8e86e446e5234f80d4006a20374035ec0d740deb05e582f5c0bd0077e45df22679171e05ce025202da921cc0d1743c52326c0cd4e1ea08008b566b308b5784e501e29111c2ab908a131a72ad901dc5138c0a072b452272809cc078a43bf2e1e98c74866a43280326c0ce00ce60693040f510f41006425846b08312359a914b6093616b721ab91abe86b043500351c1a9406a906bd81be01aec0dee02f50319937e40f5742b107d5d0ca01bbf434002f5c0b342e6703bf21328974e1a4d0f15040045ab22d5dac9a0f5742b107d5d0ca0067005e582f5c0bd0102643bf22ddd10f4099e45c78129016d48d1743472326c194e066a033e032980980c03715370ab225bec70883d422c3c745d2bc56cfc1ea108683a2e08008b5643ff03ff81ffe55b04537029bc0a700e0f03848395c1cb40eb707a703dd91efe07c243e201f190f9004040203016b80b62064c0565957bd160c2e6b07b9a3a39093405042b0e0c68d09c009ce027303b991dfe8baeabd305d2054d219f119f4867e467f2326c193c06520653834d8199c0cbe034c833682de208de4237230e9ac080ee644e301305abd356da08e08624480c2371d1b948d3e0351036fc1abc0deb16b7017a818cc859402c4016a11ef685a0046302419120e401a634e2e6b2ad903b99138c0a07abaf0a9a433e233ed19fcc8a8464d81940194e06600667819c41a6c0cb6067983368305816f123e616578747212681ee68b0f05d702a690cf88cfa467da19f919fcc8a8464d832780ca00652065381980199e0671069b03338196c0cf3065f01a6419b416f1046f2595d09828c3a63e60275c254416a50b54859ea9e309ce080c2ec782002237d0ffc0ffe07ff9557508a408a6045381be81c7e072903960397d1cd40e6e4739039d91cf4064c0565956611c7684340e5d558244e30281cab08072e45d71564011b638ee16ac8cba465f232fd535e8c9b03290329c1a2e0d36033601a6aa2a41cb9161e38ee0e4489ce071da12680a08046c465d232fd19360ca7068b834d80d3416f12ab922c3c397555b9141c07265f9b872eaab3b55790e5c970f02b1105f00b10399a634e101816cd82f5c0bd42ca345e582e3c6a9ed006947e1cc69e90553c45831525913f40a070282154f51bee071e03a081ff81d3c864c03a1227380e980fff03a4a2b2c0ea00df61979217481d1e554147b390b303d4c1d3885984b284559416d87ff0e9a87ff1540d13f40a07028203a690ffc0fff038f1549c1f5c0fb207d9a3ed80e180e1a03af03d581eee064c2a811c9986fb810050ffc55022a8da20ac1bf4075a03b201da00ed48eda9fdb07fe074f219300e8489ce03a8154411c1607080388838aea324cbc90e9c0e8f080c2371d1a7c0dbf2a8381d1a7f6c11c10c488b1e058f85a6aa79d49687ff953f80f98d4f90e9307fe2a7c22b2c0fa48e9e428254f487ff03e7d1d34b2f90587d496aa4c153aaa76c1658165c047065ab862483ff01f49161e3a7a7992864c0bb0953911f3c8b0f0e9954e1438f22c3c72f553790e828b0f1d7554db46fba2c3c70bd53610e8c8b0f0f5354d543dd22c3c747c3ffca9a420e20f990acb2a67225eca9973fb6967689c62a64a1d41161e3e9e634e54ac42c202c3c1d2c85942a5e82f5c1d0cacd627aa874a859d4ea3a8fc8b5b80b548dbf469f035e817ae0b57474324dc059ac0b7743a5215180b9c0b9a059d4f669901a174864000748458583e6d0b28549b56b72356d0d608d3e06a5036fc1bdc05a6459d40b5a5c303c694df32d161c2c8b0f1bed0400446fa1ff81ffc0fff2a28a10d810dc086f06f9837e81c160708038621c441c4e8e2b0717a1c68100c4b00032602b2c1c2cd46206ff22738a8a40b5647ff9519195448562044f232cd0cb48cb6464d832780ca00d17069b033dc19f606980b8785bc460ec0c3a52db854e98d38406172842d59138c0bae2a2905b2519668cb662472326c0ca00d17069b0335c0d3016f1269184c0824d0df683ff03ff81ffe4f4828e6150901fce07f447f581c501cde0ecb03d803e180fd20faf43ef210051ffc0f9f69da2138009c409c60294014a41e168778474d2fd107b7e3db91ee00fb909ffa86f446f5af5581a7c06a2020b235b81b9404aa080c098f831221ff81ffe53d64645814b80a620a670535019300c90064a07fb81c601cee076a07b503e381fb60fef07d9a3efd18cc86f446f5237ad0dec8d3e035001a881a8e0d6e036081b600dd00d7b036201a841afe0dca06bb01f49a78c8562027081388138c0528079323c390ef4d3d929eea1748a4d60e9e45aba1ff8a618046e446f30d7c1e8e846029b2822bc98a2896e18a623cd909894d020ffc507d074f34c307a3c1ff80b1053bf1f9707fe07ff94bc41fee0718073b81da81ed40f8e07ed83fbc1f668fbf69e201de9138c07fe29da07d283ff14ee50b100fcb43e921ff80ac453b44294014a4a27105f20ffc07d269da21380a7652ee64673488672ec2daa093407fe02b10ebe109c204e2029483c991e1cd39e45070282c1e6c8f47697e05c3c86be526b023734d9446f4237d0ffc533d29be14e1d2e1e8d17468d34bf01936065007a3a32e80cc4046e446f34e241e6cb838022c94d6023c412a4144f4a8a0ffc435f2935811b911bcd365045783cd909520a272951536f83ff0174886be526b02372237908c008af29b283cd909520a2729b383d1da61886d8436d234f81a940d7e06c314a784b7028ee9a74237d1ffe3838022c94d6008f0866057f0a326c17fc0cf6033e029ec2a7410011ffe044602308205919348c9b0657032cc087c227a16ae84a905138c6510d9286ca46cb234f80d4006a206c381b080dd2314c427a22e68170e2eee16ae862443ff0296c0a602d6e46ada1ab91abc8d5f4358234f80d4006a206a3835281adc06c1036c01ba01af606c40350835fc1b940d7606f714c301e8e896e2628b41f50ba404c420be149ac1f96846e446f21180115e314c44f922e680c2804e945dda3199181613d2a5f8170f2935811b911bc859402310231c115e48c4464d819f01a5c054e461d214f2572c345d1a34868e464d81940194e0cba03310329808dcd2b611bd0fff293003eb81f640fb6070d01cc00ebc0f5607bb83ea9a53a85d20d4822eb82e1e97f8468ba34690d1ca33844e70326c0ca00ca70270813880a500a4b065d01988194c0f1b43c134a980e92846e446f349c008c052b6079f225b8147652b256b72356d0d5c8d5e469f01a800d440d6e036201a841afe3c8f44c5a12a4274c100111be84620463c8c08200210051ffe096e051d85a104f2252a24254812a81e5ebeae082d0fff03a4a3ffc91ca73a212dc0a3b04c5a14d995c835be1ffe07cc47ff948850ac404e0027081388138c052802948292c1e3687824775305f01f5685880e4cb49ac0e92d27002fa02d5da4e68a5b049b0b5b91ab686ae46af234f80d4006a206b701aa41af60dca0d40a12e0349a89a613172299452b8b2856acc3ffc141c0a0b0797a69f479f432e9197c8cbf464d81948194e0c9a068b819f80d343d840c390acb28f4948b1139c176105aba1891a47a8bf202fd018c00c620e37039f01f851f4ed22142b1014a00a52417c07e7343e89f3e86a206d981d410b28057242b8222bc0a7808de42a725aa065f548e91cbcad5ba443523747cf3476a910d48d1a44284e2a45f0e1703d483ae80f74416c878d328f0b9b1080218254879a440522144e303bdc1dce0dff03b903bbc1c8c41829fdb4cbf9e8d0ef344e350e087d385d841cbc0748424d148441dce0dff075301dc81dde4fed60b6c16684e3134c4a3e08c9b28fe0385c0f520eba07cf147ec1f368594205aa16200de88dee469f035281b7e06b016b705aaa8604bda82730272a814418911ab686b0469f035281b7e0dee02d322cec836410011974066a0237223790982cc72098105d228f1a1f851f4e970f52592338a8eb227382ec251d918d1a3eed1f3c970f519c21388bb4c1eb10f52b28f4673173428e714741138c0bae03d4c862a59da1dca0b341f45175c3bce0802847043ff03ff81ffe0ab228d7a2098104e0873043b0120009020e1a438a238b80e308e37286781930a3640dff44e3146cd175d43fea1ea385e139c43c702f525fd83ff03ff81ffe518107d703ebd1f640fb347db01cc00ebc0f5607bb82b280c980fff03e6346492e1e8d17468d2326c0ca00cba0331060b099928fff2472874987ff943d5353404e0027081388138c0eea68c312f459992b27299290fff050581d251e7cb2729993047043ff03ff8a19e516e447f023fc1cde873a073ba1cf80c980e5e68b90b56e87ac1748175c31a344e70e468200a2d5d0ffc0ffe28ac214e814ec0f4f03e083e191f160f8e43e5019300f74d15b616612d052118b5ba1dce973204e350f583ff03ff8a292875a03b203b2d0ed0076a476d01930a298c3141d750ea644e3143f875d41ff8a1bcd12007fb83da81fb650cb6898214a00ffc07d243ff144e40b100fcb663f506483ff05c3d1a2e8d1a464d819401974066228918e9e83ff01f49a25850579f3b170f468ba346919360650065d0198830584bb943ff123940b103f2e08e08624432614439163e063203f601fc011f7445a1394c8ae1f3cd110287aa1380138c4bc01ddf173444e71235a87ea3dbc0f52b28f2883225ec175c4cbf9b79077244e7144010ba434b16111cceda65fcd09a7cc171385d750f5a871343d0496543da0ea0858807e7331fa64843e9d997f38920ba417f607d3a3bdd2e1e89ce068ba346919360650065d01988305850e528130beb82c403f3991ca1d42a1969761947f07d1665fcff583ff03ff81fce07f447f581ec00fd250d06869a1380139d38aa17ce401c4b6fd0a987ff3d2f83ff03ff8158e05640fe907fe280a05d84a172d0bd432603f2d0fa4d0c143ff5060a63f50bea45fa305d4d7c1ffa832c1ff81ffc07f445f3d0a583ff03ff8a14407f46852a1748a1528dca4351037ac803884e004e7013981394502a0ef10ffe080c01de1138d38aa7a5884e204e34fff83ff11504634e505507e5b418d09c004e10271027180a500f26478721de9a0d007d243ff141e514b60a6616b72356d0d5c8d5e46afa3a791a7c06a003510351c64e40d6e036201a841afe0d7607a3a25b898a2bc8f5cc484e983ff05f11301486a206dfa37191ade0d3e06a5035c80d980e9e593903d1d14160a3b04b7106083ff0174898fc07d266480e9e83ff01f49a0ae970f468ba346919360650065d01988305848e51d3d07fe265f87d283123057d12f609c62820941105e4685d228232b5b9a0688d5b462d10c191a7d15d696fa0bd7a055504242e9502ca431502c831222cfc167c503b1791a14d0bb8c17489a62502c281a140bd9c92cc90996d062456b721ac11a940dee20d94b7d078d3219a5a2c139813944d5a665f81e0590cc3c6a08e08dd746edb406d1a7c0d47059f8356c0dc4090656b7173986eba376d1a7c0d4706ad81b885adc16a615d44ffc42700138409c409c60bb0818910ffc0ffe27ff81fd10ef48f26478722ce89ca20b5762a08c69c9d0739ce1ffc4fed4c33381f803907fe07ff13fd916740fe727f787f48bb0cff4a7a307d187ff13e6d12f64fec67f68f4b10ba53d260c99057e08008b57431221ff81ffc07f467290c69c1d3c849a27cfa1a881b6606dc03e933e752e1e8ba605d50345d0d188d1a43472326c193c06500653832e81a560d2e034b019880d380ca6046f211b92de208af023013e0430148dbf469f01bd09f46059427d882ddd0a8c058143040309818540c36463323d1d18ce08c71f568600846fa18910ffc053e02ba22fdc18160c0e061b231991e6c8c7a022c84fcc60dc100111be845a045bb23b86af0b5ba52741ff89e8c1f4a0ffc4f8027c2077a846fa1ff81ffc0fff068ba3469193606500659832e80d0806620563060b008a0845143a42237908dc8484707307fe03e922eba7a344d816b742d5d1ffc05e827aaa17489ee407785ba682ddd1b9486a206f58e07c9c51007216ae864c20afb1504634e0b7742a302e680b9c4f66429a02f5e3b9c100508e0889a0c0525f111b7e86a2069f01b700d500da702c0a158109280857044b2272a3c6418917a58864c18d38bc8d0a680a5a0c05236fd0bd40d3e209c163da7a30f9f842f92bf91eb42d5d0ffc0ffe07ff934709c920ff7038c039dc0ed40f6a07c703f6c1fde07f447d9a3f2d1f7e8ac7059d016209ca4454118d393bac0ef4cf26679402efd16d617820dd0ad9d97350b57431221ff80b2805a646dfa1b811a7c06a0034f0356c1b9c06f406d913c0416ee8b8f02a313c381e1ccf1005ed8c66863d03099aab41ff890cc43f761eea74ec1e4c86081b8c81745098289760e63ad54c7a3c100508e087fe029f02f681e1cc8660c31a61688c0c06500c1603cd919640c0e02ba21178117c0906420b2246c108d221a0ffc0e9e424d016500b4cc23706dfa1b810dc28d3e035001a881ae40da706db01bd01bde0db206eb035bc9d3089cb027203c391e4ccec0429f02d5d0c488bcb02f602e2818cc8574463d022bc11bc865e432811089146e163844d7469585aba189116ee854602f7231c818ce4eb4046f222bc0ae88aa615770c47465d21979197e8c9b03280329c0cc00671069b032d819e6069a0b78818b10c3886402df90401423822d5d1134137005bba2e680a8c058142b021252060c2d5d9d1a92ff423822d5d1734054602e7016050ac0849428ab0b576740b3a0c16eece63429602f680994161a422509be825c04494b0d42d5d0c4887fe0793339c19cea852c05ed02ddd17b60c6646130c8a85abb39c817b42dde08e0ce6916af047045aba1ff81e1cce62273182ddd0a8c128445cf858690ac084940b03053e9cb9040043ff0283814160f3660668f478200a2d5d11340b8b05c50262d131e85744215020e8435c189114d606480325031990de88d3e06df816505a743ff81ffe4e3b432603f9c1fd60714073783b2c0f600f8603f483ebd17cef4b21ffc0fff271203f9c1fd60714073783b2c0f600f8603f483ebd0fbcbd2c42b2138a9139d34461ffc40000ef104e604e503c2d90cc1e4608e08b57431223ffc9c1a8b1e058f816440ec807c103f601fc01f5c8fc747dda2b2c0b1005a646dfa34f81b4e0dc70f3f905b85aba18911ffe4de545f902fcc0bf40fb647e721f8515960b3a02c401d419bde8cbe42ca019480b4c867e06dfa1b811a7c06a006db036c80afc857042a0814f054d4126808dc88de4230022bc0b280aff42b9236d91a7c1b620802847045aba3ffc9a3a4dbd420a020a8115408ab0457023f80e60873a03992399d1c8c8acb059d13704878c859402c4016991b7e86e0469f01a801b6c0dc706d902bf915fe857245cf02e1c5bbc13981394072464330e4ba664a2b2c2ec2047043123362d9b3e8a1b050f01d681e9e0f5b43d6330ec1674058808b0b36a41e2cc8662ed90b5746dfa1b891a7c0d4706bd0376c13768beb42e71a96a6cd935cc9b184d8a6347070a26c8a14d009cc09ca25a0a1e010f18c86a57fcc97498d1b0b70969ccb4156ce86e8a6b9c4c0a59a4b3b85aba1c381d7e07dc42c402f5c170c4d204d4ab2e190b9c2d6e43572357d0d6086a006a3835281af60d7606f710e6836925bc201b414d014b405320273027289a40cd6a26b3b2d0c6ffc3a990ea8c8661d574a3f0be232ced301486a206dfa36281a7c06f426989356990d0849a9ab10f1e64330f07859d0100116accd464c31a19400d3816f126a50130509808947025206635002c19b10ca4069902f54d38877d2c64c08dc8460269b013010cd4866c464d819481a6c069902f505bc42c9286080c39062444af0257c1df6bdf613ef0b56464d2327d194c8c9b03280329c0cd40d2e034e01a38098096f1030e230e90b98319e16d50eeb4783321983c74273a67ec2d590ac4233811180b3200a9c8b6a5cbb22dfc1934c026193f0ffe07ff83f9c0e280e6f076581ec01f0d2f5a08e0862447ff933f5163e076403e081fb011f60fae47dda2b2cb0d4100508e08fff2676a1050105408fe039821ce80e648e67456590b301674059425edb20a8200a2d5d99928acb0bb09337d0a740a760385010380f7c8f7a459d0165214a411c185984cd743ad023e81eb687ac459d161a8200a2d5d6414c30445db82ecc104c0e1f438722ddd1674059406e3a59142d343ffc1f640e1a03af03d581eee0fab47d5216201594726615d44c7e1d7a095d49920071e074783ff81d34874625dca1930994807426640931ac990604c04260b2c841bee07500bb08c7e51d0c8acb02734c07823823ffc139c4c9a4240838691c5c0e37038722b2e26043ffc0e92874e03a801d3015972ee21ffe0749456581d3a18241001093448b4245f92f6908dc88de464d8231808c8067c06971233c40b419a9630b31c23058a9f4460bb81c864d2327d194c8c9b03280329c1a5c069c034705bc6527c11b911bc884b020c881683362731d0ca40c17034c861c8623a31e818940646030507b24891c48a8030e234b91a5e8699464d832780ca40c9a068b833380cd84bbb42b092f6898988ffe25dca193074d425b81314898e425491ab2040530e9989289ce97734c4003ff01de9098084c1659087e441e1c89c71e4d04e604e501d091d0cb87a1d0f4b490ee54c0403a301ff81ffc0fff261503eb81f5e8fb207d9a3ed81c34073003af03ddc40f63baa080087fe07ff037dc98240fe703fa23fac1cde0ecb07c301fa47a5887785ba686a55098084c15c13216f09642200902a207e4825441ff80e9c4c0d07fb83e3a604c1d300e3c07500747cc0583ff03a790e98071e2301074a823821ff81ffc0fff074792fd909000481070d21c511c5c0718471b90f6c38741ff81ffe4bec611181c781d3c874943a701d400e992ee20e3c0ffe074d21d181ffe074943a812ee565ee874e0238218918608c2cc058f02c7c0ec842810b4d046e446f2231808c923120fd20faf600e2f4b12dbe406208028fff25e003eb80f048f1b47d523cf939329e69051d825b82daa15fd4891812a86abc26fe08e08624618222c7c83d03eee08a2b9e708a107fe1d3d0ffe21820e9a85594a3fa5d40bc8d634e1c620ef904004ff0217580ba80d174346234690d1ca338963f0c2f967705620447118e970f486500335232d81a0e0c9b044fa156910f40a87200d0470437432e50374c11c10de28de6469f01a881ab606e102d4a16a9167e5d3a0fc48f2a658a078984e54b7d831223199167c592616ae859402d5236fd1a7c0d7206bd01bd096eb18fa16aec5410c05236fd1a7c463e46b901bd00b9c439a0a64c8120f24ca269037059402d5236fd1a7c0d7206bd01bd25b4c139a5b0c2d5d0bd00bd705bba1e190b9c4a260873079283c322728944c1e4a96061f420cd48cd7464d81941115c25985b542c1d7b2424192eab292216ae862442f4017a816ee8c66459f4b4b85aba16d816e42efa16ae8b9a818504e604e503bf990cc3c5a17ae1e065990a93a0e02c8661c0d040145aba14e814ec070a25838f7a872303bdc1dce077206ff83bba0afc257c26041dd10ef88e46077b83b9c0ee40dff075303bb81dec4b0d251fc182a51f8f9a82fb038d81cf6076c03e4928fc3f04100130b7121219360c9e03280329c19660cde067901a440ce40694065346d182b108ce258542ce80b5296444b1e21840d03c1588446023385f3135d2177e260b0d1e4189130148dbf469f42ce85830a024947e3efa10be485115738ae1c95d4342c25770917495e0aaea65792193095b0344395e307fe95cd09ce95df0fff349f0acb5cd30e16421a0df68633232183114174855d487fe2571850403e942fdc2ba41a886cb43ffc0c980bb305db82ee8139c4adb45659a4f96a392b6048bb2b5a0fa284340e9d4ad457318e1787ff8693d95a0c34b1d75040045aba2ddd1b8e8dca469f01a880d920dbf06af037ac68584a911a218c69d160c4aa3070b03e980f9c07d46548227e8141c0a0b03a423cb90f3c843202180b89c102c864e4328a16500b100c9e0329016a11f36868903430166811940c1a6091043495434a3f1c370df603a8a3a7c1d2e4a905d7a227e814160c9a464fa3a2919360650252ea30681a5cb33e6886b5ba0800ca7807d301f380f5207d458d3a1d210864043002820205919348c9f46532326c0ca00ca7069701a700d1c05880b789293c7cdc10d075e88c9a464fa3299193606500653834b80d38068e03a30c69d5adc4a5c6431a140808e0862443a2216500bd405a84633216800c8841ce120d05881d2d0b564623b295917dc0bef061b8ffa83a8a3a5c2de2061c42c41290474b528fc3f15290430e411c11abc06e102d5216a5165ca5da18cc8d5b459d964683ff0325c0c981ff238c4c81216acc4b020334860427002738139404e605ab2311d55d44a2345b302d9c0bc40bc602f2018a818ac0e2a039c03bc90fa0c69f03c321e49944c8bae500d463a63340194234b4100116acca08449d024ec0df80e3e03ac01d880ea4875c650a825f970a92852140c1d0212fc866c4329032f8941c1d02146e5bf208dc8b16076da2eb88c6888c6905908df4623b27750a140a160286038280e500f4b07b58312c0ee287a843bf21e29623e2f73155c83a2d08dcc9ec4b9587f812f5c87b844a38162856963d6a0800c63a5c3d219400cd486700673034981936103d464d021e8102c8444042584d885ab2311d935885b405f702fbc0c500719039e02d6c0b600ef64793a3e991e1ec9cc4527aa1ca4e48e9fa31d31b7061bc28189376046e446f3270c0b101f9a118c0464246222c5819360ffa469702eb861bc100119748cbb432f2326c193c0650064d019800ce20d27066f81a48196c0cf38da30400446fb267d081208a6039121cb91c8e8e4a471da1268140c29f811bd08df64baa1c401efc08e6047503bb91e3e878443e723a5d09340a0617b9811b911bcaf80420022d5908c84979443d01068128e0b1603f8a5fd03092b87a4ca1819400cd48cda43380326c194e0d17067f471195a5840193fc0180b30ed496f92bf48662479925c1910924ee910a3e6e0800880f06ff238590e00870246fb21268140c16c94659a32d919360650068b8335dae64237d90da849a24a181e051df48ede477f828180b100f0757b9811b911bc88c6023202c5891888789464d82eb80cf80d2e245a1233c70382ae544850478856792261921e48f317c12281890cc29995ae90a7e008dc88de649527f810ba80d174346234690d1c998d464d832780ca00ca704a3b810820022d591ffe463a5c3d219400cd48cd6466d232d80ce00ce60679834981a540c9b064f0329c19340cf7067f124450b583885053dc6049b57916c64624100116ac8a6f029c010180b620ee647b9a2818162c0f9645d702a690cf88cfb467f322a119360650065381980199e0671069b032d819e60cda0b78c86ba4788a6683ba52298162c077c42821238d2e1e8d17468d2326c0ca00cba0331011b97d58237a08008b56645a122fc08dc88de44630119091888c9b033e034b8919e198d040b22da9193e8650034e05bc62584100111be841a022c02a6908f085760663a1871194e0d3a2de30400446fa32680cc0383a102d0b56465d232fd3d928c9b0653832381a2e0d36034d112c05b542d590b580544060b922a01534a58d465fa7b25194e0c8e034d061c833e2cbf433f4100111be8a061ae90a7e008dc88de4463011907d5804784ff00116033b6e1ea1e348edf478b82818162c0588079523c79175c1863624221940182e0cb214d7811b9118c04640447963882c507d4820022d5990e4487445030a7e06ba436034237223790b5805d4045b9187d7048846133b7077642c5077c828210d7d2e1e8d1758d1198d83a123a3a43551f302605218d140e0e874743261684df2982c646b0b160ea30a0705d73203a427b2154697034b616cf9215c903a2da00777480083a92219c3a05214490428740421a075c874da10d03e84100116acc826449d024ec093c075803b101d981dac481703a9227180eb88b160623a3b6d140e0bae0b2ba19a919ac866c464d832780ca40d36066f81a642de20c3a430e320b10c14482b0c5905880ec10c474635818d8133c0bd71d4f481a42710271853b2c81b02002237d903a48068ff30400640588df85eb8786a3fb1203d1de4c7f8031222fad1bae8d3e037a01650210908f6080088df64041200d081208eb023b47b982002237d101e08ee0477c7bfa3fc83bb80ee247fa21e331fe489c88ef622600774877330f19840a44cb2031040045ab225ec8f8a8a6f029c0383c1cae0f4b07bf03e1c1f1e040602d891cdc1f2c8a0721e323dcd0ba40a9a433e233ed0cfc8cfe464d819400ca40ca703300333c0ce20d36065b033cc0d320cda0c1605bc42cae861c580db1f1c096c96fc451b826bcb1c4305813d7108a11bec7bd23dba23b811de0e2a038c9180870b4237d11d60476039c01cf08c041cba8f6285d2058b10f191fe68bae0fa146ab239b91cd58eac0bd723680100116ac8c4761e3316f08f0e478f45f702fbc0bf00ffa47d323c3d0fcc8c37469721a6519360652064d01a200cd804c142602251c102c8a8a04258af2a3b9a1ea155731df68624c56a62b4834f80de8439a0c488b3a02f510c498aea8d3e037a031990a4028a98c7d0b5742c4118f91d168f5a45cd017388aec112523a2079c82002237d0ffc0ffe07ff918080f0287d44c31a61680ca0182c065b033cc1a14069c056305bc408a28450443d821e808f08887048f8205914ac8c9a44cdb5ee85aba1fb80fe28a0702c4118f9878c8bd703e723a5d1f8c8b9a02e7116f00934112522bb01e851476326144dfa132908920d73435d21a800d4406ac0362035fc11aec1d6878cc4f338c50400446fa2d598e1287ee0473023a80fe28f1f450381620632607ce45eb83a5d1f8c8784424d0618d3286387a4237223790ca0066a466d211900ce00c9b0653840191a2e0cfe043d0251c08340a9a42a2015d816d48c37430e22df80a4c13468da00bd702002237d16ac8c4743ff11ba90a140a16028603dac08e80c4f03bf21e2970f4c6cc631d219a90b5804a403280326c0ce00d2a064d013390be4087a14d83972820022d59188ec6af45f702fbc16b605b007fd23c9d1e1e8c3754fa118e91a5c8650064d832d80cc406700673033cc1a4c0d2a064d0e215b684c47c140e07d447fd45ec846fa311d0ffc0fff2357a1428142c050c02390312c0efc878a631d2e1e90ca0066a4338033981a4c0c9b02f3032681a2e04d044cf221e83f221006422204d8a30103c6963fa1f52252a2d5e16ac8c4742d901788178c05e403150315816be469f05eb91a783c34281874dca019185e466d234b219408c74079242ca468fa31e08df846fa32e90cbc8c9b03280198231dc2d5d8c7cc686211e85f198b7805ce21892449632ac18910b340b3a059f03f29159e0e9b424d0c13c1e8c8a3b2338234f81bae17c642f5116f018ccb261437b213291a8e35da1ae40d7a02653261848d812608cca4668232f8792a31d228dc11169f0a08e08b2e05a502a9c120cc31235050b57631f21f418ca4423d09b785f198b7805ce0db3315a4099410c121cd059a059d03f29159e0e9b4463011b9609e0cba465f2326c0ca40ccf068581a200cd80566026022bbd151412da0bd01a955b1906621052463782002327c19aec0f211be8662033817f382002237d16ac893a049d812780df80e3e03ac01d881d4e897f43352335919360c9e03300337c08f0887b028904ce846fa311d0ffc0fff1ae90e1e93058047843352335919ae8512064d832780ca00c9a069b0199019be0692067985c3072dc8a56463505e684a30fff8260c2a69084c205a0802847062601132489e4897b04e3021a88bd88826021b021cc10ec06fa071d30f1938c486e4435001b5087a08b3a20ad44e962b181db80e380e7e22de11791140c1d4616ae862462d902f5c0bd005ea03c4a6a55171e0b9b05cd017387038182c22e722cfc167c0c6646f725d551a9406b05add06246189315a48aea8d3e06d381bd02c928560487303199147c0886079523d2970f4c5b104af96568312235e91af68d3e0350037a80bd40c66459f115d61835168c3a8c100170f4888b03352335d19360650064d019c41a4e0cb606798dabc70aa113a11be847045aba189109340bd703c4a16201f9ec57607a5315fd167e0b3e2243017a0177c8b8f02e70e0700bd40c66437b237b91a8e0d4a06bb01ac0099409064483811e1118c046e4f2390ff0795418910bd4431262baa34f80de80def0633228f8ddfce4b51eec18918ad48a5b16b721ab90d6086a006a501be01bdc1bbf18cd0dbf86950d7246bb234f81a8e0dbf06afc3548200a2d5d89e61c62449f8128009420dfa071f8104017ae05ea03aa22c588a8245524503074183123151830148dbf469f01bd018cc8b3e03a0a12688a2e453a0ec3092f229121d05167445170ec30d7a46bda34f80d400dbf03570b5b8c05411c10c48c4f7046f222bc8a44180a46dfa1b811a7c06a003540356c1b4e06f4035903199183c1649452b814840a4005941fa68906852d8b5b9126c09bb06ada4dbc2a7e11d7469f02a9c1b7e169a15d44508452d829985adc8936035721a800d580d7b03620235c89ee09f211ee0eaf8312260292f888dbf4351034f81b140d7a037a0319989ee23dc023723abd08c00506060f91628f238e4b41d56c3fc1d5f44df0c4944ef89d50df6071dc3c6821b01be81c748dff45dd43c6a27202fad81708b16038e039fa1e34189189a4077c4753071890dc88dca58d3a1a800d44061e037c037ac0bd40c66459f054290a42322a16ae8bba05d982edc0edc0b7761028371d1a7d0cfa0ba40beb62629130e1e3410d889821c720df40e7e458b40b8861790ef10b340b3f059d02cf8879643db2243112c50ba40bae21dda1c881bfc5bbe872f12b2188e861c461d2182a0b7c100111bec47222442202811ce0dfe470f22718140e449f224202f5c3804305c0a88448e0b64a12680a54061c469721a6519360652032e01a200cd80af34b2ba2598467432cd196c8c9b0328034d80d307592878cc35d88b506244b6b86e882002237d188ec3f74c1bb0f750c1406500e63819c00d3804c143162dc65144c0c6b0437010e02684100111be88a7022a01c891ccc89c6050391191182e446605eb8e47a1eeaa9ae22ec15e10d108689464d832781a5c0d373ac943f761f6011b871dc11c116ae862442f5031990de88dea46f5a1bd91bdc8d3e035001a881a8e0d4a035881b601af60dae06e5035d80d600ace04832b5b817960bd702f40241c165c04ca05bba2e3c0b9c44352219a281e06041388138d02ea11bec40b03bb23b79883829f403a1310a83ad411e2188ec41f0463011b90cbc9ec9432803128188e8cf3034e169f828c028dc13763b7e11be8742424d1103117ee43ec046f211b9115e08c602bb02b9d08f0853c03302663854d4f79046fc237d6e06182c023c30fed87ea43dd074323c1d64e408c6077da11b963260efa451d89bb94d790fdc1d0c9e481e0f1d3b16681837a1f8260dd0ca0066e033843ea874323c1d118c046e465d25c41ea54c8d46e3204c90260a2679133e9cc75fff0287c10ee060a048d211783ccc74ec397260de080284704312210d810e60876037d10f1987a086a006f5106c85aba1b380da82f7a45cd8abea1e2a10d80df443c645d9c33c9736b1a3a1df2217c086807412102838ec1becb9a6862842055d3543b95f71072206ff320a85aba18910ba4434942a8017a886a6435a21d0a34f81b7e05e8055382ef90b508b9a052d8b5b90d5c86b04350035280df00dee2c49062443540356c1b4e0dc7037a037bc18cc8c7a21caa10d010d41d0a08e08b5761b022e3c17360b9a0b60015812c928886028c014840a40090649d92241c108c0bd712bd10d9086fa8dfe438130d84703d0dd882ac877044ff816200e84c21f0eed040047ff8281c2d189cc71b81819400982982c032c032d819e6069c022725bc4105e043e44cd8a568391239391c948a07661105e8177d049a0282429685aba2db816e62efa0dd086e9469f01a881ab606e116b7434aa1a7234f8867cc314421a433f86e384061862884340e830aa70b514339421a021a886748bb3219e10cfd1a7c0dc703a0901883a084061842cc69e0802882621010dff86250401423822d5d863a8826021b01be808f81056491a81b511b548dff43500351c138c0a070372037c817ae05e82188a1c0516ee9bbf45c7814806b96381a16aec31245d982edc86280b7746e3ac69d1a7d085a1bf40e3f860943060312217a00bd40c66437a237a91a7c06a0037401b5036cc2efa0c488c5a8605097b2166415fa17c817a085cc8d3e06ad8369c5adc1b66217897c482f410b9985de8d3e08412369c0dc29b66035101ba45df411c185cc8d3e06ad8366c1b4e0906429084520b24c2d5d0dd00bbe45b986d991b54936f46a3814841be46efe08028b574312214e814ec05b605b903b9d177c89c603742bfe81a7c0f7a46d381bd0842c100516ae897b04e710795156442132142a29cc0a740a76053b81c281cb60f4f03e08103808222ff92145018911d1e850402ca01620852887be45a582cf864e40f3b4b6b811c10c48889a06a781b240da406d806df85abd17ae05ea0221231992118091706f5214d90d400a3b035481b505fec1e320800c19b11bf089a2145a34f81a9e06d206df85abd21040bd708850da7157709fa050583a3d1e76b2725fef04704312309fd163f07a220309a911b7f040145abb08548460893e049f812800942072103ad0206c08200b7318c1a174884ba8b3f059d02cf80ec28741424d0141064e40eaf4505909851a7c0d57046bc260844d40d086c38377c185627da83e089ab2126a24d80b28423702d4236fd0dc28d3e0351035e81b8e0d6f05eb9040205d422682a1416a709b7854fc23ae8aa7211b82f5c8174c23e469f036fc0b508a66819d0d7a82010dd746eda34f81a8e0d5b037142318353235391a7c06a206ad81b845adc16a208e0c21e472b023e82c348b4b059d03d6d844632f74b62a406135221b2613f40a0b03a323ce90934c9ca6306901846e3a37291a7c06a206f58423483d2586a0802c20c08e1047043122138409c44201458f90802104420980900318345d9908097d10ca3c6306901846e521a881bd6423683fe8bd70f0104014238307a083f28826023e161a8238307d50eb408fa2c35047058c1b07c083da88f72c35040145aba24fc8b0440611b8e950a469f024d889ec11c10ec808fb2c3541df20eda3eed83c005881f8f32544aeb07ac42c403d6d651e95d6630685d220e923de95ff4856202948293882f8bfde8314058820e6a14112bc4145029b4100508e0862442ca106305f422578480c21cc80e1c07dc424d0c9c81b8e86e446e52372d0dcc8f3f469f01a800d440d4706a50282c0d9206d206df81b101abc06d006f581b000d482d6e02a9016a10bd40c66451f01680190c053644832245c0a2805584274829f82d6027ce805e3e13023722379116e045a040b2109808c2047843302bf8519360ad6033e0a9a875faebe03a0c13880a520a4e02c402f5c1e0c8f0742b1417c8775a158882dc852905270be0916ac8c4742a102a6d5f12067c430e230e919360c1703050345c1a6cf4ba0bf818b25990a3ce0ee889ce080c237290d440deb190440b58775a1dd10ac4320a4270088c04670be36634e4156437a237b91a7c0d4a06df81ac05adc5c92817c41361791a14d014b409ce075301d090934050402f502d5d0c488c6642f402ddd0ee8baf8058783bad30148b3e06dfa34f81bde41380b6001dd964e41dc218cc8b575454905b83122174817ae05e802f502fa881748c66607885f110d440d4e06b781b7081b4840145aba2cf830148dbf469f01aa01af40da706f79042820300b7743ba26efd17340b9b0b60014840ac0877049d9227fc10ae058103a121dd909340b0f64e5040145aba24f8127e04a0040d8104016e60ea6482321001113407414435812680a080b0f04c5214b0141c0a0b04dd81d591d5ec0cd1d57040145aba296c5adc893606ada1ab91a7c06a006df81aa41af606d4037c10369167c05a6464522a9c228491d7449f812804ddc2d5d81a4c0d445b981d0575f0411a203040bf0ee90eeb475f90188353035b810d6262a0a2005191e5b25bc51a6c869c464d8194019740c9f1c1c21f782f51649842b889682820742a05b0eeb8270013885e468bd7076f21d5080c4375d5b3a405a75f01d0a159e059403dd101fc815c2f2358d3c01d8200a11c10c488b0602c40c8290ee8874847cda406109340dc74372237291b968d3e035001a881a8e06c906df81ab00d880d5e03600b5b80b50859a182781e7914160bd702f501e0518cc84e22012032180b40053644832145009d204fa44f9a216c46bc13a44f9c25ec138c320a47cd21d2109340b5745eb817a080d487814d4aa1b911b94a6f902e701a800d440f1a46bd81ae88734100111be8b5645aba311d0c4887fe05e582f5c0bd005ea03c0a2ddd18cca6f90c31a6168171e0c7a0328019b80ce00cf303400341c1a54069c02648b99c17cc16f103162289814ac9a6b42682251c0948087b05b5211e11a2e868e42230124019360ca702ae219a8194c04c0442708168369236991a7c06a006ad81b805adc403e19348c9f46532326c0ca00ca7069701a700d1cf832193606507e650624451f014800a42064413c78542820301dd21ffc0fe607f50389c1cdc0eca07af81f081f0c07e81d7b01fd947ac32f91e648ebdc7a5885d21ffb01de180008b5647ff0159076928f9f43ef216b15274dd340bd06a560cd4866c464d819481a2e0d36034c85bc5e4243ff820308bb305db83a691b8e86e446e52372d0dcc8f9f424d0ebe01a7c06a003510351c1a943d1a03ef2352c0d6206b406b701b041b1606c9036c036e80ddc06a903560359c0d6c0d7b036201b500df00d5e035d01b001b5e06a41ee0015907dc83f4504c5243981ffc079145eb8100508e0862447ff017a87eda8c66452d8fde912ac04165fca8fe940fc88ace193901e897f588aae1ef5a15c9120efea208e0857145732166413be0906423409f2846fa11c11ffc05a10547032290ac08abb43040185008900aa6055381e89120cbf830ae908df423823ff8162e85a10547032290ac08abb4304018500af40448055302a9c0f4489064573a241c17ee2fe1061ba11e10d3484620653832fc2374100508e08ffe03cd213a4095cbdc6040b81e8913e489f342490185046bc10050c488ffe02f5031997ea805365fab81e6909d20c0f0257228bd7b8c04210483816640f448ae75ef5a15d115ec27ca080289561fa6041682382189114ae052103220241923de12b523af04014238214d90a280906422402d1c8a542619f98c3ff814160a0e03d121e696a648cba465fa326c194e0d17069b01a682e1ef21219148bd705a301328d26c34b8e5c410051ffc3f031d7c01f797e40079a5f7d81f91162e0ace193901e8912e40416453f0588c2b8c10051ffc3f18020b225bc12e407915ee307a2846fa11c11ffc082e053f0108910ee0440043f83c2d120c891b1e9801e455ed208de422c811e1205a8660422210b48200a3ff809c204e203c8a3c2d12de3d33082d062447ff017a818cc94a91f7681f7975f084e1027101e451e16896e051394a78238215907bea05a10483252b01914bd30030a097a8200a11c11ffc0f9f45878fac07d5284600214811b9082c8cba465f232fd10760c9b03290329c7c860c9a068b834d80cfc069a1dcba5bc420308c3a430e2371d0dc88dca46e5a2fdc7b082e561ea5034f80d4006a206a381f790f3487e4436081be01bd606c01efa8279d120c846a09d505d21f21bb9784230e0e040b4237d569688c6707504014238218911ffc3e3d020b220b81076041e1f218ee5d20308bb305db8261c1b8e86e446e52372d1a7c06a003510351c0d8206c9036c036e80ddc0d7b036201b380da806f8035d037ac0d800daf1f3481f91162e0ace02a50c9c80ae28ae643d1216640b30090646332303d0a420bd704f92c5311e1684ee0643013880a6cbaf8049301f797b9815821ffc261a031223ff875f007de45eb817a81e168c664873016840f22be5603cd213a47b8c07a2451f09f28200211c11ffc3df50a54824191914891b0304018505ed207a24275011b9118e09e7440b22fdc7a62326a1ffc381f46f5a1a881b9410187a5f040147ff010a8085008561f15a14b8703e8dea46f5a1a800d440d7b06e5040607a5884e104df87919dcba4061176604c406e3a1b911b948dcb469f01a800d440d47036081b601b740d7b036201b500de006f8035d037ac0d800daf7c170cba465fa326c194e0d17069b01a682de2c1da08e0862447ff0f770120c890702cc8f7ad17ae0f0b42710ebe00fbcb9ec03c8af7d40f3484e91ee301e8913ec861420d90624428a013c509e884ea4303031990c280a3e02d08c8a846fa3ff80fc88b170567015c917ee2fe1023c2231808dc8cbf4f64a329c191c7b620c488ffe1ee60f7140fc8b27203d12147862988c2b464301580137e07de45eb895e9d7c43ff80ac807de5d7c2138422481e460a32f3161ffc3dc103ef2ebddd7c4168891dc22bded8c1a850d4886a206a5037ac0dccf6ce1abc86b04351035281b940dee080c0e07ddcbc100508e08ffe1ec1a20e81f3e84164587810a411bc8cba465f232fd193606520653832681a2e0d36033f01a682e1e16f1030e230e90c102e561ea501e690fc8845e04832f6100fbc85641ea3a36d91b6e8d3e03500375c0dc80dea080c0e07c5f5cf5685ab4100508e08b5647ff03e7d161e3d43046f2105919748cbe465fa326c0ca40ca7064d0345c1a6c067e034d05c3c2de2061c461d218205cac079a422f024197a9407e442348f558703e3b97480c21b910d400db71ea381f790ac40a9b5cbb02e5c5b543ff80de88deb469f01a881adc0dca080c0f4b1131c84e104b7879185ab27b25182ef4b6151c05a202c0a2b6c2c143ff8161e08de465d232fd19360ca7068b834d80d34170f0b78818711874ae56045f079a8220029f82114326ceb9c1129cf649869e96418b10bf82daa798e23d607ff09a901ffc3cfa45338ed201ffc3d0807cfa3ff865fe0ffe1e8d01de117d685e876630c4747ff0283814160e9a43cd21e89798ab5324525028d819748cbf464d8329c1a6c069a0fde862c87ff09be9175c170f43bc2345d141c0a0b064d83a690f3487a2465d02c3da994ee5d1916052e1c0fa37a91bd686f6435001a881a8e0d7b06e5035d879cca6fa47ff02eb80ef0bccf1e04879185ab23ff879923cd742b0815901f3e87de519c088c03e882cc802a7230e916fe2daa16ae8ffe1e6901de16e9a416e799e0ffe1e5a879185aba2f5c0bd004ca05bba12e04ddc3ff865fe3e7e14d40532772f0c475a99232e90cbc8cbf464d81940194e0d36067981a682de23553052b214443164f22c52b4ee5d1916052e02988e07d0de88dea46f5a34f80d4006a206b701b040d880dcf0350835fc1b940ffe07cfa9a901ffc0e9a45878ebe00fbca61945aba3ff87902079a42748144079160a56428c81e897904040144c72cd0c65fc27ca19e48cf3464d819401a2e0d36034c030e95cac18724c1a416e78e03c331e30234d91a748c9b0653832cc19740d2e06638eead11bc8c3a5e10022bc17ee13d219348c9b065d034b811bc846e461d21871115e046005fb8182009e889e65e0d8c530275410010802bc331e250263d1316842a020b220b810740816427a2111017ee0c3a434c21a690ca00ca70b1c232fc08c211ba08028b5744ab0255c7840041645bba2a3c0ba28608030e25a701a5c8698434d2326c0ca00ca70330019c419ce0cb6065fbbb98679233cd0cf48c9b0328019480cc0065e034c032dc11bc8c3a5dd5a22bc17ee04f444f3213082d9413aa08028b5747ff0ee7877802dde16ae8ffe064d2327d194c8c9b03280329c19e40d2e034e01a38773c0c3a430e22ddd5cac09570f350ffe1e0325bbc7cfc3ff877c23b5e45070282c0f3487a2474d2146409340bd70785a144077ea8650067981a70d2bc1001193e065e033b019e077d208de423621864118e09db44a70816820021164116c08165a97012d008dc861813df0ffe06458299c703e86f446f5a34f80d440d6e0350837281f3e970f468ba1a311a348d1b43472326c193c065003290329c19660cba0679019c819de0662034e019d0194c182c777304ac04ab810590f34897202880981c3d142d5d1ffc0bd702f403c2d16eebbab44af0983512e60a46028801e892df8603a08008401446fa3ff866860416474d22118161e0816446f221e808b0bfe208028ffe1306a12e80a20041644ab079a82002237d16ac8ffe1daf21380139c09ca027301de10f228f0b45038ed7c4df2acd60c31a6168175c06500c160e1e9196c06700673033cc1a4c0d2a034e019a92de20c9b064d0345c76d285ac02520dabc102c887a02272222c08f08512052b226b826742d59188eb88505b52ed7509620a4605130e5c917be18b21ffc9bc275eeed1a0800b87a4c31a61680cd486500c160326c196c06700679834980d383885064d05bc4102c8a564222028dd7d4c3ff9da14159075f43e7e1ffc3b0903bc2281dd9ec15901f3e87de443502eb9d8e43ff81f3e8ffe043502eb876463b3105eb83c2d59ac07de42b20beb85aba3ff81bae8d3e06e382ddd171e35a642b0815900fbca338101528cd9d1942d5d1ffc0b6b02de0ec700fbc85645b19040045ab23ffc0ac423381118080a94d8c8b6a432802a185990866202a62161830580836104a2961053dc2d5d1ffc0f9f474d2ebe00fbc856405f5a375d1a7c0dc71d7e22dad6c642d5d72f62dde0fbc8e9a421a24e487ff261a864b08f59d78c100110cc0431102d0ffe1cf12174817641c6245db02ee81f3e8dc74372237290dcc8778469f01a800d440d4a04e301ad00d8206f1035b035ec0d8806f8035d037ac0d4826a407ff0eb2113f40532028301e8974303a3203ef2159073f63a550f230ffe1d1daea7514b409ca027301e451e16babe1cbc3a1f85ab23ff80b5804b11cbc010011ffc35d21c3d219a919ac8cd7464d832780ca00c9a06550337c0d240cb606798e214102c8846022202a2c109e89770b1c2118008cc09f7430907e485ab2e9390b580ffe1d248e8c80fbcba7303c8a12c40980866a466b2335d19360c9e03280326819540660066f81a48196c0cf30200218911ffc0bd702f503c2d18ccb885060f828f8102c8c8a422202a2c109e85a10b1c211983f2410010802862447ff028ec73d88886022482f5c0bd410e6420b23c2d18cc895e04170307c09808c8a43352335d0b420c9b032801f9119340caa0b1c215102d74205a16ac8ffe05eb83c2d6f8eb87a425237f387ff0e92474643a4842b207de87ff3978831223ff8703c8b0605eb817a81e16b7c7463322518183e079a4605062187ff01e8909fc3a181d0f8e8a80f22ba321cfd87de87ff015884670202a4328032d80cc419934c330b5647ff0257c0980866a464d8345c16d48bd70785a1291bd043ff8139404e603c8a3c2d6ba4387870f50b5647ff016b012cc04c043352335919ae8c9b064f019401934066006770337c0d240cb60679882500fbcb9fe44e5013980f228f0b428cb9f587ff0e7e00f22b9ec4224812f087343ff80a322619420022d59710a3972440b22e58088809ef44659638831222f5c0bd404ca17bd8c66820022a6d0a9c884a020c081687ff0e59913f40a4e05278291c72f4897b04e703e7d72f8856102b201f790bd0397e47ff027a81d348b5747ff014040f34b9bb05bba2e3c0c22097307ff0cd3c0802a196504481bc566860d3e034f037386618105a0802862447ff0371d0dc88dca4373234f80d4006a206a5035b80de20d7b036201ae81bd606a40b6528659160c398903c8a223808a08cb3464d8326819540ccf067f81a081a2c2e671cc6a17c00be22a1f11c9817a80fc8b343063321848082c8a3e64732fcc455b22a18150e25ae08028a3b04b70262d668604a9020b21329282422380be0388a08a107a244ff0e9a96c622e3dc7a43ff80ef08a061d35354f0a6d0400454da1539150e85ba08008c9a033885c5040b4100111be9638423c2111010f6081644a384d187ff0dbec1f3e8ffe130d0237d16ac8b5747ff03a6971f207785c8a8e4a05b18856102b201f79467022300d310bbf15df21fe0032808664196c0662104a21f9108a28450464d219450b120446064d8194808f086660335033a819ec0674021e01210090c354c4260a237940820b6a42de0252c16ee879a4507b899865f2d4b10ca405d404b31e4587ff014c8139404e603c8a3c2d53f02ef91ae901f790ac8391745830e0990ba804b11c40b87a9c4f8b5783008c6685aba3ff8171e0b6b1c7e214c8139404e603c8a3c2d53f02ef91ae9099780fbc85641b7d22c1870ce06225c3d21bc90d400d6a0361387887ff0d6990ac8d586139c05081c560e3bc5b18b54f05e582f5c0bd4d00651fa2d5a08028b5645aba3ff80ac2056403ef28ce034c40b6a42de0e31811bc846e550f822bc0fc885891c4c8822416eea65e031121bc50de48d3e035001a781b9c0db2055502aac0ae8b30c0605010590f34882e19a1a116412e6d69e0800840145aba3ff8160c3899104482ddd4cbc06224378a34f80d3c0dce05eb83c2d6618389e020b28251105c334343280205912bc0656428d0b5645aba3ff8171e05ac16c6215840ac807de511806988150c388f1c4c905b864d2327d193606500659a6fb83122371d1b948d3e035101bc41bd60622462328f88bb343ff8160c0a9742c4896343f2432cd19360cff03410b99c55b4237d188e87fe07ffb85383352335d19360650064d032a8196ce1227048894709830b5643352335919ae8c9b064f0194019340671068b8349c0ca80cb606798825016d484a46ef304004ff022a581a2e868c468d21a3946700c9b064f01940194e0cb30679019c80d280ca61bbd0451843d08169aa8866a84a3821e8089c888b023c2144809a284ce42f3231a8135c295a08008ffe1c2082059151604441b7e9638846fa3ff810f4044e474d2222c11bc845808f1048e08f108b611bd07fe07ff03ffc0cd48cd7464d819400cc00671065b03428303c888b051b81141136c85f0158d0ffe1c0f0f9f8200261d90980868e425835d39b28062487ff0e04530cc10010cc086625b272326c0ca0066a068d07f802d18884e098138076fe30cb30679019c80d280ca66f4f233802b107f804dfa7d5e16ac8b57431223ff819160c9603248323c0fec8c6645d7037ad3a7606a2061d237286e320b774260a16f00cd4971016d5040045ab23ff86ec807f65be3a1290128e0b6a468ba1a311a34868e519c0326c193c06500653832cc0cd40cf2033901a500cc40ca60c16020596d5e079144e50b6310ba41c62426021b911b94895e035001a881af606ba06f590e687ff0de800982897e42e907f8112bc0d174346234690d1ca338064d832780ca00ca70659833c80ce40694033103298305837a703c8a272817d6af5406eba34f81ae40d7a21cd0400446fadabc2f5c88164289021e97fc4100116ac8b574623a18910cd48cd6466ba326c193c0650064d0198019b60671068b8349c1a6c0cdf065b033cc30580b6a4cc9816f016ee8dca4351037ac179605ea0633231e80c588a2604cf213450992887a6da10400446fa3ff814be053204e501e456d5e08164417021e814f4083744ad81139115e088b023c222e80f348c0a09e90b5645aba3ff8185e0bae0c31ad72c3a76065003c8a1a70139416f1061d2dc640982866a464d8345c16d485bc05bba6a54bf2c100111be8b564623a3ff8171e36fa42e902ec80fec8f9f5b81860b06e0898634e9d8d72c0ca00ccb0337019c019e6069c026485bc40c388c3a5b8c813050cd48cda4e63a326c194e0c7f0320032681a2e0cfe052b22da90a240b7e05bf811e1133eb1f3054d215391136081642130491820022d591ffe04a404a382da91a2e868e464d8329c0cd40cf6033e0329809808816442702a6914f6856802b531f287ff261985ab219893052afe1432801700c16c213d08c23a6a1ffc9a921ffc0f9f45eb83c2d6ca436ee4c162d9396ba4054103c8a2729b59c100116ac8ffe1b4e0dacd14d4053204e501e456ba435cb03fb2db3d0948094705b52345d0d188d1a434728ce019360c9e03280329c19660cf2033901a50194c36af102d0ffe1b600130512fc97ae44af0257c0a2007a243cd21844432c85d14378a34f86e7419a919ac8cd7464d832780ca00c9a03388349c19be0cb6067988251b594d721ad3410016d5e36a3102d0c4743ff012c02d268444051b81139136c84d84266017c918f6295a11be887a02272222c08f0851205e584d18200a11c116ac8b574623a18911ffc054105cf0d8dc0fec8c961abd214d014b40a5f0299027280c4487914378a1bc91a7c06a0034f0356c0de806b205e5817a818cc9649463d0d9890cd48cd6466ba326c193c0650064d0345c1a6c0cdf104a02da90c5887de425202898151e0b470268a1059120c8877045d8166448d4100116ac8ffe1b09a1290128e0b6a434728ce0194e07de465301518102c87e4425835e19b0721505b21c1924191e319a16ac866043312326c0ca0066a033e0346816d49fe0150504c185ab23ff86c6e07f65b0d260b10cc08662464d819400cd40d1a69670b564623a3ff81ffe0bae166b0618d3a7607de4328015180d3807e44b78818711874860a0e63818b10982b19e05fd0251c16d48d17464d833d80cf80a7b15350ffe064b0d8540f2289ca6b4d29f81ae936018623a13053fc097ae5a5d8d1a87ff0d725139404e603c8a3c2d53f035cb03fb2d7483058d80611bcb5ed08dd0400446fa2d591ffc0589074d21f9111bc846e44630119008f084580cc68205916d49fe0064d2129030161306080088df45ab222dc08b4198d023c22da93fc0046102520676c260c130112fc9fe0468ba1a311a34868e464d832780ca00ca70659832ac194c5fb62dcc205a0cc08662464d819400cd40d1a0ff01876991aa60c8c164d5610c488ffe0645832580a5c0649064781fd918cc8bae06f521bd90d400d4706bd8373c1aec0bd70785a132830641d3b0c1601871646a060803c8a174564c2095e03d12595d6aa6731e6a5c1e8a1ffc35581aae8d5e80fec8beb46eba34f81ae40d7a037a0d5ec0fbc85ea03122319918f40bd70623a3ff81e1684ca0c190618d30580650067981a702de2062c4513029590a30357d03f223a690b083272191a81e8964c21e460b420c265e510ffe4d3d0ffe1aaca14b00a0c0e9a43d1212686a58265e11ee81f910c488ffe05f5a375d1bb48d3e035101bd01bcc0c3f4301031995e5085a103ef2bbe530cc18086234112420b43ff813f40a0703fb217a975bc2c180bd4d52e398e05d144af04c083230305830e4326c0cc060b2143e0a5e02982e6e8ff004c087ff05cf81d34849a0503018911ffc0beb46eba37691a7c06a206e701bd01b760de60633231e86a4ab51a4507814180f3487a25a960237908dc8459045b01188118e40b619748cbe464d819481a2e066c0ff031ab87ff01fd9162ea4e405d70731c184c07de4b2ba151812bc17460c1c06205a860bca117ae0ffe0785abbe40fbc85a1060501e690a202c646a070ffe0290028f80f2287a245eb83c2d53f023dc58db0470431223ff809340a06177c81f7917d68dd74376237691a7c06a0035101aa01ab60d7206bd035f81b0e0da7037a01ac81b4c0dbb06f30132818ccb4c343070188169a4053657942249c0b42090643f22122009120adf06050156109d20aba119f026f808dca9f80f230470431223ff814b60521029001910120c91d743c8a1550154e29f8048d222bc46f43ff80fec8b17591a830980b42079142902f288328028980d3818b21bfc88671bed283a1de50fbb577c874c85b527f80b504cbc87b94100508e08b57431223ff86882848202848286c0a1c0e0b039483ac81e9c0f5e03d823d981edc08f6047d03178651e0efe5a218d1c912e60b9f025c012e81e748beb48dd83c590a320dd746ed2376d1a7c06a206a381a780d500de606cb810592d8a882e049781d190f52b47603d6215884670223011e983dc9688c188a294c859a059d0cdf07adc100511340beb48dd857f51bae86ec46ed234f80d4006a206ad8361c1b9c0ddf06b5035381ade0de604c72cd0c0f52886b425721d196618842902140215813e4344d194a041290ac08b3a030b23028623415884670223011e983dc90c202e911eb70b0602c50a87c7adc1d1908681ea608e0862447ff0d0050b180b1e058f816400b220711073503b180f5c0f7f03f4a3f5c1fbe08fb07852138868548f9e421a074c87cf22d5d2dc486a206ad035bc0db8341544b982e7c0ba004ba046b046ec23720abb02c1016991f768fc745832a1f8200a2268131cb3431a060105910d6869e469f06a68200a2158085011bb08dc815800b4c8fbb45830b240591e1fca1ffc16d5173885b902e7c33af452d8cf381316898e42510217c67c433ef19f6a1cd00fd087ea64150ffe16bd8eca87ff0cfa00e5c0f9f43e8320a87ff0cf955af639ba1ffc33d656bd8f5f82002237d10dc043806fb21c01093404e20b64a267d0cb48c9e19bf0ffe16bd81f081ffc0fe607f503c2d09c4cdd60802847047ff012e00974333d45f5a95e8082c88f2043f81bb15af43330035003f981fd40e27073703b281ebe07c203f403e7d0fbc86b219d90cd099a8c217c131e8599249f0ffe029b224bc5b360fe607f50389c1cdc0eca07af81f080fd00f0b47cfa138847a80401423822d5d0c488ffe19ada122009120e9a59baa905c12e60b9f025c012e818cc87a245f5abca10f228416428c8375d0dd8859a0417034f80d400d9e06d30cdf00fc885a102a9029f82ac42c2847b888ca065d2bda51936088b39490401431223ff81134098e59a1821ad10ac336203fb22fad23760dd75989234f81b9c06f402e8a32186334189117d68dd7469f037380de820ca0ba3040147ff0cd28131cb343020b23a69669c07de527201fd95d6e8b0658dd047045f5a46ec668a48ee08e08b5745cf82fad5e508dd74493b3368acc04018200a296c663c0416599a811c10c48a417063322fad0a420dd74db80906823823ff811e4087f134fa189111340beb48dd8375d0dd88d3e035001aa00de806b20633214800c880896055fa5298154e4d1e0c488ffe025d026391d34a4e403ef22fad2376123b46eba1910b1f43ff80974098e474d2939024761f7a080284ba02e8a21584c742eb812be16574335219b1398e8c9b03290183197dc2c3c74d410a420b4326c0ca40d36034c9d6487ff0141074d4cbc90a1207ae03d9320a844704da997723db81fbe0ff26415320d4bb0811c116ae8624592ea28681436050e050f01d681e9c0f4f07af023e818bc328f194722c18655432c303b92cb142d8a892f03a3214100b100f5b593903ce920b68dc74372234f80d400d6e035601b100de00c2b64c10b5748e106c9850381d19093424e403d6216201eb6b297079d22fad1bae8ddb469f0351c1aae0d8706d38377c1b2e0c2b0b62a13e913e68b4b0a5608d785abaca546528077245f5a281c1bae8ddb469f0351c1af40d8706cb85b15125e074642c403d6d64ce8c1a14d7a3dc85592fa183d622fad2c348ddb45a5b1878271176c992f224bc0e8c85040587893900f58859416c622fad1bae8dda46eda34f80d440d4706ab835e81b0e0d6f0371016990b340b3a07adac9ad64e00f3a460d08d191ee4100512e609f244c7210a446bc2d5d0ee48acf182783ce964c20f1658c9811b908c0bc8612ec26ee647208d709f5171b0a6d047043122c829163c0b1f03e08c95434e8169a64a684e22ecf32514282324f858301d318c1c11c10c48849a05878c68d0b180b1e058f816440ec80f7f047d893901f768bd707852c8ac0f20b235091a8eef840b2118423c4100512e4098e421489f785d70616830c68650065b019c019cc0cf3034e05bc590dc2d5d17d68dd746eda34f81a8e0d7206bd0369c0dc404ca055da16a123888a5b02e809bb846fa311d3286061c461d25bf1148c0a37028e011e12c70862c443d826b8f9143e780fa207a918d1a2c19791c14103a4414d9143eb4420a68b66e0bd45f8e63f88b0618c1a272809cc0f1a4c2687819791a2f5c1394a6860ffc0fff07d703ecd0ebc0f7742eb087a133f0b5658f20c7052de28646069b21a71398e0c9b0328013051a1c0d1a0fc98ad7820022d59188e85fe05ff82fe816d48d17468d21a39193606500653832cc0ccc066a0679034381a5c0662034e03298098084c14c1605bc40c58b1b3430e2190008040424052b212a11336113a16ac8c3a4697234bd0d328c9b064f019481a2e0d0f033602da915ae85c10983040058d782059083215b208008b56441b01704b74c2d5919340d1718cf8b6a86e5240d10d440d5e5add31835e470c9b045b832e846f4c67020042d5916f4aae2098084c142591f8c8be3228ec63168ddb450fb18785051c9b865d232f919360652064d0345c0cd817135ed717c6451d8376d59420d4706cb85368b78a326c69b42d5d0c4885ea17b08c02116e40b7305c782dac2daa16e4181a8c0e062740e1703d401f381f4c2d9b18b5a1384138c30f6588c877498a501dd10e90849a174ca2fad23720dd746eda34f81a8e0d5b06cb8c1081f36b15742840b5e9143e0a5755f9062443ea22b3c0b2805a842cd01910609e079e45058a5d429b4282c4fbc12582d24189162880c66437a234f81baea67a17d68ddb46a381b885332905a43122191017ae29c2534306245889a1c181ed60f5742b10c47817d68dd746eda34f81a8e0d5b037a01b8818ccb04207ad21508520a0e8b424d01141111c078a429002f5d4e142818745c189109c209c6187b21dc51bae8d3e08dc8448c0de8310418cd0624587a2138409c409c6187b2375d1bb68d3e06a3835e80de806e206332a76508028470587ea21cc08740e06425c04de83122b66c0b2805a8432202f5c538495ea17ae17c64af530f04389038d8575a1c3a11be8c4756cd8c2c11634058e03f7031381f748562186281fc51d2e849a02820c34561b804505482a15097c041891110c088e078fa5f1909700dd74891834f8137e86f420970624477725cb43eaeab644328032d808a0888e078fa5f190a40983e0c48858a074ba3f1909340542148281141110c088e078fa5f191bae8d3e06bd01bd018cc852004dfaad9009703bba16acb0a945ad81f8161540b161ff50c2f5f3f0b565849a1268149e182c43302198919360650033e0346816d4b0974b878bf8516fe054e42b1074a83a52a87c1d2c858a0ea30624583fa27e84b988beb46eba376d1a7c0d4706ad81b8860f83042184183bad140c1d2a0ac42a1f1479a281874b4c1e5185e058a5403097b16bd2295d493c189160e897320b10c0fa5cb618725df627de08e0862445f5a375d0dd88ddb469f01a801a8e0d5b06cf035a81b4c06e218210c0f94af08acf02ca093900b5087dc42cd016800c880906448382f5c53840f0643c72c11c1dd6b04f079fa282c5156b5ea183423dc4465032e919360d0b0344015982bc4237d175c18320f238792023c411c151528b3b0290936887e7aa87c3f141301098284b004a3881683122aea05b36abd208008b564312229bc0a700a72038483d2c1efc0f7356cd8abd00f788562054ba19f119f68c9b0328019800d040d27065b060b06034199305eb8eff831221ff809c209c6078ba3b992f8c84b806eba448c1a7c06f40633231e80a400be604dfa221855b4c01514dc0eb75b19040145aba18915f82853a053b01e980f8007c903dd2bf392e642ac97e3c1268747c5b6023c416203df4237d08e0889a0747a16500b508558459f821dc0884848a048382b9d17ee2fe1023c228dc11162fd7422727a28665419810cc48cc7464d81940194e0d2e068d034e82e1e69fa11be8470444d02258120c855e448381668332a11e25f8c2fcb1ef5088e4c550bd703c021388162c2fa11f2f0b3e05f5a2aed1bae8d3e1b4f2fbd4759ad8c82282221849741891162c25cc57d722cf817d68dd746eda34f81a8e0d5b06d381b8820ac2d6e20b52f8117d583afd6c64be9c1d74b63230c686502c712d8c43b601db95f4284e205eb87549272016212bc43a7d093405040d310162051f0a58d0fcd0b5657c8a16c01ff48ef6450382eb95274be340ef8af6402c40fcf8b878b3200a9caa4351e70d2e434ca326c0ca40d17033f05c3c54dc16203bb43b1d6c6416207e34126874bc2ebd1a3e9a600d210520137d04014238221cc10ec081e03872152855f432e9197c8c9b0329032681a2e066c0ff0013053f22130208008cba4b1a2326c08886ac246702a1f4ff02cc88200a11c10828082a023f01ca81cb40e6b073d8207c11ee0e5e57a92d8c85abab4486f5c1891171e0beb46eba376d1a7c0d47037a037bc0dc40c6657a22296c0c88416a5e6228a90733aa87c0e64ab8b140682cf81c8c8e7f4b6003229140e0bae0727a182053e829af11ee071e8270827181c968e464be32448c1baeaeb1469f06a885f5a5cdcb24c2da91296130612e6148a5d8e05ea5e3f09f245cf84fa977b2299808e0af0913be21ca81cb40e6b073d823cc11ee0e46472f26a08138c071e53d4041290ac423380ff009c016ad41c180e120712071b037fd1c2e976b44e309ea00e1c8562119c0bbdc6fbc7f810154282809d213f2467005620ff027009779a1c281cb6b9425de086fe0390ae5096c62badc0c48a5cc45f5a375d1bb68d3e06a38356c0dc42ed30b92224d8126e2d9b4bb5a1c180e120712071b037fd1c74aba8070ba138859ac412a3fc009660981072a072d039ac1cf60e46473fa1c791cbc89c6127201cc9167c45860802847044bd8ba5d0828082a0395039681cd60e7b040d0207c11ee16e4038f2bad072f418914b98860e5d3f2eac073fab56d74ec226809702b8b44dfa2ac844bc2d5d113405081738821ac131e898e52e585ad91a7c0dc705bba2e7c17d699330c4524e403992ba600bd425cc0c490b3e246b04015748229984ef888260413972985852a1f96cb8ba350e14b9422dc82e704b94a10055b36976b438301c240e240e3602060207809c405ea17388385d16ae889a0435826395b18aba805cf81c3917d6a4e406ed25f5871d45b8c6a745ca51beeb66e14aeb28610be2e694747210d07b9cae1c5c9eb98a11be8c4747ff8163854f410d06fbcb9701c2eb9421a7c06a206ad8b5b8be2410d1728c30e916ac8c4745fd017f972942d59188eabf105fd886045b5437dc5b365b96160c2d9a44fd0aba912f60a0e02840282c5c842e43421a03a2d72041ea170343a5d08681f3a08008b565703210d010cc043103a8a1d111d3e0e8a440b25bbc19348c9f46532326c0ca00ca7069701a700d1c2bf10b7882da90c18187217fe0400446fa2d59188e87fe07ff03ffc08640430022e0205919348c9f464d8194019d40d0e03450347c1a5c069c0b78830d9187485c902ec22dec0b7c0ada44eda31bc121c2c9e0e90840045ab2311d0ffc049a0219010c0102c8c9a43272327d0ca28ca6464d832780ca006520653833a819e4068a068f834b81a760689033101a700ce80686034701f515bc28bee05f782d6c0b60b59a17ae0bcb0b78816205bb42dd8427107818797214403c0c237d16ac8c4743ff03ff81ffe0a5656db815981e5cadc3061b230e90c8005c90316217610c7085be05932242c4edc2d59188e8bfe05fd82da90c588609051b019080c3887a042e50aee8623ab6c517f40bff0316228d8795c237d16ac8c4743ff030d9187485c90320017610c5885be031c2b5bd14ac851a0274013b0795c21a96af41dc510ce3a2e1a7c0d5b5add1a825add2d4716cb2b4f82db83a9a2dc82d81421a021a80e848df702f50b62c35042d6e5af705e85ad70b57450f814c014ae2ca105f5a375d1a7c0dc716ae8b7796b50385c35042d6e16af217a817d6862446eba376d1a7c0d47037a0365c18cc8536429081910870c164823c411c1126c0937120d17e616af0a1f02980295c5942b5960bb030de17d68b5746eba34f81b8e0b7756ae8ab983ba4972c4c7c2c5873fc138817ae1c9216ae862456a7a16e816ec0c5f1654227185a5688670ea12d37169eab51459cc8bd703c0213885a5687ba421a0e8f8200a2d5d127c16e40b5aa27185a5688670e830fff03eb01f680ebc07aa07bbaceb87ff82b2c0fac0fb203ed01d780f540f7713c8a6a41138c086a598b0fff169221bf80e42075e43b403b693be4100516ae8fff168e220a80e60873a039f2d148200a2d5d1ffe2d104413838691c5c0e37056585b890d440dca20b70fff167d8b4005a0e2d05456581f580fb42cc50f9905f607ef2cf587ff8b3f80fac0fb203ed1a4383e001f2567acb28d1fac0ff259df0fff03d301ea90f6407b60565aca387ff8b3bd1eee8f8b03e5277c8c068c6687ff8b38c59d48acb0f990fff59cf0fff16728b3981f64690e2ec2b28e1ffe23c91f6d2cc5456585d845946aca8566e0b36965ec175059a2acd403f0a92c52f968a070c2d26be966705d95161e1d425990b2c20ca01cb70c3906f146f3234f80d440d5b0370aca782b1088c0150c2a6e1ffe0fb207db0690d4f228561056509e4c7d542d5d0c488acb0bb08b28d17e62ca8565a25f2831143fed2fec0a07152701f8517d68dd746eda34f81a8e0d5b03712ca793bf0ef78238216a90b52848c501d0b57481a105b823822d5d0c488ffe07ff82dbc0b700b7205b982e3c16d62c8c458f02c7c0fd28fae456590da9272074c82c503e79543e3f1e1ffc0fff1400a2c1857da0fe607f50389c0e280e6e073783b281ebe07c203f403ebd58f289c6132c077887ff08f580bd42c0447cfa3ff81d34849a1636215900fbcaa1f02c487e487ff098382dc816d5161901de1140c05890238218911ffc07e4550f81f7917d68dd74376234f80d400d5b06b9035e81afc0d87037a037bc1b4c0c664307032290c408b4705fb8302815be0ade048321e6909d20a2b048b88cf81e1684ca02ac211b915740cba465da32f9137c0c9b064f019480f228ce70675819b0c114100508e08b56431223ff850c4079142c481f91543e07de45f5a375d1a7c0d5b06e3837380de80def0633218381914862045a3841a51814090644af012e812e6079a4515810590f4485010785a20b847b8998d05e5832e919768b6a464d83278129e943e0c488ffe03fb29be91d34a4e403ef2159017d68dd746ed234f80d4406f406dd83199162e8c2602d096498b8785bc417fc050218750400423822d5d0c488fff15d0a10d80df40dfb038301c241c348712038b038d808f40acb0b72098380bd42ba803872aec0575c885f1573837fd131e898e44af0905c09700b9f04b9831991c0c8beb43822375d0dd88519069f01a80515206c6070fa2f5c145e84f00310037dd1c7485040219010c011940c1a040b227bd0c9c8c9e19df09c613008dff870baa87c1c3e858a071d293906fbc189117d68dd7469f0369c0de8108320ad0fff15c3211481be607200395039680e608e6b0739839ec159627ae15c3817a81cbc862455c70a5ec733c1891543e2af40e650624439922fad4bf248d64b941c7a11be8c4747ff8acc916340b1b02c701c400e68076207bf01fa80fdc0c4e03eb22b2c0bd416d515b6a138409c409c6078fa1e1145403bba0f9cab6a421a0e97874ba126856c60fba55b20a5d4777428195afc189156840beb54bd0fc682b10ad690ca00d1a0ff01f57831221ff8196c0d07069501141111c0f1f45f305f1915668dd742a1034f852f03f1a08008d1743472326c194e0cba0653011b908c8205a0c488beb46eba34f80de80def063322cf8191496c0030401e8547b888ca065d269402bc42d5d0c488fff157e01f600fb4070c072f83aec0f540f76158a03ea915940beb46eba376d1a7c0d4706ad836781b4e06f406f781b880aa22813063322cf8227c322a1ffe2b0d44bd8271855ce1c9a0d4c9fd687ff83ba9560207cc47ff81d251ffe043412720a87c1f6e858a1f570fff0270813881e36a2a00f050acb0b720a2640bd416d514be0189155da8beb46eba376d1a7c0d47037a01b8945f4aba9566c3b9910ce3a3a55ce0774421a074284350219c3a441001102c8c9a464fa3299193606500653833c81a5c0662034e01a3830580b564623a5c4c2de20b6a461d2187114ac85fc0320062c846fa311d53b8a9ef14c02aad5142c050c070501ca00eb00f4b07b5811c808e80f57555d82c583dc4281c556e849a1d1705c0098329d705eb877e82002237d16ac8fff1549229bc0a700e0f072b810100f788562054ba19f119f48cfb433f2326c193c0650032901980195e0cb6065f060b033260451477fa10f909080a2703cb2140011bc3a3a080088df55420a995101c086e043781c641c368562044faa4150a8405881c3d0400446fa1020114e073c0398a158854dc0e7e42c5038ed1ccc849a0503011b90a840cba465f2326c0ca40d17033f2790850382f5c54d4849a1c7729c20723a3929306e888e52af0bd714e10a8cd140e0bae15208a9380fc00f0643c726168306e982c0328033cc0d3816f1052b228dc0a3816384e63826bc26042d59188e8562119c088c00a9caa4345f702fbc186ea9f43e890b564fc9a6c6820022d591274093b075f23a9d12fc866a466ba326c0ca00660065b060b0cc9c100116acaa25449d024ec1d7c8eaa42b1022380e80849a0503011412cbe25fa0b102a1d450303a7c1d2c874a45ab215894664a82508008b56424d060b10cc08662464d819400cd4067c068d03a7c16d49fe00b46213010982884e02e08a9a85ab2a80516b607e043f326988479ca58d1d3f0b5654fca15884670223005b52a39c162c3f3e162c1f8a19749e47464d8345cff0414a83058861c43302326c697411c10c4884e10271027181dbe8ede4be3228ac1bae8ddb469f0351c1ab606f403710241918cc85a020b529d842710271817ae3b7a534ea602080089970c1ba1940196c0ce614e101e29111c04d84227212c010f4081648032329919360ca7033501a382e2661da08e08b57431225f191bae8d3e0354035c81af406f406f78132818cc89be4d26a26ed12560b9f191504b0102d0cba465fa326c194e0d17069b01a682e2675921ee60fa603ae01ea01c2c072e533f0f1a537c878194cc05f1817ae0f1a43c0a9be4162c1f520c488dd746eda34f81a8e0d5b037a01b8818cc8b1603ea2281c08e087d442ca016a10b4009064515814500f028f2e44a302f2cd35ca59c0ee885ea0b6a8a4a14bac2fad1bae8d3e037a0a2a4633416784834189117d691b906eba1bb11a7c06a006ad836780de80d6a06d3015485150319a08008b5654ab229bc0a700ee654310a4a01e2e87bc42b1022381d1c8a97424d033ed2cbc1142080088df45ab23ffc524e893b024f01bf01c7c075804038202c16bc0752543103aa952500ebe42b1022380e80849a0228232cd0cb48cb6464d832780ca0065c0330019c419ee065e067d81361148e0519051b811b911bc84784467a11680a840a7b152f28c50c490624547e238280e500f6b03b8aa1880f14a91d14628f57820022d590ac4088e0745a126808a08cb3465b2a4151936065002a102a1c19340d17067d83d69102c8b6a42c5029e80f70970f0a9d0b564659a32d919360650068b833ec16d4a8c7152f28bd4559015880bd4a392479c07e611e7095e149c83f3e16ac8ef60391037f84670223005b52a39c0eec858a03be28f4c3a142d590a8428c7479d0b56431222fad1bae86ec46eda34f80d400d47034f0356c1b3c06f406b5036980dc4055206332a2a4518c28a80391037f80eeca338111808f390a840b6a45bd8a9b94540ef685f5a46e41bae8d3e06ad81bd05026289a18cd0beb46eba1bb11bb68d3e03500351c0d3c0d5b06cf01bd01ad40da60371017a80c488c66544d0154851503bae16768d2e0802847042ca016a10b40090645158245c0a280558453f01059095c04ba2bfb0b3e20b50b564623a189116cc0b6702f102f18178e05e4062b038a80e700626141e03bc92daa284f442f81f411d36849a143101e4909c2286307df22fad237211bb06eba1bb11bb48d3e035001a881ab60d6606b5837381bbe06f406f7835a81a9c281306332a034167c15944b60059252b2c1621133d098b82b1285c8be3212e01bae91230829234f86b943ff8111c04504659a326c0ce20682068b01369156c8ab7451b815082ce41005131c898f44af012e8097009730251010590f248f464255013840a32078644d9226790ce28c9b19bd09c6141ca219c74dc1f4108e08b5743122a0241f7c8beb46eba376d1a7c0d4706ad835e81b4e06f406f781b8850260c66540682cf81fe696c00b24a4208140e0bae07a322e78173e090642b024494110c079244af81301301826ce08e08624431e028b80b508b3f120d0624463322cf80c1c59260ac42230140282c587f9c2eb81536854202c40fca87ff89ded4ff427f6438b039cc4ef81f621ffe0712073589df03eb4100508e08b5647ff89f41086c0873021d01be81bf607060384838691c6c0acb130a817a84f500e3a438729f4d138c0a0713ea09f5d0ac40bae119c09b1916d484a42ed717364c38861347034219c6fbc37fd49c284a24c0d27c013e5a1c800e540e7b4f7b0fff13e429df075dc3ffc4f8827bd53be07da87ff89df03d5413690ca0339a1ffe0e5a13be0f7687ff89e204f3c845206f981cc11596261502f5039fd0e3ca7a803992397949c884e10271027181c96872451500e46831222fad1bae8ddb469f0351c0de806e2063322cf82d4c3ffc4ef8070c072f8690d35208561056503ea94f2289c6119c07f8113943ffd3bfc7f8054dc1e791e348e16039701f510f0284fe309b2783438f2219c1c8ca5f749c30fff13be01f3110d40eea5270a12892e4c2b2cb72c3ff81ffe0fe607f50389c0e280e6e073783b281ebe07c203f403ebd4dec24e107ff01de1138c270c46eba37691a7c06a206ad835c81af406f406f309c400fec8a07137b83ff84e8a0e9a424d02f5c1ffc0f0b42650618d309a065003c8a33cc0d3809be44dda5bc4110c0976052b258e10a341e8a175c0ffe130ca2d59188e87fe07ff03ffc30c6985a0e9d819403058066e0338033cc1a4c069c0d3305bc40fbc8a5653932319c1454062c43cd219002e84861a45bf05e682382311d0c488ffe0633231e80c58a7150b24a1684168e07e44483216100a280c3a45fd879a87ff01820184c061c42c207e48312231190c44863a41950ffe137c09be917d6856102b201f7946701fe005eb83c2d1d34849a0503080a90ca00cb60331199387ff0f9f8503984d87ff021a87cfc3ff8094426aa03bc227184dde88671d350ffe135e82fad0ac2056407cfa1f7946701fe0136301fd94d9a0470431223ff817ae0c770633218380c4486f14379234f80d400d5b0b24a35a812b48514048323a69168c049a10cc87e4837a234f80d6806f10623213c017ae256a140e18291015213053058065003352676504a460b0d33418911ffc0dd746ed234f80d440dc7037a037984b6c07f6450383a691f3e8bae058781305398e8c7a20d90ffe132c08f584ce007f653518f9f824d0e9a87ff09a7417d6856403ef2939074d43ff81bae86ec46ed234f80d4006a2034f0369c1b9c06f406b501b181b640dde06a7035bc1d348401423823ff849c807de42b2099e9097404164210012a80842095602f5028bd181e048c0ae90401431222268131c9606441d821ad10ac05d14643264c85aba3ff81d34849a130c215840ac80f9f43ef298c116d62089132c069884cbc06224378a34f932dc3ff80c20061147bf069e06e701bd1329c3ff809c204e203c8a8a80785c100534c4264504c7220ec082c88564c930c66428b028a8257418910ba28c7711f10c6682002100516ae862447ff012e809700b9f020b21e45105c088e063b811412c928cb342cd0326c34888c9a0543881685aba98a10de28d3e06e382e2c5bbc26d945e8114216ae862447ff031190c44863a05c702ddd1b9486a206f58319947c49a62427102f5c785c2d5d4b9617e6431229838188c8622431d018392e645ce063345b8c6f343ff812e604b803d121e4513fe051914ad0fff12fb897251c348e37479f04e102710381945401c060c488beb48dd82afd1bae8b3e2c7d040145aba18911ffe089a0229037cc0e40072a072d01cc11cd60e73073d81cf81034081f056585b900bd416e24351035381b940de6038f297284b960b77472f221ac131ca417025c031994b6c11b90725a39fd0b5284e1059f093903994905c63342e2c5abc10d072f43ffc4b0607d603ec01f681f6c070c072f83aec0f540f760d21a1584159407cc47d5296ac476e96d216fe29ee16aea5b20c490fff12d607498623218890c740b8e0633218385bbc12692d443ffc09c404d40f050b5747ff869883fbe2272527203edd4b3c0fab45c5a26085ab22d5d1ffe0b0a11e722dec16d48b8f11ee03cf94b1a85010797a255c432c8b774d4886f1820023ffc3c9208de42372106808c80a7b440b2676467b42b2c0bd425742dcb0edb475721d811d7c850405879a5682708138877d41d450e948e9642b1233a85aba18910bec0bf302fd02fd80e340e7a076b81ed80f900fde03fc016e048ba250a125903e9d08e08bd703c422f2c0ea0849a0be0a34f80d3c0d5b06b5835c81af40d8706cf036d84a86098e46b7a1ae10d440d4703708379c0b5285aa4bb2a123049c80906459f87e18200a11c112bc2520020b220b8107c042104ab03cdd0a02252b4246016a90dc086e1435001a881b4c0de602ac25d950aa48b0f495304704517a24190d8c86a0037001bc80b529765459f893903f0c100512de085b042f025c80f28858003d223f3913fc0b0a0465011b919748cbb464d8327819340caa03300337c2fe41346080284c2041d83e9d0ea0a4b24a07042813750bd703c422f2c08008401424d05f051a7c069e06c3836d8082c89f30423010a410ac07a442c0027f81f9c8b0a0465011b919748cbb464d8327819340cdf040b221e8268c15884460233847a70b57431223ff81ffe245b42fb02fc817e60bf6038d038dc1cf4073e076b81ed80f900fde03fc016e018b60feb47db22b2c48ba0fa74200a91d948ee098b421505f080802869e06ad835ac1ae40d7a06c383678082c87504417010701074041e024d092c109c40bd70f11248a03f0a92301ff68504058782f5c08e0878842650927917d689be46eda11281a8e0906437117988200225e90f2884fa4230011b91974865e464d8194019340d360679820592de20444052b228dcb1a430bc2ee02fae08e08ab202b1088c04670055211e983fed2eca963c4379237990d4006a203610369813ce0558424617238be48d6f82382263d1adc8d6f435c234f80d440d4706ad81b841bce05a942d522f5c2eca848c03c42241909c40b3f03f0a15884460233811e9875087d3a10d03a843ff81ffe238611e903f981fd40e27038a039b81cde0eca07af81f080fd00faf4785a13881f3ea3d602f5017a008028b57431223ff8482c07de42b205b542dc8098b44c7a3a6912bc042a024d01059105c2417063322fad1bae8dda469f01a881afc0d8706e38379816ee84b805cf825cc0f2286220b24a1e8909d407f642d0827f80a320b0f03f2266341834233e0b879d328b6a06f485aba18911ffc0562111808ce047b6a400063321bd11bd68d3e035103a691adc06f106e508f4c13168b7743fb22e7c3114100108028b5747ff03a69093423d30d3101fd94112098b421508f880c4486f1469f01a781b8e1649420b22ddd0b34082e025c01e45111c04504d22232cd150e676a1ffc0c1e060f81f910f448b0a04ff137487ff0263d473207f651e98e9a87ff03e7d08683a6a2e1e89a61ffe23cb470d22b2cb94c88c00ac40542152f23c8456585c5c5f5c3ffc0fac07d803ed01c301cbe0730075d81ea81eec1a4343c121584159404e203e628ed87d5410d03a4c18911ffe0c7703a4a126808681fdf113925c3c1f6e9a0b469f01a781ae40d7a037a0132818cc9a48063d0114119668c9b064d032a81a2c239904c5a8e4c4c7c2d5d0d70a08946a382e281bce311a0800840147ff0257808540416441702059150e084f4d222119008c2167216ae8fff0513814581456234a45c782dac4540234d45eb81f580fb007da0386038681cbe0730075d81ea81eec0f2f4d21a3c6d0ac20aca027081f311f54888e03a4a2d591ffe049a0280810d008a09a620fef889c916d48cb3432d25c3c0b7c0b7a064d832781f6e8ce706758898009d88fab427422328161411ba1ffc0fff468f0c262c930ffe07ff88cd017ae3ebe19748cbf464d8329c1a2e0d36034d05c3ceb243ff808c008ca027d07a290c025c3d1a349fdf432801988c1643ffc4662a2f21c350fff117888bc80fac07d803ed01c301cbe0730075d81ea81eec0f2f47d5a690d159407cc47d52100516ae862447ff81d2509340434028082c280bd20b7746e3a1b911b948d3e035001a881adc06a906b381bc00df00d5e06f58262d131e904f463322578085405a00645218202cb88c1f079f2232808dc8cba4d312326c0a480cee13df0cb3464d8671856599d68200a237d16ae862447ff82f5c0bd209a703eb01f600fb4070c072f81cc01d7607aa07bb03cbd44c00b774d21a3edd1b8e86e446e521b990ac20aca0281034f80d4006a206a501d250f988faa46b7035ec0df00d5e06f581a90093404340587869201316898f4827a319912bc042a048d8168019148416430401850105c0f3e5154a5c3d1a2e8d1a464d8194019660cba03310227911bc848408f10400513925a700a52052404f7a1871118e19da1a5d04b8026a0262d1adc8d3e06bd0269c4ddc100516ae8624444d02f5844fc8520063321bd11bd48deb469f01a800d4406a606b7035ec1b9405e905bba12e0131c898b42550269810d6842809bd0b574312214d90d928d3e06e381bd01bde0c66459d83229184c6a061ffe2227452f014c014ae2230112403edd0e928b56424d01410161e218f4fa2085b40a9c8b7f34fd0b57431228960188c8622431d01840183c5b8616ae86244378a37991a7c06a206ad8371c0de80def0370888e016ee8c66430802cec645418911ffe223407d5a87d90de28de6469f01a881ab606f40370888e018cc8b3b060f16498312218f0145c19ce169f0fff02a102a6d16141d260cf88cfb464d81940193406600c16209486038c4690cb874987ff8864d444289fa02840861877542d5d1ffe0749424d069883fbe21970775286641f56a1f64378a379d1a7c0d47034f0356c1b8e06b80d44887b4131e898e425102578171604004200a2d5916ae8fff05bba2e3c12e604ba05b523cf9082c89fe04170848842b81622102d0b574312231190c448610060f0301c16eea1481b950b5746ad835ac1afc0d8f06e3837380de821ce05bba8775183c21db431121ae11a8e379e0c488bcf18cd040145aba30780c448de64351036580a6c8a3e029002e2c1316842a12f50b5645aba2e3c16d6061005b5282240c4486f246f321a800d440d6a0361036580dc2053650d10868c09d421b6459d8148431822d3e080286244633286a816540b4f42cf02f580a4484b804c5a20ec2574301813cc84f244578128811bca0ee42b9219e0803040147ff827f81e7c897304c5a20ec082c85480ba30b0a02a11a6f85032186831121844c40412e820b43ffc1f6ea17a03a4a2d5909340b0f0fef82da9150c0a9b433e2698067dc81ed305886624328034690154182431641610396c85420c1622a6d331c19821ffe1a990fa2085b42de285d2140e81ee1ffe21714282074987ff8859041c430ea14f4205a1a6c869c469d2326c0ca00ca706598327c198e5b4e16ac8fff05bf817f00e928b0f02a7259c4fa9c100116ae85081091082510ca00656067d83478428c08165099a2fdc188c86f1469f01a781b8e0dce10988b778351037acbb34237d188e8ffe07ff85a49150e088a0427a32cd3488891e05758326c19fe0682068b02a780b388641156d0a7a05e585c282002100516ac8fff05bf815310a820542054383ead102c86100417010590974174611be8fff064d2327d193606500659833a80cc4045142282664c10ee0446044701e0908f08f1b448381218090820fe425483cbd13b68bf7062321bc51bcc8d3e03510356c1b2c1a890827a28fc29b42d5d0a10208904c5a12e016ee8dc746e5234f80d440d7703648357813549a8904db853687ff82578412420944328019a41a3c20e545dd20e387ff883841f6e8b0f0e93040145aba18910a10208904c72262d107604a21064a2118082c869e4350a1a911a7c06a206a501bc41bd606e6031125f34623418386334100111be8c4747ff8205912d6896a453d022380a3204504659a1969196e8c9b064f019480cc00cdb0338833fc0d040d360349019e8153c209c052b2828c0b8486360316217c4156e84da459b813210a2411e2188e87fe07ff831b8179c899a0bfd062c8623a825c0c5885f1031f0ab78623a31a80c68170a196c06622da70c9a43272326c193c0cb30334011412d24088e12d50b574312235b90d708d3e06a38371c0de80de705bba1889188c860e06390c66846fa2d591ffe097b0feb22c1839328561056501f311f549f440fef87f804032202a4328032d80cc40cf3034e0114508a096920b69a664c088c088e064d219390ca28478464d832780ca404860242010f00ccc066a0675033d80cf80668033a01301098284a2102082da9096c85c0102203edd0be880ee2de20a5644f5861a85ab23ffc0b580a8604b307f9025442d591ffe0b6a425b2252c13d40f2f450783028188c86f14379234f80d400d7e0361013a82794100116ac8c9f066b833ec098084c1500f02da92d1885c10427054c820022a1812ce054c441b0816820022d591ffe0a1f1001a1940193e0cd702602130540120f2f451381e0909480947400b040045ab225281296081644b38b6a846fa2d591ffe0cb603310114508a096d34cc9811181934865143c1211e1193606520513812100878066a0675033d80cf806740797a13010982894b05b522a1812cc054c4274029ed0ad2276a34462d5a1a2e8d1a43472326c0ca00ca7065981988194c5b4e1ffe1fab07dba7de114bc0a5f02980295c2ff00fff03e627ef10ac20aca07d527d103eae9a66032801e090d381f53451385bc41e5e8bfb18750fff0e4ca79103be80faa45f5a18911bae8ddb4f05234f81a8e0b3e06ad81bd00dc41cb518cd1f8b0d4822d591ffe1f7942b082b281f549f574328032d80cc416d3464d2329919360ca70335019f00d1c04c1454da1539150c05c116d508361535040045ab212c409600b6a4253081685ab23ffc352085d602ea02da91a2e8d1a43472326c0ca00ca7065981988194c16d307d522b28162c7266185e1730046fa3ffc3e7c1f4242b082b280f988faa4d3307d103eae8650065b019880d381f534228a11412da696f102230326918748478464d817f017f6043c0333019a80950130619f60a9b454302a1cb464237d188e8cb60331033cc0d380451422825bc40c588446030e2190008f0848614ad0d2e4d30069887ff872653d709f213da708df4623a3ffc139404e60f7e23c6d0f0484710289021ec30b418634ca181940196c06700673033cc0d3816384b7881871187496fc428e026b80c588c6b09a10b56431223ffc167c0b3a059f83ead3de00c66437a237b91a7c0d4a06eb81ac0209e89070f7e07bf53dc28cba465f232fd3d928c9b03290329c191c0d17033601a680c388c3a4260a305c0b802daa3cd22fae11be8fff04e5013981e3687824ca18616830c684784328028dce554311d1ffe0c670f6487b843dc489ca027303c6d0f0499430c31a19400d387b0a3cd27b5e1ffe0749446f211b93d8288ca022c83cf914143cbe0d3430ea1ffe0c6703a4a7b441f549df40f990fff059d02cfc1f569ec90f60a241c3d0a413e188e8cba465fa326c194e0d36034d05bc4da1c100111be88de423721190118c04784811a1064c14c3ffc0f988b57431223ffc3d121df407d527ab53cd2852c3c1b040145aba189135041a890f4c214b02d6c8d3e06cd836781b4e06f406f78154418cc8c8a455da2afd15ee0b9e397516d40238218910d500d9e06d381bd00aa20c6645f5a2afd1bb68d4706cb9cd7864d8cb38f3c079f83d0a1a8939390d5b46af234f80d440dd706e51c8d82a30abb86dfa1b891a7c0d4706e38376ce46c79a514cc79d612cc6a621ffe1df407d522ca80b50937006dfa6a551a7c0d9e06d381544db342d5d1ffe1e4c44978296c16961a894357235791abe86b0435001a881a8e0d4a036a01be01b9406d106f70406038c4055103e623ba91f6e89c60df006d9c7d543ffc3c880b161f6f162b4463046e865d2650465f419b02604237d188e862447ff830bc35341daf450f8295c3b981ddf0ef983ba93c2887cc4efa03ea9167c0b3f0633237b91a9406b00827a241c1456051403c123cbd30b4186344a3011e10ca004c14337019c019e6069c033625bc40ca40a56434c828e82e848c3a4635862c87ff81f3116ae862447ff877d01f549ce445aba77fcd4b4375d1bb68d3e06a38356c1b360d9e06d381bd01bde06e23bc10b5745cd82e68191486f846f921a801a8e0d9f06d50154455dc3ffce74c3ffc20308bb706e3a1b911b9487cc469f01a800d440dbf037501b380da806f806af01b401bd61dde02a89dd9863b86248312231990b40104f45158bde8238218911ffe05a8431e0123018cc904f42c403ead396c0faa48a40c8a831223ffc09c204e204e303c6d0f048eea428b028ac20308bb30372237290d4006a206bd81bc00df00d5e06f58413d18cc85a006452269c0b1009bb44b70c2e831223ffc3b3a84e10271027181e3687824775240611b8e8dca469f01a880d920deb029b21480dec418911ffe1d63077524061176e0dc74372237291b9687cc469f01a800d440d47035881b241b3406d806df836f81abc0deb06d7814d93afe0c66432201484318216a208e08624462d031c818ec05a8424b0413d39468b3a0e5102b38eb9434b861bc10051ffe0749446f222bc15ce891a441f854083302331d19360ca70697034e82de2187216ae8c47431223ffc12f61d34463382f58170c0c7603c12616830c68650065b0339819e6069c0b78818b1352099930d4aa3ea9171e1d3b030e219000c140c160b7e03ead1e7c8f1b459d028ec0b50853646e32352836642d591a5c8699464d819481a2e066c30670fff0e9887cc8b4e09ef85aba189139d88b4a0e7ba2cf8167e0c66437a237a91bd686f646f7234f80d4006a206a3835280d6206c9037501aa40d8806c8036a01a841afe06d10358014d90aa2104f45c306a5517bc8b8f02e702e6c17340abe4443010053a068449020b221f8ab5c100511340522444b2211810ae168c44fb2194009d28cb6022f16dd831223ffc1f549cb607d5a2cec0b3c0c6646f521a801b7c728e1ffe1ce707d5272d80b103eae16ae86244e6d031991bd486f643500351c0da806d102a882e1836cc6a5616ae8c7a0e6a1a96829b224a80a40475e16ae8b8f05cd0731c2cae9ccb029b259251a7c1b261ffe0a3e029006a7079f42d59188e866a43362326c0ca40d17069b01a6416d496f10316217f061d421682a5419401874869c2de3056234e3062447ff814580c780a2e03c1216a1209e985a059f860b0d6e432d819cc0cf3034e05bc42df81872199412460b10169219748cbf464d8329c1a6c069a36ef0b2a0b510a270a6d0fff39250fff0d482723d13f41c914e0d03ba9140c1d26390a1c8e34871c83350f1a8235130b5747ff8319c17ac0bcf03c122ddd171e65520a68053234870fff02e906c7038340eea44e307075125e052a0c16219810cc48c9b0328019a80cf80d2e068d0130109829c6a44e5013981e3698760f050fff0e2b2717c38c40fb74e1fa61680a2c1e0a16ae8bb605d90b7786e3a37291a7c06a206df835781bd605a94ba485aa85aba3ffc38880fb745db02ec816ee8dc746e5234f80d4406c906df835781bd6053642d4a6a2c2d543ffc185e185a03c122f5816ac8b5747ff870b42d188b6a4e15812c8096005bc02d4a3cf91e369a9546dfa28ec17340d3e2c930b5745c79a96820022d591ffe168c45b5221380b8005c1061d215310b08056207d5a2ce87d543ffc367e1c0b1f6f101844e70371d1b948d3e035101b241b7e0d5e06f586a240b5285aa4ba486a2c29b418911ffe097b04e306f5914b605340d44a356d0d5c8d5f4358234f80d400d4706a5036fc1af606f806bb037b837c00faa4df883199167c6efe16ae862447ff82e1817ac0c760d4aa1e09099405a642e70618d13760650078da1a7032866dde0c488fff02b10699834e2078247d5a6f5c17ac319a16766efe0c488fff0db206e941f5485620d33069c40f048fab4ddda295c0a2c0a2b0de22167816761727209f05a946dfa5d791a7c0def05aba3229170c0b9a352b062447ff86ea00b528dbf46e3234f81a9406f40366014d917ac0c664290028f81e368f3e44470257cb30c167816760bd6355f062447ff86dbd0b340b3f059f02ce81f569aa4446fa2d5d1ffe1b760dbd234f81ab60d9e06d381bd0209e85510d4d8241c0b548dc646a501b3026e005364d4aa146017360abe45eb022180f04985a0c31a11e10ca00ccb0248a23183a4c18911b7e0c760b5516f136990624431e028b80b54904f46dfa34f86adc2d5d0b528dbf469f036781b4e0dc702a884bfd16ae8b9b15770fff04e5013981e3687824d330618d1f548650034e05bc4368219430da6016a51b7e8d3e0354036781b4e0551055fa475d110c5fe6188e862447ff82cf816740c6647d5a319c0b08062c4305061c87ff8696c3a4c2d5d1ffe0bba05db02ec81dd48b7744e30371d1b948d3e035101b241b7e0d5e06f586a240b5285aa42cd05d2435161a9b029b23ea913940562078da223808a09a44465b22a18150e06502d190b57431223ffc0a640a66029606c281f6e8bb605d902ddd1b8e8dca469f01a881b7e0d5e06f59a8f831223ffc185e1af00775240611416074946e3a37291e7c849a0587834f80d440dbf06af037ac0b5285aa42cd06a6c1f549a5607d5a2cecc6042d5d1ffe097b04e306a5d0b9c0b9b05cd06a6835b605a946dfa34f81b3c0da70b24a154417ac0abb03c1269987d541001188e862447ff82268355c0faa459f82cf816740fab42c206abd18ce0c7605eb016a90f048dbf4c31a34f80ca006a806b9035e81b3c0da7065b01a70099405510b78818b113760abe430502259110c061c4423011391a5c887a33b50c9a102d1aa40c49062447ff8158834cc1a7103c123ead17ac059e059d831990de88dee469f035281b7e06b00c6085aa84af8f1b8d39862487ff812683a4c252c5b542d5d170c0b5745df22ddd0dd08d3e1b8f0fff0f9905a942d522ca83184319a08e0974d0c490936049b904f8d40224d8126e05340827a5b506adc17a45bbc690d0a6469de2de230ea11bc846e445b0116408c408c720471a6c4595016a92e7a1b8a167e0b3e2e97054202c2059e1088c0b36348918cd17d718634c26819400cdc06702f8f185a0d1e186385870117046f432e90cbc8c9b0328032680cc00cb62da7185a0c31a66990ca0332e2de2295a11940c1a02a1011b915e68cba464d868883a4a10d03e641005113409be44dda10b044bc3ffc110c088e04df0f1b87ff9a118312265c833001a3b46eba376d327a632a2cbc664e1ffe17e407752271833ac07824cff067f01f6e9a0903e625f1816ac8fff078da68853058866043312326c0ca0066a068d061d90ba805d616d5062447ff8682d1a7c06f4063325ed40b52859a059d82cf81f568faa4447015080ac404504659a326c19fe0682054f055a837501bc4bd7c681c30ee16aa16ae8dbf4370a34f80d440dc706f302ddd0c02311a1ffe08670e930400446fa311d1ffe185a0c31a60b00ca00cb60673033cc0d3816f105f5a2728339a8f1b45d70676118ce062c428e029590a24047844458113910f404cc04cd81361098284b00335220591936326a1ffe19d10e930b57427305b890d4405e92e87049a0ce4067345f5c1678827c3ffc139404e6078da61343c14311d0c488fff05f5a272809cc0f1b43c12616830c68650065b0332c19e6069c0cc985bc41f5499a60633231e8167c062c42d4a28981b7e8a56469f028dc1b3c0da70b1c21544110c2afe11be8fff037a237b91a7c0d4a06df81ac00b52859a059d02cfc1f56904f4483811e1146e088b04630491846fa158808a0845142231635864d867c82002345d1a34868e464d81940194e0cba0653011b9102c88470230963887ff862d81dd489ce0b7121d250d44050404ff014041bcc0fb7479f26200797c2d5d1ffe0b8f05b5864e518ce193d05eb01e0909c417c6078da6591316c641e1ffe190747ff8656c1f6e98bf46f321a880dc264ea1ffe0749424d0219c309a8bae05878311d1ffe18374c1901940196c0ce6067981a702de2062c45f5a27281e36851c0b7e018711a5c8699464d819481a2e066c30ed0ddb46a381b88165416aa1ffe0749424d064c90a0819041f6f16391bb5062447ff8642d1bae8dda46eda34f80d440d4706ad81bd01bcc0d970371031990b5285aa432203218167c1749031103ea90a6c8fb7427002738139404e6077523c6d0f0488670c1ba2238309a865002b1032d822843ffc32080fb74c8305f907754271810ce63ea0c4897970c5fa1bc50de48d3e035001bd01bac189d18cd062447ff863bc18cc8beb44e5013981e3687824c26a2eb8c7541bd11a7c06ea05ef213985f5c311d1ffe0c7a05f5a272809cc0f1b43c122f79306e983206eb21940305806a0067981a700dc016f10316216a5144c0b3e059d829591f548fab451b81610b3c418911bae8ddb469f0351c1ab606f40371031990b5285aa42d002cac827c2ca863341889188c860e0312231c818cc8bde437a234f837542d5d0c488fff05038140009fc0fb74797a3cf92f2e189b45b5818440c4486f14379237991a7c06a0035101bd01bac06e102d5261e10c488c5a17bd047045aba1891310086f14379237991a7c06a003510356c1b8e06f4036101b842dc48b7742d4a16a914be06040c3b831990b40104f448b02e2c27a42d5d0c48862246232307c180c06042dc3060416ef0c66463b062485ab21305098084a402588b6a8312227280bd40beb46eba376d1a7c0d4706bd01bd00dc409be4633219102d4c1001193e0cd7068d060dd2e2604c142602251cc27410010cc086624c19260a51936065005d38251c0cd40c9f02602259c40b461250ca006620c161844866b83468306e9713025884c0865b019881a14181e4445832d819cc0cf3068501a702c7096f1051b980985ab2335c1a3417130b500b6a85ab21989305286500252034685b54237d0930049908f1066043312326c0ca0066a068d05c4c260c251809d8897e44af84e8846fa1ff81ffc0fff0b1c211e1111c087b2f8b04fe028c8257c0980866a464d8339c19dc09cf09ed16450de90671464d866a8bea0624846fa311d0ffc0ffe07ff82959144c05120316211e11116044e422821330158c85f109b5091b2c710fff0b980fb787fda2eb87d3c5cb43f8c58d42684100111be887b043d05af423c41001128e04be040b21110151416ba2d530b774b6a0dc784e70beb881a017a016ae862445bba5f051a7c0d5b037a0403d18cc86e1430701a881bcc188a0b5285aa459f82cf80b2c175518cd0c0716ef0b77430717668bb2a37990d4406e12e4904c9133d09ca17d70ac608a30d5e0370902e869f036fcb9242d5d0c1c0beb44e5017a016ee8dfa03aa23aad128c17ae1d7506e04370a1a800d440dd606f305e686234100116ac85d402eb021a816d48d1743472326c194e0cb3033503378194c097e42580205910f4044e426b04ce85aba2e285ef412302d5411c10c4884e60b7121a881bcc0c4645f5a375d1bb69782469f0351c1456063a06ad81bd00dc409064633216802d4c18911bae8dda46eda34f80d440d47037a037981b2e06e20623214d90b5285aa4322031cc63345d5483643769202c86a206f3176585eb8efe83ff05cd838c41ff81fb68bd71e15060218cd0b57431222fc8188c3fee16ae8bca0c490d3e0de3062446dfa37191a7c0d4a037a01b3018cc85160a6d0470437a237b91a7c0d4a06df81ac0b9d42cb8483412580c88104f45978c668238218910c78048c063321680827c37285bbc237d128c099e4b9d84d186cba351c1bb62fae2e6a1326120c8b2e0b5506f4469f0dd785eb8701851b96358777a2eb87cf43b9d175c1eea1ffe0eea45d707cc877722eb83e741dc5175c1ea20b2811b90b550c664358235286f7416502d5411c11abc0d8e06cb02419092c0bd70517853682ca01b310b548d4a1b8d059406eda435c2d5411104db42d59174e0bab16d50c9b1a2f0b5645d302ea85b54100111be8c47451b829180a381638423c218b1088809ae02c9021ec102c84ce420c890f846fa311d14ac85120513011e10c58888b063f011390998136a2d28311e1a7c1bd208008b5645d302ea80862086605b5220590d1c8ca7194d101617d70d6f4351037685f5c319916ee8deb43510dca8b60844e8200a2d5d127c093f2bfb088b089d0d3e037a106c834f234f8b5b4100111be85620b490114108a28446040b210f023c45ae4200c100111be886e0437844e82382189114340a1b0a6d087712350a3e06138c8a85c50b7784458205915140466109f098f44c722558b584375c5f5c100516ae893f0753227384c5c25c820b4100516ae8fff0539829d80ab03dde2d245a4e0ca419fa08e08d6e46b7a34f80d440d5b03709368825204c1831623238144c295a188e8cee4677a326c193c0d2e069b818710c8c41b608885a420ac4088a08a107fe0337033981a54593a08008b56464f8335c1a3408164260a12985b541a791a7e8d46469f01a801a8e06c9036201b000a6c89f2451384e982b1015082ce0888a022822a6d196c865019f70400446fa15880a840a9b433e233ed19360650064d01980196c0816423c210f0228c595d08a08cd743280cb682f8862c844d030b909f0096e0226092e85d704c083ff019a919ae8c9b03280336c0ce20d270b1c0132009b089b3428e05f2831221bd01bde58920b528d3e1b7f062442c5016a52c788dbf460f034f80de8319a0b5286224370a1a886f34237d196c06622c5b087b08f108df465d21979193606500330032d808f0887b089d0400446fa237908dc845a045b8119080ec322863342ab8a50c231c23742d5d173e0c2e44bd21128125c8afb0ac10470431221ff82b288509050d814381c160e0e0394839581d640f4e07b523db818bc112308dc846ec0b2857e608028beb46eba37691a7c06a2034f035bc24f4263a17d6898b46ed21a886b7c1001080285a842d3224bc14cc0b0603a3256a117660bba05db840610f528f7246e3a1b910dcc84340282034f80d400d4a035a035b80d5206ac036201b380de006a405eb856f82b80041644170570912bc0588061583d6d11ae054a027d015811e7488860465011b919748c9b064d032a8102c8a8a109f089a083915aa891d852b04c54261820e40f164ad6812b913ac0588061583d6d13e60f3a428c823281834046e465d2326c9bbc100511340817044b046f02b04100516ae8beb46eba37691a7c06a2034f01aa01b8e0d6f02f402ddd2b2c04164a53026391076262e0974123b131d0401423822d5d0ffc123507fb038bc0e300e76073b81da40f6807c607ed03f6c1fdc136f0a5022578295805940a85054f0082c953f0a5302ddd09580a7f0ab52299814bc05a846dfa1b811a7c06a006ad81ac8120c887f045d891a8200a11c116ae87fe0a9ca4dc02a9a09064841236fd0dc086e145c5034f80d4006a206cd8377c1bde0db206b78263d107407d24aa7a530d160c54c6296485880ae907fe06ada1ab91a7c06a006df81b380de006f802d322c180fa4953102c414b2823821aa126d81aa608e0869e4a8386a18238218912a4009064841236fd1a7c06f42a390401423821ff82986858a07e5a3a79093404340a8d85480120c908246dfa34f80d3c14e5082d06244358235281bdc05ec18cd0401423825448120c908246dfa34f80d3c0def2a1704014357235790d4006a2037c01a842a06105a08e08dc746e5234f80d440dbf06af13688200a11c116ae87fe0a72824191ab686ae469f01a801adc06c106df81b38131e85a842a5020e814b6053002b023229110c0bda05c50307c1e1c84f407a3a1388a64410050ffc089a049b8420910fe0dbf437021b851a7c06a0035101aa01b3606b206b781528131e856045ed020e8110c089647872246912dc04e2028a03d1d1e6c89fb0465011b9296c32ea16ae85a646dfa1b851a7c06a203540371c1bcc14a605bba17701714311a27568c9b0545032a8427c22680a940560444b2137012dc485e0802885e02160560852b828f809d413c616ae889a025c01740112c1582155e108a28aa1293458301650080284704a47824191ab68d5e469f01a881adc0dbf0350816a114cc49f208028b5743ff024dc21048dbf437021b8525088d3e035001a8813f40a0b0507029780d3c0dc7037a01ac81ad40d6f07a3a3a790934145705bba2e3c28e0887f0927906b8200a18910ffc0416491d82a3c098c856042572221808920997022083c99123484e1028c822bc17b60c6643e9231e808681405483708de8200a48fc5abc174826ce8b0609e6a241c126e0b2e0841236fd0dc086e146e3234f80d4006a206a501a780d500d7206bd035f81b0e0d8f06e38377c0de80def0359037581ade06cc09f884dc008028b57431221ff816ee8b8f05cd02e6c0bb407d2495a21581157687fc428c0295c110c13f2020b22118247608570224826291e4c92b94270831e818b40a3e07a3a27fc2822140f424d0e9e83ff010d074f41ff827fe091a4457817b9132e1405464d832e811bc3a7a0ffc0cdb03388349c099005f209b508df43ff021dc0882044e4787232cd27560e9e464d811b90cc0046208f1087f268f0b57431221ff8113409fa0505814200a580a5e074f21268279e0c8a063324dc016ee8b9b03e92158115768434044304cb90ffc0846022483c9909c2055405ed824691e1c88af09d588de85aba2e688ca411c1120c8d5b4357235791abe86b0469f01a800d440d4706a501ad01adc06c106df81aa41af606c4037c035fc1b940d7606f704ecd14cc416a2746416a16ae889a05cd02e6c1914856042900896865d2197919360650064d032d82082887a089d040145aba18910ffc092f052d814c01d3c9373440b848ec131485c405bba2e68173605da03e9232280ac087fc421a0319908920857028203c9913ee0f4742750146417b60c7202572275813cc88af046f2162019748fcb464d8232818340ce706770273c4f74232823742d5d0c48889a266b0b8616af047046d3a1b511a7c06a006df81ab82104241a080284704995a205c2686135d04832356d1a7c0dbf22c30b57449b82cb82104887f081a036fd0dc086e146e3234f80d4006a206a501bd01bde06b206b781b30268e8a57098112b48200a493c1234883a13150b5743122226814cc052c02d4a40d01b7e8d3e0354035c81af406f406f782e1816ee8b9a05cd832280ac08c66444b22f6c099426ee0802847045aba1ff825600906449b82cb82104903406dfa1b810dc28dc6469f01a800d440d4a034f035f81b0e0d8f06db01bd01bde06b206b781b30082c923b0973227e814160a0e028403d1d1e6c8e9e43fe2126826028b9a25ff0b57497f02e185bbc100516ac8b5743ff02e3c173607d242b0210d0161e085702c083f2d11940c1a0237232e9197e8c9b06538345c0d340b6a45ff0c378200a2d5916ae87fe04c52171016ee8b8f05cd02e6c0bb407d242b022aed0ff88449042b816041d3c8fcb424d010d0161e0504095a2146014ae12b9451f03d1d11940c1a0237232e9197e8c9b06538339c19dc0d17034d027b916d48c3745ff09cf8291227d909d289de02aa091a8312214d919140a2e18cd040145aba18911ab686ae46af21ac11a7c06a00351035281adc0dbf037c01a841b940dee02d3216a5082c8596052d8299824760c6644c5232290b880b9a16ef04014238249e02508108204832356d0d5c8d5e469f01a800d440d6e036a01a8493e410051b7e86e1469f01a880d3c0da706b7826391316923b041d84168200a11c116ae8a0e02840299814bc05a9481a036fd0dc086e1469f01a800d44069e06ad8369c0dac0dce037a01ac81ad40db206ef035bc120c8b2e092122dac24aa04c6491d8105910fe41aa0802924f020b22a3c1576924c0ba30401443f8108048d410050c488817025722f6c154c0c66460783098159c15c208028b5745bba48e0082c923b05c584c68200a10a010ac1582080284ac043f906b8200a11c10c48889a0891846e4210411bb082b0474824060beb46eba37691a7c06a2034f01aa01ab60d4e06b7848600b4c85a9458f02998120c898e440d1204890b105a86170c8a8200a296c14cc098e44c5a20ec241489ab04dfa458108920736082d040142382226823ae8a9f04832207c435c2ecc177410184372237290d4006a2035481b100de006f806af01ae81bd605ea05eb8132823de05a648f505a8823821891163c0aa7087311d78200a11c10c48889a052d82998137611d7454f8241918cc88ab022b0207c191489f2044b030b915ee15820802889a055da2afd10b4225a0802847045aba189123668b1e02c88169915768abf442d01740238811c017d70b5746eba34f81b8e416e203086e4435001b380b10152a1b4e91210da90dbf4371234f81a8e0dc706ed911d823821891231c8bb305dd040611b8e86e446e5234f80d4006a206df81aa40d6c06c4036701b500de006f806af037ac0bd40c6648410241922c2919344b70148019148588185d04014238222ac08ac081f22d7040142382189117d68dd746ed2376d1a7c06a206a381aa01ad60d8706cd8369c1b8e06f40870a35381ade06e20455811581034081f08b0a45c00b5090e808b5906c85aba18910b2c0c66482e02d5d1134089602b0217400a94897a457b8282c147c13ea0b28169a22aa840145aba14e814ec078c484da2aed224a8dab46a506be8886a24d82238113d469f0371c20300beb46eda351c0dc4416a0ac0842e125d0b57455fa2aed08900b9e057b854a85aba17a0154e0b7745cf0abb8238218911b7e0dd702d422fad0b2c0aa705d9840610dc88dca435001a880d9c06d4037c037ac157e8abb463321120125410570a95044a051f89bf86bd235ed1a7c06a006eb81b9020302fae08028b57425003aad08940a3f04df235e90d7c8d3e06a5036fc1b5605a845538abf8200a2d5d21fe86f446f5a34f80d440dd706e502fad203084a0039084304755c43e81c960eab0870a34f8871c100521ac10e3469f0371c21c29018040d0207c17d68dda46eda1a881a8e0d4e06b781b8820b4889a0435905f8312217a817ae427a1bae10b217d7047046ad8371c120c9018049b82cb817d685a846eda351c3714100516ae8624425001c8421988d3e06bd026ed0a4041b208e0862446df817a818cc852004dda35ed0d4006ae082c8906823821bd11bd48dee469f01a801a940dbf06bd81ac013768906452d9081864d832cc227411c10c48908d084d840611b8e86e446e5234f80d4006a206df835ec1abc06ba082c824190bd40bd70725a31990994052013770401423822d5d0a740a76072d82aed21180da74483234f8126e0b2e06df85a888420624831221ab90d6086a006a501b501bdc0abb42f502cf8633424dc165c16a2080284704413821cc10ec081e080c21b910d4006ce036a04159157c8b3a0a95047043122286c143c26ee193632ea191c18b20bd4319a098c883a1235040145aba262d131c8b8e041d82ddd082c8a8f0ba310520a6d0b57453302639097005e816ef05940b510937059585a8857b8c8a8200a11c110e60876157f098b44dda1348265411c11ffe0e1a0398090682900c66823821eb00e1c0732120d077445aba2edc1d7407ba16ef040043ff01da40f8c205a0ffc0fff0273027380efc87714268213390948179a1b8e8dca469f01a881b7e0d5e06f5900f82002237d1ffc0eca07af81f080fd0407617960bd70268077e82002237d1ffe0ebb03d503dd808f0881643312194064fc305c5b542d5d1766401e1bae8ddb469f0351c1ab606f40371011c10c4885a942d521658165c0c6642d0090685db8b7782002237d19340660040b23d2c1efc11e2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21580 25675 == neg 8 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 118 ||| pos 119 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 118 ||| pos 119) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21580 25675 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 118 ||| pos 119)) (b8 : f 8 = true) (b32 : f 32 = true) (b76 : f 76 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = true) (b118 : f 118 = true) (b119 : f 119 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 152, 193, 200, 213, 237, 238] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 76 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 118 ||| pos 119).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b76 b96 b100 b106 b118 b119
