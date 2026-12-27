import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 4496384003))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555)))))) (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 12645390409731) (leaf 21442020302851))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 110512261111943) (leaf 110512261111941)))) (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 1138699))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 85221748859011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727))) (.fork (leaf 43432789811215) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 1187857))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 45631544647683) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (leaf 12550627475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 34636696870927))) (.fork (leaf 122606352326811) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 1335331) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 125905692598437))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 127005338443943))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 128759233702948603344208010)) (.fork (leaf 1417261) (leaf 33538124849165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 93091568025198314593222676) (leaf 134702859460773))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 69823350956087) (leaf 106115691372719)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 192)) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 55530236715013))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107668906183) (leaf 137826103698209809360273604))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 113813212455051) (leaf 138430640403998419151503498))) (.fork (leaf 121509793849541) (.fork (leaf 130306960629963) (leaf 130306960629957)))) (.fork (.fork (leaf 1695823) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))) (.fork (leaf 132505178595533) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 135804250415255) (leaf 142057860602721072089546950))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426767385) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 136904298930377)) (.fork (leaf 142662397276985583665217688) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 52232641437727) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 123710025179297) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 7181475939) (leaf 7718346851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 7181459523))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789635)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 1193447346517305449837751713954) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 134705544192165) (leaf 1892455))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 138004616012003) (.fork (leaf 1941613) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 132507057627309))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 132507192107241) (leaf 132507057856689)) (.fork (leaf 149916247450678124604948656) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 68727597867109))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 139104933028069)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 136905775325369))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8389615675) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 2089087) (.fork (leaf 69827243728959) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4292877) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4227381) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4211023) (leaf 4292945)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))) (.fork (.fork (leaf 4227421) (leaf 4211043)) (.fork (leaf 4276579) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4292993) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4407703) (leaf 4456855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4473253) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4506031)))) (.fork (.fork (leaf 4555183) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4522433) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4440523)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))) (.fork (leaf 4538831) (.fork (leaf 4473299) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4407783) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185))) (.fork (leaf 4473337) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (leaf 1925259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11544059948) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 1990691))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 116560312827956))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 1925179))) (.fork (.fork (leaf 1532011) (leaf 1990715)) (.fork (leaf 1532019) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116561655005256) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 131955086458956))) (.fork (leaf 116562057658446) (.fork (leaf 14698528846) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 13825302606) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 136353804124246))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 16643981419)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (.fork (leaf 16644989048) (leaf 113)) (.fork (leaf 97) (leaf 77)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b9821a86ee6166a13b98282876e6090a15b98284866e6168611b9879187ae61dd216b9827486ae61ba212b985e8872e6090214b985c0862e60ab210b9857087ce626721739875286ce60aca09e4899cc37d43a730aad0a9cc171432730b8d089cc3bf43c730acd0541458e61f621a3982c1848e630721c39827a850e6086a11188c1cc280420730df90fecc14142fb304850decc3ba427b304e90eecc3f042bb30f190cecc446423b30f910f6cc3a9c098116d98c4086b6613d612d982b987366149614d9822d863661cba10d986f487d6636b217598aac813d236b30fb109acc160c3ab3043508b8455661bf2195982828386222b30b5f0ecc479661bea1659850d8696608e6125985758748238b304ab0a2cc6b241555185985b58416609d61f99823985e6616e61b99857584e66163618c88eccc3ec42b331b190cccc620423330aeb0f4cc27ac2d3304730d4cc15cc25330b6b0e4cc382c293317190c4cc149c0a111099870987c661dc60f328b8cc5f841bf11b1985ee84c6614361d1982398546615d619198990837d222331de90f0cc53a42c33049d0d0cc2f7424330a1b0e0cc146c283304730c0cc15cc2033044b0ff4c152c2fd30b9b0df4c2e2c27d3156108b8477a6140215e986fa867a61f0a11e9822287ba63d2216e984f286ba62b9212e982d5873a609e604ca8a74c37e431d305830874c61243ed30f490bb4c432436d314a909b4c11cc3ad304ab0ab4c2bac32d30b9b08b4c396c3cd318810b34c2f7434d30b1b0934c2dcc38d304eb0a34c13d430d30b350834c2d0c3f5309f90bd4c7aa41e451ba986fa84ea617ca1da984f2856a6172219a98556846a608aa04248f54c37d42d530f9d0d54c2d9425530b8d0e54c2ab413c914a987d8862a60b0610a985b587ca614361729827a86ca617ba1329859a874a616ca152985f6864a6310211298775878a613d616298539868a60ae612298215870a61556142982ad860a608b6102985f287f2613ca17c985a186f26172213c985c487726378204248ae4c37e43393045108e4c2be41e311ec982a585b2616961ac9823984b2614e61cc9850d853261dd618c98c4082f7221930a010fa4c37e42e930df50da4c3724269304510ea4c2be42a930b190ca4c152c229304cb0f24c11cc2c9304f30d24c2dac249305ab0e24c13d428930b6505f2461261402104986fa87e262512178985cd86e2608b613898239876260ae61589850d8662613d6118985ee87a263102168986e486a26170e11d08944c280439130df90a44c37d4311305830844c39443e1311b10b84c59c4361304730984c112c3a13054b0a84c2bac32130e5b0884c49c43c1318810b04c120434130b810904c2f743813051b0a04c2c6c301305730804c2dcc3fe30ef30bf8c2e2c37e30e6b09f8c2f2c3be304eb0af8c55c433e304f508f8c2cd43de30b430b78c3be435e30e190978c3c8c39e30de90a78c75c431e305390878c2b843ee30bd50bb8c2ba436e30f7d09b8c38a417191d718c50837e22ae30e510cb8c2b842141117186fc879c6272205828b38c286c34e31e5105ee449c61f621c7186fc851c6081618718575841c60a121fb18c4085ec609921bb1879a84ec617ba1db1827a856c6163619b185b9813aa23630a010f58c37e42d630df50d58c160c25630dc90e58c2e1c29631b310c58c11cc2163054b0f98c38642e630ef90ad046cc61f62133186fc874c60b06153186e5864c614d6113185b5878c614ba163185a1868c61df21231870c870c61696143187a5860c609961031853987f4616e617d1827986f46141613d187958774616b615d182d5867462a42050888e8c3ec43da30df90b68c2e6c35a30f9b0968c296c39a304730a68c29cc31a304f30868c2dac3ea30b4b0ba8c2c2c36a30e1909a8c14243aa305050df0455461c32195185028454615c20f688f28c37e42ca305830d28c444424a31e910e28c620428a30eeb0c28c27ac20a30a730fc8c15cc2f230b4b0dc8c292c27230a5d0ec8c39742b230b430cc8c37a423230ef9070c47a461402169187d886a461bf2129186fa872461f0a14918222862461d8e109184f287c462c221711825586c460a12131182398744609921511879a8644616d604f48888c76840b051e118ff0827922c2305830d08c282c24230b0b0e08c29cc282304f30c08c2aac20230a5b09d047f861f6a0b428bf0c132437c30f35027a44f8614021de187d8857860a8219e187f08478614221ee182c085b8631021ae1877584b8614e61ce1821585386155618e189e0843861bca1f61875a810922ec30fb10db0c160c26c30eb90eb0c2ee41c3115618500865861bf2116186fa879861d92166184e4869861b921261827487186140a0e188a30c2a8c1485186185008418609d21fa1877485e861f821ba185b081302274309e50ed0c3ed42b430a5d05a146686140211a186fa87a861ca216a1876486a86139212a18540872861f0214a1857082ba2314311c10742442861bf21f2186fa85c86090a1b21877484c861d521d2187ce82e322a430df90c90c160c224304c90f10c13d42c430f350d10c12d424431ac10e10c399428430b430c10c14e420430a050fe0c27942f830bd50de0c11541e4513c18500877061f6215c187f08670614220be488e0c13a43d830e190b60c10641bd11ac187d884b061bf21cc182c185306091218c1825a843061d0a1f41877c82d0a2e830fb10da0c293c2683047b0ea0c289c0a111541876e83a5a32831a4108a0c2cdc3c830de70b20c41041e6d1a4186fa84906093a1c41870e85106092e1841871782e3220830df50fc0c28742f030ded05c646e0615d6138184f58760608e6158182b98660616d61181870587a0608b611008b40c3dc435030b010940c2c4c39030b6302b1452061f7a050c8c40c37d421030bed080047c0614361701858d86c0608e6130185b9874060816150185cd8640609d6110187d8878060b061601857a868061dea1201859a870061e6a140185a18600614ea05088800c38741719) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8d086ec3d743ebb0bdd0baec286c36bb0b1b09aec11cc3abb0b730aaec152c32bb0b9b08aec13ac3cbb0b190b2ec2d0c34bb0b23057a4497608021c5d82b1851761526185d85e9841762e3a1f9d8e1a85e760ad21b9d873484e761f921f1c8ecec10042b3b05130ccec2c4c233b191d0f4ec40742d3b04630d4ec2d8c253b0a6d0e4ec3f24293b04930c4ec158c213b0e690f8ec2aa41601171d84fa86c761526131d85e987476386a151d8dd281432323b09f5088ec2c4c3c3b101d0b0ec2d8c343b0429090ec2f4c0a191c1d85d8850761c92181d82a483dc2203b05130ff6c2c4c2fdb04630df6c2d8c27db04930ef6c2f4c2bdb1c3502b4467b60b0611ed8a4687bb617ba16ed82b986bb614ba12ed8515873b60a5614ed89b6863b616d610ed823987db61736176d856e82d0a36db0463024944db60b061d6d857a855b61dea196d8a36845b61c461e6d87b2859b616861a6d8752849b625ea1c6d85da8289228db1e2d02c1461b609ba106d85a187eb6173617ad897a86eb608e613ad823a876b616d60af48ad6c3a84089119ad87d8846b61bf21ead87da85ab61df21aad8b8c84ab616321cad822881422295b0df90c56c5534215b05990be647cb60b06172d871186cb608461b448996c15cc3a5b0b730a96c2c6c325b0bdd0896c3e7421191e2d857a858b61dea1a2d823a848b61f6a1c2d859a850b625ea0b428c16c15cc205b0e0b0fe6c3dac3d0117cd86fa86f36291a13cd82b9877360b3615cd8541867362d9a11cd85ee87b36099a108c8b66c3ec4359b05830966c386c399b0b1b0a66c7434319b0a730866c2dcc3e9b0ac30ba6c272c369b04eb09a6c15e43a9b0489077a455361f62194d86fc845360b061e4d85cc85936291a1a4d82b9849360b361c4d854185136251a184d850d8413616361f8d8e8685e3608e61b8d85b984e361cf21d8d8561856360816198d85cd8463609d61e8d828485a3616861a8d853a82bd2251b0bdd0e46c11742119148d87b586236336a0ef48846c37d43e1b09eb0b86c166c361b0b8d0986c2cb409051d0d86fc854360b06190d850d844360a361e0d858d8583608e61a0d82b98483616e61c0d85cd850360b36180d85e58403609d61ff5854185fd61d0a1bf5857a84fd61dea1df58591857d609860b428cfac37fc23eb17b5050347bd61cba09f68b7ac37d435eb059d02c144bd61f621cf585cd853d614b618f58239843d609e61f7585b585dd6161618748dbac3cd40a1113758500875d61bea157585c2865d61f0a1175825d879d60b1e167585b7869d61dde12758eda871d61d4a14758eea838aa30eb0509083ac3cd41de91fb582398286a2f6b0e5d021d46ed6176e13b5827683fba3b6b0b370adac13b41c5d19b587b5846d615ea1eb582c185ad60a361ab5822d864d2256b0e2305ee472d60b0614b582c5862d6171610b5823987cd60ae6173585cd86cd61ed61335828d874d615ea1535877a864d62c6a0bdc889ac393c3c6b055f0dea458d61d8612348d1ac15cc0a551235871182d0a386b09f50a1ac29b4306b0b6d0286440d613ea1fd5823685f560ada050c8deac4e941d0513d588aa82d0a3bab052b0aeac11cc33ab057308eac102c3dab0b9b0b6ac3dac22011ad585ee84b561f3a1cd5825682e3229ab0df50c6ac162c21ab0b8b0faac4e542eab04730daac15cc26ab0aeb0eaac146c2aab0bdd0caac3e7422ab055d05c6479561402165586fa869560b06125587648715613921455870b8615609ae105586eb87e5636ca1795882286e561c46139582c1876560b161595823986656173615a088cac37d43d2b05830b4ac3ecc352b0e73094ac3dcc392b04730a4ac15cc312b04f3084ac3e743e2b0a5d0e7245c5608021b1585d884c56082a1d158ed28545616a2191587a8844560b221e158580858561c220f708d0ac2804242b0df50e0ac3b24282b0b870c0ac499436c91015820087f96176217e584f086f961bc2055089f2c3ec43bcb0df90af2c160c33cb0ab908f2c3ae41d091ee586fc85b9609f21ae5827e84b960aba0f228e72c286c29cb045b0c72c37ac21cb0b8d0fb2c2f742ecb055d05a146d961402136586fc875961bea156584e4865961bce116587cc813a23ccb0df90b32c379c34cb0f990cd0449961f621c6582c585196171618658239841960ae61fa5820585e961ed612048dd2c10a40ad113a58251851823b4b04150ad2c3a4416a119a582008469613ea1ea582b185a9615261aa585e984a9616021ca582b4852961452050c8c52c1054214b0f450f92c64942e4b0e910d92c2d44264b0f250e92c2f8c2a4b0b630529464960802112585d887896082a162587a2868961e4a122582298709614a6142582318609616c6102587d187f160a2617c585f186f16160213c587b8877161c220f508ae2c2d8c17c519c5857c837e2238b05830f62c2e6c2d8b0e5b0a2246b160b0612c584ea8731615ea14c58da28631616d610c5873e87d1608e6174585cd82d0a368b0af509a2c120c3a8b0f6b0aa2c15cc0b35194585d88451617c61e458589869122c8b0b1107b8469161ee21245858881542388b0b310b40451161e460b428c22c153c2b09104585ee87e1609d21785828d86e160ae60b8a89c2c3ba43b0b0fc102744561637f21c048cc2c3ec4230b0aeb0f42c27ac2d0b04730d42c15cc250b0b6b0e42c382c2409148585b282792310b056502d2442161bf21f0586fa85c16145a1b05877c83c8a260b0f310758474161f6215058255864161556110582398781614e6160585b586816141612058b8c81422380b0dff076f450161402180585908401609420fe48ffcc28042ff30f610dd046fe6140213f987d8877e61bf215f982c1867e61ca211f98f6487be630b216f98b8c86be638b212f989e0873e622b214f98b6c863e617ba10f9850d87de60a361779823986de60ae6137987d9875e6081615798565865e615d61179854d879e617361679872d869e61de6127985c5871e60a56147982cd861e62c72107987ba87ee615ea) (ReplayFast.packedGroup 6 0x1beb871984fae16261deb8559857ae1fa619eb8e0e847ae13ea1eeb874185bae386a1aeb8dea84bae0a1a1ceb8201853ae1ffa18eb87fc843ae1c7a1f6b85e18290a2ed7054d02b446dae2156136b872e82dda3ad70fe30ab5c284c32d7046308b5c138c3cd70dd30b35c394c23a51a6b84fa849ae1d061c6b820a851ae3dc6186b8cb1841ae094a1fab8ad585eae1fba1bab821e84eae17fa1dab8d558710a2b5709f50cd5c650c2aa511ab84fa87aae082a1db28b55c275417bd1aab85fc84aae383a1cab87fe852ae0a2618ab8231838ca21570be90f95c3ec42e570df50d95c160c265713dd0e95c3d742a570a1b0c95c11cc225709f30f15c112c2c57054b0d15c2e6c24570e5b0e15c37a428570b430c15c2c642057197d0fe5c38642f970f890de5c3ab41e4513cb89ee8772e0b0615cb850d8672e1c3611cb823987b2e14e616cb84f986b2e081612cb82258732e0a9614cb85cd8632e1cb610cb84e587d2e1686174b82ae86d2e1cba134b8fc58712a3a970fe30aa5c384c3297046308a5c3b8c3c970dd30b25c12cc34970f330925c70d43d051c4b87d88512e1bd2184b82bc8412e09e2197c8fc5c3ec42f170df90dc5c37d427170a790ec5c11e42b1705090cc5c37a423170a750f45c3c8c2d170ead070c46a2e0b06128b8d858722e27ba148b850d8622e08e6108b85cd87c2e1686170b82ae84cca361713dd0985c160c3a170a1b0a85c386c3217051b0885c11cc3c170a730b05c15cc3417040b0905c2e6c38170f1b0a05c39ac30170b430805c157435651ff3850085fce1bea1bf38d4984fce30c21df38ffc857ce0b5219f38256847ce0b5a1ef3826085bce17ba1af3821084bce0a361cf38d1a8169229e709f50c79c378c21e70be30fb9c118c2ee70b630db9c374c26e70a530eb9c14342ae716b30292465ce13ea1173853b879ce1f0e167386ed869ce3dc612738cb1871ce0a1a14738bd9861ce1d6e107384ea87ece222605768bd9c27d437670f4509d9c5acc34251db38f71856ce32c619b38d09846ce1e8a1eb3828685ace089a0f248d59c3ec425670df90e59c2f5429670a7d0c59c3c0c216711c50f99c2af42e670a750d99c29e40a11133382da8504a3a671e330a99c3ed4326711c50899c3df417a91e3382c1858ce16861a3387da848ce14fa11c48e19c160c28670b5d0c19c2f7420670a1b0fe9c2c6c2fa704730de9c2dcc27a70b9b0ee9c13ac2ba70b430ce9c3ed415e911d38e6183c923da704950b69c7c0417b91ad386fa84b4e1cea1cd388e28534e1d5a15c88c69c2d2421a709d90fa9c488c2ea70b630da9c2f8c26a70b130f9e4754e08b60b428aa9c376432a7101d08a9c488c3ca705690b29c707434a70b630929c124c38a718bd0b114514e383a1cfc8c29c280420a70fa50fc9c2e942f270b450cfe46e4e1436139387da87d123b270f9d0f814564e082a19e28cc9c3974081d1193820a87a4e32c616938f718444a35270f150949c46543c251c9386fa8524e17361893822d8424e08e61f1382b985c4e14361b1384f584c4e39aa0bdc8e89c13542a270ed909824644e084604828889c40d429c51e138a6a8584e3ff209e88d09c658c242704150e09c3d140a49141387be8471230270fe30809c384c3fc704630bf1c3b8c37c70dd309f1c12cc3bc70f330af1c40d43d0519e38f518478e206a1ee385e985b8e29861ae385b184b8e16261c1c8e71c2c241ee114e384fa8638e169210e385ec87d8e15aa1763883186d8e3886136388518758e094a15638726857f232c7045308b1c294c3cc704630b31c2d8c34c70fa30931c144c38c71c1d0b114518e09aa186387a285bf220c709f50fd1c2d242f470ad50dd1c530c2747050d0ed1c13142b470f250cd1c114c23471f7d052947a8e1eaa16a3884186a8e1e8a12a38e0e8728e1e4a14a38a9e8144a31470e4505804428e09661f23855985c8e1d661b23823184c8e16c61d2387718548e1bc6192382b18448e1e2617148f11c29f41685162385f18688e162617148911c1004384709f50a11c158c30470a930811c294c3f870e690be1c15a4378711c309e1c14343b8719a50ae1c2d343387052105924470e08021ec3826285b0e15521ac3859284b0e17820b008e61c51f413e914c386e98630e17a610c387e987d0e08c6174385b186d0e1dc6134386f18750e16261543857185c5232870b4d02864450e14520b008f21c294c2c870f250d21c131424870ac50cd24710e1c6614438fbe814ca30870f3302014410e1d061f8387f185e0e1c261b83823184e0e1dc61d8382598560e1e6619838dea8700a23070e93073447a0e37aa0ffc8b41c2d0c35070b9b0941c11cc39070a6b05ea4520e08061883855986f522107041508fe47c0e27ba0b8c8b81c37d43607041d0981c27b417191d0386fa8540e1e46190387a68440e145a18028f01c11cc0815160386fa8680e085a120387168279238070a430a01c2ef41ff9180386fa8400e153a1ffd85c685ff61fd61bfd823982baa27fb04730efec2dac1de915fd8dea8100a33fb0fc50260447f61e8a1efd87aa85bf6314a1afd82c884bf6156a127c8e7ec767429fb1c7d092e463f61fc610fd820987df608c6177d85b186df61f46137d8289875f617c617148abec3ffc1e3d197d8500845f61ca21e7d858c859f61c321a7d85508294224fb0fff083e471f62b8a1f3c8a3ec39b430fb0f6d0286441f616a21fbd86f185ef608c61bbd82a984ef616a61dbd823282b922b7b0df50cdec2dac237b0f6b0f5ec11cc2d7b05730d5ec2bac257b059b0e5ec2e34297b0f3d0541462f608c60fa2885ec16641bf11f3d85d885cf6082a1b3d85a884cf61ea21d3d82c8859122a7b04630229464f60802113d86e9878f617a6163d87e9868f608c6123d85b1870f61dc6143d87f1860f615c6103d875887f76160217dd851086f761c62194489eec37e43bbb0f5d0cee457762a8a051a8ceec166417b911dd825e82e323dbb0df90b6ec37d435bb0583096ec166439bb0a5d0a6ec3e7431bb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b0cd7c11cc235f054b050c47abe1bea16af82c186abe15e612af8779872be08e614af82b9862be15d610af85cd87cbe0a36172f8aaa82d0a365f0405095d44cbe17421d2f8257878ba2a5f0df90c97c37d4225f18d702c1478be0a4e182e8b17c37d4345f05ad0917c12b4385f0ba50a17c7d1c17b9182f8d47840be2f9e1fcf87308633a2f9f0e7b0de7c3984279f16cf0ee7c473c2b9f14cf0ce7c713c17dd11cf8cc787b3e14c20de68b67c162c359f13d70e5a44b3e3da61ccf87ae859ea299f1a4f06fc4633e140210cf86fa87d3e170a174f825d86d3e1c5e134f87d28753e1c56154f82958653e08e6114f82b98793e0816164f8ad3840b2349f0b050927c121439ad1c4f852e8513e291a184f8b3d8413e0ae61f8f8fcd85e3e0a5618528dc7c160c271f0a1b0ec7c3a6c2b1f191305ee4663e1402118f86fa87a3e1d92168f84e482ba2351f0df90947c2d54391f1d970a47c2b64311f1da70847c29a43e1f0a390b87c14e4361f04390987c157c3a1f0e610a87c393c321f04010887c27d43c1f0e830b07c37fc341f0b490907c1184381f0fa10a07c2c04301f0fa30807c298c3fef05630bfbc3d8c37ef0ae309fbc118c3bef0e630afbc2d8c33ef04e308fbc3b8c3def05930b7bc2e4c35ef09d3097bc10cc39ef0e330a7bc16cc31ef0ed3087bc2acc3eef04d30bbbc3f4c36ef0bdf09bbc79dc3aef0fdd0abbc10f432ef0ff508bbc2834290d1e77872e859de173a1a778dea849de2fae1c77883b851de2f6e1877854c83bda20ef0e0f0fdbc3ee41ded17b785d886ede13ea13b78741876de1bfe15b785ff866de1ffe11b787fc87ade1d2a16b7870786ade2a6e12b786fe872de080614b785e1862de1b9a10b7852187cde1dda173787a186cde149a1337829a874de1e120a588a9bc27d4326f0e83089bc2cf43c6f053d0b1bc1434346f0a43091bc16f4386f0b790a1bc3f0c306f0ffd081bc123c3faf0bcd05ca45f5e1daa0bee8debc2984146d13d782398775e081615a68aebc280433af0df508ebc3b243daf09c90b6bc6d9435af1045096bc2b7427291cd78ad38535e3a4e16a68c6bc3e7421af1ff30fabc724c2eaf0b8d0dabc5d1c26af0b430eabc2bac2aaf0eeb0cabc101422af04730f2bc29cc2caf0e2b0d2bc2dac24af0a1b0e2bc122c28af042b0c2bc2f7420af0e230fcbc13742f2f19850dcbc13d4272f0f650c434765e1402159786fa8665e0b061197855787a5e2dce1697876486a5e1392129784ed8725e0b1a14978af38625e14c210978db287c5e1bce171782c586c5e1716131787c58745e272a15178f2a8645e208a111782398785e0ae6161782798685e09ba121782918705e342a141787858605e1f96101787b587f9e165617e7827a86f9e1eca13e78c438779e1cc204968af3c37e433cf0f4908f3c2dd43dcf0a610d0a45b9e29aa1ae7873084b9e288e1ce786fa8539e274e18e7875d8439e3a4e1f678b5385d9e2b4e1b67898384d9e1dd21d67852e8559e35aa196786fc8459e0b061e67850d8599e16361a6782398499e16e61c6785cd8519e1796186785a18419e1d0a1fa784fc85e9e0a461ba78591849c2274f1dc70ed3c2984156d15a787d88669e1bf211a787a487a9e099205088b53c37d4354f05830953c102c394f0b0b0a53c11cc314f04f30853c286c3e4f0a5b0b93c2f74364f0f9d0993c297427a91d2786fc8549e0b06192785758449e13d61e2782398589e0ae61a2786e58489e14361c27822d8509e17ba1827852e8409e16861fc7829185f1e1c461bc7874284f1e1e9219848ee3c37e42b8f0df50ce3c4654238f0ee90f63c39ec2d8f0a5d0d63c7fcc258f0f9d0e63c2e34298f17470c63c3d24218f0b750cc247d1e346a051a8ba3c37e4368f0df509a3c160c3a8f1c930aa3c2e34328f0b4308a3c2bac3c8f04730b23c372c348f0a1b0923c3a14388f052305ee4511e1bf2184786fa8411e0b061f87858285e1e080a1b87895d84e1e14ba1d8787ce8561e171a198785758461e13d61e87823985a1e0ae61a87850d84a1e08b61c878bb682f72290f0eed05fe4621e14021087876a87c1e0b4a1707851286c1e0b4215ac8983c29841e6d1d0784f58541e0ae61907856e8754a220f0e5d05234781e082a16078f718681e398618d28903c67b4092d1c078a468501e0ae6180784f587482200f0545075247fee092a157c8bfdc3ffc37f70a8f09fdc113c3bf70ecf0afdc373c33f704950b3d447ee0b061efb857a85bee16d61afb823984bee17361cfb85a1853ee3e5a18fb8211843ee1bde1f7b872a85dee206a1b7b8f5183aba26f7186d02c1475ee1bb2157b8ece8514a32f7041508bdc658c3cf704c50792459ee1bea1a7b8dc08748224f70fb10e3dc37d428f705830c3dc2ffc20f70fff0fddc10d42f770a350dddc395c27770faf0eddc2cfc2b7704bf0cddc3afc2377049f0f5dc12542d7704f50d5dc696416d512bb87d8872ee1bea14bb82c1862ee17fe10bb87ff87cee091a173b854686cee0b1a133b8a1d874ee086a153b851a864ee167e113b824f878ee092a163b827a868ee09d6123b85b9870ee163613dc8a1dc5f6c3fb5183b8239840ee143613dc8fedc2ffc1ebd17db873d8636a37b711ab09edc2dec3bb709d50aedc464c150d19db82c18476e16ba1edb85ee85b6e14361adb823984b6e09561cdb85cd8536e3fc213c08c6dc149c28b510db82c187d6e144e175b85ae86d6e17ba135b8dc986fe23ab704010aadc374c32b70fd308adc118c3cb70ee30b2dc3f8c34b70ae3092dc3ac438b70b3105804516e2afa185b824a8416e14ba119a8fcdc160c2f370fb30dcdc39cc273704730ecdc15cc2b370a1b0ccdc116c3ec9119b87d887a6e0b06169b89e586a6e16ba129b85ee8726e1436149b858d8626e08e6109b85b987c6e0816171b82a586c6e1736131b82758746e1686151b87da8646e2e32111b8d69814223c370a61029b4586e08021a1b85808486e1f461c1b82b18506e15c6181b82318406e16c61feb877185fae1726) (ReplayFast.packedGroup 6 0xdf51028c596417b93f9186fc8be460b063791876689e461eba3b9185ee8ae4614363391823988e4617363d91872d8b64616863591877c896465122399189998a6461e4e319188d588646144e3e91886d8ba463c66369187da89a46088e3a9187738aa463dca3291879188a461bb23c9182768b2461c8e3491875e89246355638918ea58544a51230e991848c111c412313dd1f88c3d745e231ec91b88c286c4e2318ff1d88c11cc13e52b1186fc8cc460a0a231185ba8f44617ba2d118fda847126a231fff1288c297472230df91488cc684622304851088c28147c23148d1708c15cc6c230ef31308c28ac7423052b1508c27ac6423049b1108c166c782326e11608cb784682337e11208c70cc70230df51408cdf846023058d1008c4dbc7fc321e117f0ca7843da537e1850089f860b063be196408af8613b633e185c388f861f023de18a7687b4a5bc30a011af0c37d44bc30b851cf0c3e141d4929e186fa8c7867282058290f0c28047dc30f411770cb8046dc30e5d0f9549b8655c23ae1829389d8255c30a011970c390445c305411e70c38ec59c30f3b1a70c13ec49c30b071c70c2f6c51c30ebb1870c67d441c30e991fb0cdd845ec31c330abf4dd863c0e047a93b0c7b4c76c31f0115b0c4dec66c30e5d11b0c3e747ac3266116b0ce5846ac30a5712b0c2ebc399d396190b08a5860b0a3161858b8733a42c32a611f30c285c5cc30f5d0bfd4d986398612229330c275c74c30aef0e674a9865b4232619e3088986092e18be9e30c818458c31ccf1a30c379c48c30e971c30c2f9c50c30fd71830c3a643af5206186fc8fe861c722fa199d08de862cf627a186f38ee861d2e2ba194d082f9a67430df511d0c2cb47b430abd05814b686166e35a18717896861e5e39a1827b8a6861d321e0698d0c280443430df51f50cac845d4305851b50c2e144d430f851d50c12ec55430ec71950c2a3c45430baf1e50c2bbc59430b371a50c4fbc49430e991c50c3a9451430e2f1850cfc844143131f0ad34fc863da62f2189bd8dc861cba272187978ec863c0e04f69590c280466430df51190cc3047a4309db1690c2e1c6a430a171290c2c5c72430a571490c275c62430a811090c3e047c43058d1710c379c6c4313ef1310c3a64744335c11510c125c644338211110c7b4c7843137b1610c397468430e971210c781c17cd382182c18a0862b4e302182058808616163fc182398bf0609e637c1850d89f0614b63bc185ee8af06168633c1826e88f06371e3dc1874b8b70623260fd69ae0c160c4b830e511ce0c3894538328c118e0c569c4383040b1f60c2c2c5d8304731b60c13cc4d830af31d60c2dac55830a1b1960c296c458304e11e60c2f7459830b431a60c3e9449830f651c60c388c1ee928c18f808481a61830df51060c160c7e831eaf17a0c6ffc6e831dff13a0cc1047683052715a0cd9046683148d11a0c15cc7a83052b16a0c27ac6a83136f12a0c7b4c72830f2d14a0c157462830ea510a0c2d0c7c830f651720c4ff4173536418500899061f623a4186fc8a9061ca23241828288906299e3c4187f08b106082234418780891060b02384182708a1062c5e1dae9820c160c408337811fc0c2d0c5f03183b05cd4de061bf2278182ae8ee0617ba2b81850d8ce0608e6238182058f6060a4e2d819e408d6061e92258182648e606299e29818cfa8c6061c762181879d8fa0609f62e8185838da0617b6268185438ea0633b62a81875d8ca06153222818ebd85d0279030e7b0f804b2061402348186fa892060b06388187288a2065c02308182b9882061c163f0187b58bc060a363701822d89c06291a3b0185ee8ac0616863301871188c061f3a3d0187ba8b406171a350187b28940615d6390182398a4061c5631018752884061f4a3e0182508a0025c030a011b00c37d44c030e511d00c14ac540309eb1900c5a9c44030b8d1e00c1514580310071a00c3e94480304a11c00c55fc500304e11800c3c04400304810ad347ffe14d217ff8293865fa37ff0df509ffc761c0b051dff82c1857fe39fe19ff85a1847fe17361eff822d85bfe08e61aff82b984bfe1436192c8e7fc157429ff0a7d09bf463fe1ca210ff875487dfe21b6177f878c86dfe09ca0a5089bfc2f743aff15dd0241455fe380e0df48cbfc37e422ff143f0f3fc12142cff05390d3fc72d424ff0a5d0e3fc523428ff05730c3fc3bcc20ff0a2b0fdfc14ac2f7f0e7b0ddfc7b4c277f1f010edfc4dec2b7f0e5d0cdfc42fc237f18bf0f5fc28042d7f0df50d5fc160c257f0f810e5fc1634297f14ed0cd0462fe27ba167a885fc28043e7f0df50b9fc1614367f0b85099fc3e143a7f0a8f0a9fc2ebc327f0aef089fc37bc3c7f0f2f0b1fc13dc347f0ea5091fc2a64387f11930717450fe1402183f86fa840fe2dde1fdf8c7785f7e0b0a1bdf85c284f7e1f0a1ddf85228577e097619df85478477e175e1edf857785b7e1d021adf822084b7e1e1a1cdf852e8537e2d9e18df89f78437e1d4a1f5f871785d7e1bf21b5f82c184d7e1ca21d5f898f8557e2b4e195f8a468457e3da61e5f82b98597e26f61a5f872e8497e1de61c5f85458517e08d6185f82cd8417e1e5e1f9f827b85e7e15c21b9f820a84e7e15321d9f84f48567e3dc6199f88c98467e0a521e9f88fd85a7e1bde1a9f871184a7e15061c9f85a18527e1cb2189f85cd8427e25ea1f1f823985c7e338a1b1f86e583a12263f05830e8fc102c2a3f0b0b0c8fc11cc223f04f30f0fc286c2c3f0a5b0d0fc2f74243f0e5d0e0fc2d0c283f04dd0c0fc13dc203f1b8f0ff7c3cbc2fdf0a990df7c464c1bdd13ef8715877be0a5615ef8239867be0ae611ef820587bbe2b4e148c8b77c280435df0df50977c3b2439df09db0a77c5b3c36c918ef88b7843be291a1f6f82b985dbe13d61b6f896784dbe14021d6f87d8855be1fc2196f820887b7222df0a010f37c3ec42cdf0df90d37c37d424df05830e37c141428df14cf0c37c3f8420df04110fd7c29742f5f0f9d0dd7c561c275f0ea90ed7c4f742b5f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b1982cc884a256330df9198cc16646a21231984fa8f4661f462d1986e98d4665432050c928cc166472333511148cc4104623309eb108cc6e047c330573170cc382c2b4d361990948d4424c330e4f1d0cc906417bd2a199e0c81002643309f5110cc3e342ed53c1987348b0660ad2341987948450a483309df1c0cc12bc50332e69180cc37e440330e5f1ff4c83a45fd30bb11bf4cb7a44fd30eb11df4c16c457d30ab719f4c383c47d30b311ef4c14c469d12de984fa8d7a61d0625e987f18e7a61c2629e982318c7a61dc621e986e98fba609662ee987998dba60a1a26e98dea8eba640d22ae985de8cba6148622e9871e8f3a608062ce985b682ada69d30a311274c10c471d3161b1474c3dc461d30459080e483a61fb23f6986fc8bda627ba376987bc89da616363b69895d8ada616e6336985e583a1246d311951eb4c7fe45ad337a91ab4c160c4ad313dd1cb4c286c52d3047318b4c2e6c42d30a5d1f34cb22416852e69872f8d9a613ea266997548e9a61fc62a6987098c9a608c6226987718f1a61ba62c6982598d1a61e66246982868e1a637aa286990348c1a608fa0f0e9034c27d47f530ffd17d4c3e341bf937a982c189ea616ba3ba985ee8aea630b233a9850d88ea60a363da982398b6a60ae635a985cd896a60a5639a98ad08a6a61f6a31a985e2886a654123ea98c42813d25d53151307874daa6153226a991548eaa633ea2aa988838caa649523ca89154c397409ed3ca982c18b2a670a234a9852e8fac2495305831c54c4f7451530a1b1854c2c6c415304731f94c2dcc5e53040b1b94c12ac4e530b9b1d94c13ac565315a11994c160c46530e431e94c15745a532c891a94c3ec44a530fb51c94c2f14525317191894c72b41fc9212986fa8f8a614ba2e299ca88d8a66c12262987468e8a60b1a2a2987668c8a6161a222982578f0a651122c2992148d0a61d7631889214c3ec470530df91414c160c605325c91014c38ec7f9313dd17e4c286c6f930b1b13e4c11cc77930b7315e4c102c67930b9b11e4c13ac7b930b4316e4c6dac6b930b231e44497260b0639c99ac48a726153231c9874c8872627ba3ec9850d8bb260a3636c9858d89b2608e63ac982b98ab2616e632c9820588b260a963cc985cd8b3261cd634c982cd89326179638c982758a326168630c982ae883265e923f4993248b5225e930df91ba4ca9244e9305391da4c29f456932b1119a4c67d4469319671ea4c101428b52d4986fc8d52617b6254982bb8e5260b6e29498a678c52675122149853e8f9261df22e4990c48d92635160e849324c27f4749324491524c280464930fb11124c9a2478930fe11624c104468930ea9028c491260b06384985ed8a12627ba304987ae8812614363f89828d8be2616363789823989e260ae63b8985b98ae260816338985cd88e261cd63d8982758b6264d120b429ac4cc6244b1304fb1cc4c2c1c53131bdb023d4c6265912368890c4c37e47d130a051744c14e4466136899fc08160a4d130bd51d44c3ec455130df91944c4ccc451305b51e44c27e424092c8986fc8d2261df236e09244c167c711311ab072f4a2261f62308986fc882260b063f098ced8bc2616ba370985ee89c2614363b09828d8ac2616363309823988c260ae63d0985b98b4260816350985cd894261cd6390982758a4261686310987da884262e323e0982848b82613f21d329b04c12bc7411260985b2813d274130aaf12044a82609ba320987da8882617ba3c0984f28b026143634098239812aa481305831c04cc02450130a171a284c0260b0620099cd88ffc67de22ff189ca8dfc6168627f185cd8efc670a22bf182398cfc614ae23f184eb8f7c6092e2df185798d7c6143625f18cd08e7c617ba29f1872e8c7c668c221f18272855027de30fb11778c37e46de335711378c137475e30fb51578c2f7465e30a1b1178c146c79e30b1b1678c11cc69e305731278c2dcc71e3040b1478c3c2c61e304ab1078c39ac7ee304eb17b8c4f046ee3171913b8c569c76e3050915b8c27e466e3293111b8c2f547ae30a5516b8c11440891357192d8895c652e23971874b8aac252e32a7118b8c125c55612171892e8f9c616c619449738c160c6ce30b6b1338c286c74e312b5027a4a9c65562327184eb889c61fae3c7188c98b1c615323471872e82f9a48e309f51c38cdec450e30a0d1838c3bfc40e30a771fd8c37645f6304ed0d354dec6676227b182bb8eec646a22bb18b55838fa6763103511d8c65ec7b6304a516d8c56ac32e535b1872e810da4b630a5715584e6c60b0629b184ea8c6c65d6221b1852b8d1427d632ab105a14bac61bea36b182c189ac665623ab1824b8761a55630add18284cac61bf222b182c18f2c642622cb185028d2c60a7224b187018e2c6466228b185a18c2c6173620b19c288fcc608e62f3184eb8dcc61f2e273186f38ecc614362b31874c8ccc64ea20bdc9198ca4c47a630ab71698c3a646a630e5f1298c167c726309df11a84a4c609ba313187da8f442426309df13184f8c615da2e3182198d8c63efa0a329318c37d4746305831518c834464630bdd1118c286c7863051b1618c2c6c686304731218c15cc70630b731418c102c60630fcb1018c12ac7fa30aeb17e8c2e6c6fa30ef313e8c2e2c77a304eb15e8c2d0c67a32dd111e8ced443a413dd1877c82c625ba30df51ae8ce7444ba30f970e904e7461bea29d195688748263a30a0110e8c3ec47da30fe11768c28446da305811368c11ec75a3042506f24ab46140232d184ed88b461f023cd18f328b3462b4e34d182128934646a238d1874b8a3461f6a30d18a42813d241a333511fa8c3e5c5ea33b511ba8cad444ea323510aa04ed461d322b518aeb8379a66a3245102c148d463dc63d5188d58b5463986197a9aa8c37d44aa319850e904e5461402295187d88c5460b06215185a08f9461e822e5185f88d946168e265185638e946154e2a5187b38c9461702225185788f1461b8e2c519fc88d14660a224518bb68e1461bea28518a038116a60a3) (ReplayFast.packedGroup 6 0xdf51af2c3ed44bcb146d1cf2c2dac53cb047318f2c152c43cb0e5b1f72cdb945dcb108505c64db96140226e586fa8eb961d922ae584e48cb961b9222e585408f3961f022ce586f38d396093a24e586fc8e3961ca215509472c280461cb0df91072c37d47ecb050517b2c569c6ecb040b13b2c282c76cb047315b2c29cc66cb0b6b11b2c2d2c7acb0aab16b2c156c6acb2e6512b2c3ed472cb0f7514b2c3c8c62cb1ea910b2c27247ccb0dc9070c4b9961bea366596328999664ca3a6582c68a996548a19409932c410444cb18811e32ca1941e6d2c65825b8d1961d2e18809232c2bcc70cb058b08a84a196548a04b69832c126440cb0a991fd2cd4445f4b0e5d1bd2c10dc4f4b0be70c404ee9614362ba589eb87c02674b0aaf11d2cc6947b4b0a9916d2c3a646b4b39a512d2c397415ed39a599548a696093a0ab698d2c37e4434b2c251f52cd0945d4b32251b52c2d244d4b39191d52c3b54554b27251952c2adc454b0e5f1e52c1274594b3e591a52c28e4494b04391c52c383c514b2ea91852c384c414b10431f92c3b8c5e4b0aa31b92c14f43085272585348ec9613ba2b259e6c8cc960802232585d88f4961bf22d25872f8d4965c72252587878e4961fb2292587078c4965fd2212587de8f8963a962e2582d88d8961d6226259cc28e89608622a25829887112644b09dd1c6c4889608c63c2585b18b512584b30251a12c2d54484b35111c12cc464504b104105f74c0960b062025872e8ff161f3a2fc5852e8df16168627c585f78ef1616922bc594e28cf1617ba23c58a678f7163da62dc5850d8d7161daa25c582398e71615d6334494e2c37e4638b104110e2c12747d8b0eeb1762c27ac6d8b0a731362c15cc758b0df31562c2d2c658b0e0b1162c292c798b15a71662c37a4698b1b811262c3b54718b0ab71462c397c618b2f451062cb8e47e8b04f907874bd161dee3745855b89d167d323b458544865f2568b0f9d19a2c37d4468b0b8d1ea2c8da451312d4587198520a6a8b0bb112a2c756c728b053112c24a5161bea314587158851608e63e4585758b9161f3a3645852e89916710a0b8c9d22c38c41d612a4587308464a648b0edd1122cd114788b0f911622c11a422e1344586fc891160b063845876e8a1161cba3045852e881161bd23f859ee882d0a5f0b04011bc2c3c944f0b04a51dc2c2b1431452b8585098ce16550a238582718f6161cda2d8582548460a6b0b157304fa496161fa20f709cc2c28c40b6129858f718c616082a21858e618fa162ea61e429742c6db40ad1368586fc89a16160a1b2e9d42c730c1cd12a8587f18ca161426228582318f21609c62c8586e98d2161d2624858e6188c62710b05831442c38ac610b052b1042c11cc7e0b05731782c2e6c6e0b051b0fb249c1614c20dda9d82c29841f6d2b0586fc8cc163f3623058f578f41629aa2d058ff98d4166b72250590828e4160a0a29058fed8c41632ce13dc9082c37e47c0b0bff1702c3a146c0b14cf1302c2efc740b047f1502c3bec640b05a71102c155c780b0acf1602c11bc680b053f1202c37dc700b041f1402c2a64600b0e611002c3ec47ff3327917fcc13c46ff30ea913fcc280477f3058315fcc2ffc67f30e5111fcc3ba47bf32db916fcc2b846bf304a112fcc3c8473f334f914fcc29fc63f3119310fcc3e7c7df30b5d177cc2f746df31c59137cc286c75f336b9157cc11cc65f30beb117cc2e6c79f30bad167cc288c168534f986fa893e60b0638f985ff8a3e63bfe30f985aa883e642f23f7982ae8bde616ba3779859689de616863b7987cf8ade61f363379822d88de623563d7985398b5e60ae6357987ef895e61f56397982b58a5e61756317982ba8f2e242f305831f3cc2f745cf30a1b1b3cc11cc4cf30beb1d3cc2e6c54f31e2305d64c9e61402227997dc8f1e61dd22c7996dc8d1e6098224798f958e1e61f62287985ae8c1e617ba20798e2c8fee64772140497dcc3ec46f730df513dcc12b477730ead15dcc2f7467733d1111dcc286c7b730589175c4b6e6270a0a009adcc160c4b730dcb1cdcc2f2c5373047318dcc2dcc43730b9b1f5cc2c6c3ec92eb98f01814226d730bff135cc16a475730ee9155cc464c65730f9f115cc2d7428093cb982ca8155259730bb11a5cce4e449730b711c5cc2ce451730a17185cc2a3c417304cf1f9cc3b3c5e7314cf1b9cce3644e7335111d9ccf96456730ed5199cc2d54467336a91e9cc2d245a730bd91a9ccf2a44a730ecd130c4e4e613be29399e6c8c4e61c4a21398b7a8f8e60a9e2a38971cc11f471213639823e898e6302615129d1cc3ea41c312a399c6c8c8e61f5e2239961c8f0e615321ef4961cc3ec468730583121cc2b5470733619141cc3f5460730435101cc28d47fb30e3517ecc395c6fb305af13ecc464c77b30b9f15ecc397467b30df911ecc37d47bb30edd16ecc2f746bb30a1b12ecc2c6c73b3047314ecc2dcc63b3044b10ecc152c7db304ab176cc13ac6db30de9136cc279475b304f5156cc796465b30505116cc16b41c313cd9986c8b3661fde34d9870f893661f1e38d99b0c8a36616aa3510986cc157c41b33d591facc2a645eb316f51bacc8aa44eb32b591dacc39741eed2b5991ac8cd663dea32a891acc395c76a13d5985ec8b566172e355985a489566155e39599e2c8a5660a9e31598b7a8856616be3e598a678b9666a2236598a6a8996635263a5988ca8a96630c23259852e8896616d2152e9e2ccb26458b3054f1a2cce16448b316f517cc4e1661f62285982c18c166086a2059851a8fe662c76127a97cccd4446f330b5513ccc3b546b313b9982c18ae6617ba3399852e88e6615ba3d9987ae8b66670a20b429accc160c4b332a991cccc2f7453330f9d18ccc297443331d07144c4fa6617d22e9990b88da661bd2269982488ea6615ba0b18954cc286c65330473114cc2bac79330f9d144c4b26615be349985af892660a9e14ce9c4cc2a14299d289986fa8c266171a20998766890627e33054505c64bc661bf23719958c89c6616aa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x236d82258f5b61c962d6d82398d5b616e6256d85b58e5b60a16278c94b6cc9b462db0b970b81485b60a963e6d85a58b9b608e6366d8539899b616d63a6d85058a9b62b4e146c9936c37e444db27ad02c14f1b61dc22c6d826d8d1b6150e246d85ed8e1b61e3a2fcc9436c37e460db05831036cfab47f5b057717d6c379c6f5b170313d6c3bac775b09eb15d6cc464675b0a7311d6c15cc7b5b0a0316d6c156c6b5b045b12d6c2974735b0b4314d6c3ed4635b198510d6c27e41e453ead86fa8bab61e3a36ad85f689ab61c3a3aad87eb8aab6171a32ad9be688ab615d63cad823989632595b0a7b1a56c389c5f9924ad84fe8e2b6679a28ad875a8c2b61f6a20ad97168acb27e5b0e831796c3ff46e5b04031396c2ef449a93b2d872e83f6a565b05831996c2974465b0b431e96c2e6c5a5b0a5b1a96c11cc4a5b04f31c96c29ac525b0b6b1896c2c2c425b15a71f16c2f5428d92e2d85008d8b61f62262d82c18e8b61dc22a2d87f08c8b61422222d826d8f0b65f9a2c2d9c168d0b614e6242d87cd85682705b0df51416c10ac605b0aab1016cc7447f9b0e2d06f24bf36265e36189be6c62044f9b09eb1de6c15cc579b045b08884cf361f6223cd86fc8f7360b062dcd90668d73617ba25cd850d8e736163629cd82398c73616e621cd82058fb361f962ecd82558db36173626cd872d8eb3609d62acd89e08cb362e3222cd852e8f336774a2ccd939a8d3360a1224cd85a18e33613f228cd87918c33616ca1ba89066c37e47e9b0df517a6c160c6e9b358d13a6c2994769b0a5d15a6cee34669b284d11a6c89347a9b047316a6c2dac6a9b0f9d12a6c2d94729b0a9d14a6c13d4629b0a2d10a6c14147c9b15a71726c282c6c9b0b0b1326c29cc749b04f31526c156c649b0a5b0a22489360b063c4d85cd8b1361cb6344d85a189136210a384d87ce82a72509b0feb1826c106c409b04731fc6c15cc5f1b040b1bc6c3dac4f1b15a713044ee36471a2b8d82398ce365b1a258c91c6c2bac7b1b188116c6c39844e19358d87308a6324b1b18811cc6cac346231298d85008c6361f62218d86fc8fa36691a2e8d87208da361de2268d89e08ea3637f22a8d87558ca3616e6228d85ad8f236461a2c8d877c8740a691b0df51246ccc34711b0bed1446c3874611b270d1046c2e347e1b0aeb1786cc4646e1b0473158649c3615b63b0d87438e832561b33d506fc4cc366c1a230d82c18f4361f3a2d0d852e8d4361686250d85cd8e4361f36290d82398c43614e6210d87f58f83615562e0d8b0182a726c1b05831306c390c64193a0d85348a8367cea2c949906c8034441b0f9d1e06c9bd4581b04731a06c102c481b04ab1c06c569c501b16031806c8fd42059200d87ce8ffd64dea2ff596fa8dfd608e627f58b8c8efd609562bf587b58cfd62c0623f582b98f7d608360a9c96fac3ec46beb0df912fac9bd473eb047314fac102c63eb0fcb10fac12ac7deb0509177ac27e46deb1ba908e249bd61bf23af586fa8abd61fd632f5854e88bd60b1a3cf58b018b3d61d5634f58e82893d616e638f584fc8a3d616b61d02987ac280441eb0df51fbac160c5eeb0f851bbac11144eeb0f0d1dbac3a3456eb0b3719bac2a7446eb0e991ebac3fac5aeb1bef1abac11cc4aeb0f2f1cbac12ac52eb0b9b18bac297442eb09dd0f084f9d61bf22e7587cc8d9d645aa267582728e9d6155e2a7587d88c9d61bf2227582c18f1d6776a2c75851a8d1d60a862475857d8e1d61d4e2875872b8c1d61be220758dfc8fed616ba2fb593da8ded6090a127a93dac277459713bb585008aed61bf233b586fa88ed67baa3db59a9a8b6d61d9235b584e4896d6179239b585c38a6d61c2e31b58540886d61f023eb582c68bad643aa36b5823a89ad61d6a3ab587da8aad61f2e32b585a488ad617b23cb59b1c8b2d61fce34b5821c892d6416a38b582398a2d617e630b582588fcd2416b0e5112324fcd615962f35854d8dcd615fa04d8939ac286c766b0b1b159ac11cc666b0b73119ac102c7a6b04eb169ac569c09e9353587d8894d6706a393587a38a4d613e23135996a884d616ea3e35875a8b8d61e9e3635911a898d659723a3589f28a8d6310232358dfe8372a446b0df91e1ac2b64586b04391a1ac2c3c486b0b491b1c4e0d61bf2283590948c0d63102203585758ff5613d62fd582398df560ae627d5822d8ef561dba2bd588888cf56308a23d587a4852a27bab0a0116eac3ec46bab0e4112eac282473ab212914eac2fb463ab09dd09f04875614023ed586fa8bb56139236d58aa0844624dab0fb11d6ac395c55ab0df1196ac3b74308922d5966a8f3562326059e966ac2a6469ab0e5d077b493561c7a0a429c6ac2adc51ab0df9186ac3e6441ab18811faac27ac5eab05731baac116c4eab0bd919d24ed561bf22b5582c18cd56572a235587cc8f556232a2d5594a28d556299e2555949c8e5566c322955856c8c556140a2155876a8f9563ff22e5585a48d9566d52265591b48e95670a22a559b4a8c95608e62255850d8f15617ba2c5587ce8d15614ba245599a28e1561686285587758c1561c46205597388fe5614e62f959aa88de561eca279582458ee560856188695cac12dc672b269511cac3cdc7b2b0ed516cac2d246b2b0bd912caca654732b04991b544a656217a31958a678865677323e95850d8ba5608e6369585758ad124d2b0e251d4ac1054552b38d9194ac1264452b19631e4ac7b8c67612c9586fa8d256623224959dd28e256582a289585cd8c25614b6209582398fc5609e62f1585b58dc56161627158ad38ec5625ea2b158a368cc5615ea231585da8f4561cba2d1587ce8d456622a251585c68e45627ba29158c4082ada622b0df9108ac37d47c2b058d170ac379c6c2b0e97130ac3e5c742b0be7150ac3e64642b0a99110acd444782b15930ca04b0561bf234159832890566632381582c18a0561f3a3015852e880561bba3fe584ee8bf96168637e5947289f96205a3be582b98af961de633e585c588f965bca3de585cb8c9925bcb) (ReplayFast.packedGroup 6 0x21a3885e8fa8e1dba24ac9751c27d46d470fa31351c158c75470ae31551c118c65470b631151c3b8c794704931651c38cc69470ab31251c3f4c71470e691451c6f5461470ffd1051c100c7e470fcd1791cc8640a19372384fa89c8e082a3b238f718ac8e32c633238cbd88c8e094a3d2382868b48e5f0a352387268948e1f46392391128158a524705271891c55f4424704951f11c2b7c5c470aaf1b11c153c4c470e7b1d064e88e1c422a23876082c0264470eb11111c16c4784705311611c2cc47405342382728f80a48472cc31c11cd444504731191811c5c0c0aed202387d88ff0e1d362fc382cd8df0e08e627c382b98ef0e08162bc387b58cf0e15ea23c3877a8f70e08ea1b7496e1c37d46b870a8312e1c29747387137b14e1c52b463871e3308ee4870e1bea3ec390b68bb0e28da36c3876e89b0e16d63ac382398ab0e743a32c3822588b0e17363cc38296845c2598704471a61c39dc49870b371c61c38dc51870bdb1861c16dc592920c3875a8fd0e15ea2f438d628dd0e368a274385be856f27687041515a1c658c66871ee3123848d0e0b063d438a368b50e16d6354382398950e0956394385cd8a50e14ba314389bd8784242870df91f21c37fc5c870fff1b21c2e844c8737831d21c3a74548709cf1921c3cfc44870e7f1e21c2dfc58870a9f1a21c2e8c488704951c21c37e450873cfd1821c298440870fb71fc1c3e645f07049d1c7e4de0e14c227839ac18ae0a77073e0307dd4ae0e1cc20bee99c1c157c470711351ec1c397c5b07310307fe4d60e6a06258387ff8e60e1e3e298386fc8c60e380a218385d18fa0e534a2e838b7a8da0e1bbe268386fc8ea0e59062a8385db8ca0e1c6e228386ed8f20e0b321e2e9641c37e469070f991241c153c71070b5f147e4a20e66060df49841c37d44107104119814fc0e0a3a2f0387f682e326e070df91381c37fc760705a31581c2e8c15fd330387d288c0e30a63f189e81c14ac5a070a850c164d40e1bfe250387ff8e40e152a2903858a83a7a620709f51081cfcb429013e03885e8900a5c070a5b05a14d80e1d6226039aa2816c2740704011501c2ec464070fa31101c144c7807258505804b00e1d6e340384ea815da48070edd1c01cc3f450073afd1801c9c1440073b051ffec6f5c5ffb26fd1bfec8ff44ffb317d1dfecc87457fb05b71c3e4cff61cc2130691fec160c7bfb36fd16fec4cbc6bfb104112fec27ac73fb057314fec382c63fb045b10fec569c7dfb0a5d177ec7f846e3936fd853083e1a4dfb0a6104f34ebf659fa2afd9e7e8cbf666fa22fd873083c5a79fb0e61050f4b3f6093a34fd82cb893f61c4e38fd826f8a3f614f6132e987ec165c41fb3a7d1fbec2a645efb0e991bbecd6c44efb351d1dbeccdf456fb049d1b544cdf60802237d85d88f5f662fa2d7d98de8d5f61c02257d87388e5f60ae2297d87038aaf262fb040110bec2ec47cfb0501173ec11c46cfb0a71133ec159c65793a7d975e8a9f609be327d853d889f61c4e3c7d923e8b1f60b6e347d851b8fef248fb3dbd18de4e1f65f9a287d98de8c1f650da207d829b8aef27f7b04af17dec8ef46f7b2fcd13decc6f4777b286d15dec29dc677b24ad079b48ef6156e3dbd86fa8b6f6093a35bd85ee896f6299e39bd850d8a6f646d21a5898decbf34437b37cd1f5ec8ab431012ebd85348daf6095e26bd87138eaf614f622bc955ecd074157532bd9a0e8271a457b2b3d1e5ec3eb4597b0bdd1a5ec286c497b0b1b1c5ec11cc517b0b73185ec102c417b044b1f9ec152c5e7b0b9b1b9ec13ac4e7b05831d9ec397477b92b3d826f8ccf6413a233d82af8f4f61cba2d3d84ec8d4f60b06253d91ee8e4f6787a293d88208c4f617ba213d8b538f8f614362e3d858d8d8f608e6263d85b98e8f608962a3d82a58c8f61736223d82758ef72787b0583161ec2bac687b0eeb121ec27ac707b0473141ec29cc607b0573101ec2dac7fbb0b4b17eec382c6fbb0a4b13eec116c77bb0de915eec297467bb19ad05a148f7608023ddd84fa8b7761d0635dd97e68977643da39dd98ae8a7764eba31dd87ee88776087a3edd851e8bb761dfe36dd828f89b761fee3add851f8ab7617fa32dd871988b7616663cdd82318b37609c634dd87d18937615a638dd87498a3760ad230dd8734883761f923f5d85808bd761d8a375d871083e524ebb379d1daec2e3c56bb2c5d19aec292446bb0df51eaece8745abb052d1aaecc4744abb330d1caeccdb452bb236d14f64c5761bf2215d82c18f9761d6a2e5d852e8d976661a265d9a768e97608e62a5d85cd8c9761686225d877c8f17626663a1c962ec37e468bb0bd5122ec2d3c70bb0a6b142ecb3b460bb0473102ec143c7f3b0f7917cec94747439379d820089e7617623b9d86ff8ae7617fe339d87ff88e76683a3d9d857b8b676163e359d892e896763b3a399d85b18a676383a319d85f1886761f263e9d87a98ba761566369d850a89a7637aa3a9d87a88aa7616a2329d858888a760a223c9d87b88b2761522349d8744892761602389d87fc8a2761f46309d87f48ba12413b0dd51f8ecbf345e3b326d0b814dc762082271d85528ec7615d62b1d87758cc7608e6231d85398f47666da2d1d8555827926a3b0e5d05fb494760896391d82a58a4761bd23a38988ec3ed46c39211d85858f87609e62e1d852d856826c3b0583130ec29742d053a1d87ce8a87630063ca8990ec1584260d221d87708f07609b62c1d84ee8bf32683b0a01120ec3ec4703b24ad140ec97b4603b0e41100ec3b847fdb0fe117f6c28446fdb04db13f6c2a1c77db2fcd15f6c5c0c67db0eeb11f6c29cc7bdb0aab16f6ce0b46bdb0eb509e0497b6595a39ed94b682f7a53db047318f6c2e6c22e121ed82c18fbb60a962eed85a58dbb608e626ed85398ebb61f362aed852e8cbb6168622ed87da8f3b669da360c9676cae143a2534ed86fc893b60b0638ed99b68a3b60a0a30ed8ad3883b614163f6d85858bdb614e6376d827989db60ab63b6d852d8adb63a060b4299b6c2dac4c11)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e2b85a48d8ae202a262b9dc18e8ae1baa2a2b84ea8c8ae1bc6222b85f18f0ae15762c2b82bd8d0ae08c6242b85b18e0ae082a282b87a28c0ae1ba6202b85298474a7f9721cb17e5c2d246f9709d913e5c37d477972d0b15e5ca72c67970dd511e5c3b547b97042f16e5c42f46b9714cf12e5c94e47397165917f94a72e1bf231cb87c78db2a43970e251f65c37e45d97054f1b65c16646c3126cb87d88eb2e0b062acb96858cb2e1f5a22cb97258f32e1d722ccb82dc8d32e147624cb87478e32e179e28cb84f88c32e085e20cb86ea8fd2e13aa2f4b8b818dd2e0a06274b85018ed2e16922b4b84ec8cd2e1f1e234b87a78f52e1dd62d4b96768d52e14e6254b85878e52e1fe6294b87658c52e16b2214b87ac8f92e175204b09725cb42c6c97340b1325cbe2c749704871525c2d24649710151125cee0c78970dd51625c275468970be31225c2aec7097057b1425c2d8c609704151025c3d147f170a5307924be2e095e378b84ef89e2e5a163b8b99c58ae2e163a0bde99c5cb42c4717258b1ec5c3f3c5b170b1f1ac5ced0c14bd258b82c18e62e13aa298b84f68c62e70a2218b852e8fa2e16862e8b82e18da2e13b2268b85f78ea2e0b3e2a8b820a8ca2e3c86228b85b18f22e1f262c8b85d98d22e1692248b94458e22e32f624889445c2ec461170e831045c37fc7e170bff1785cb42c6e170f391385c12e476170b831585c3a8c1ff1330b988c88c2e774a3d0b8b818bfca5a1709fd1a85c157c4a17059719054e42e1bf2290b85428c42e1f32210b88168f82e13ce2e0b82b98d82e0ac2260b87398e82e0a562a0b984183c5a641704df1105c277c78170e4f12054b02e655238d89a05c2d546845240b82578ffca70170e611405c298460170a2f1005ceecc0a6d3ff38713897ca5fe7387306fc4dfce623227f38c408efce299e2bf3872e8cfce14ba23f38b3d8f7ce1d9a2df39b428ac126be73e030213497ce68c639f390f98a7ce16aa31f385ec8a1ca43e70bd91d794fbce1f622ef382c18dbce086a26f3851a83dd275e728731579ccdcc65e71c051179c7f6c79e70df91679c2e8c69e716f51279c2d7c71e705271479c2e5c61e70e7b1079c153c7ee70aaf17b9c55f46ee7049513b9c377c76e70ad515b9cdf4c17dd337386fc88dce1bfe3d7385ff8b5ce1ffe35738770895ce1eb63973856d8a5ce14763173859d885ce0b763e7387bd8b9ce1df6367386fd899ce080e3a7382838a9ce17463273824a889ce62323c739dd28b1ce15aa3473855d891ce2082387382cc8ee6250e70a7b1839cd18c40e736931fd9c7f6c5f670df91bd9cef8c4f6723b30e024eece6a062bb3988c8cece4bc63de291d9c55f47b670df916d9c12546b673ed312d9ceccc73670a6914d9c3e64636716f510d9c377c7d6705271759c2d7c6d672cb31359c12747567054f1559cd44465670b971159c39ec79670aaf1daa4b2ce716634b39c31892ce15322f329c59c3aec51670f8f1859c125c41670e2f1f99ca3545f992f3382a78dcce2f6a273385578e83276673d331599c3894666738631199c3a64156d3d3386ef8b4ce2dea35338293894ce169239339d198a4ce166e313385ed884ce1bce3e33871b8b8ce176e36339531898ce71aa2b949d19c3a6454672ea31919cb74c446704631e19c374c586704b31a19c2fbc48670e7b1c19c153c506727d31819c2d7c40670aaf1fe9c37e45fa723d3198c4df4e4a320df893e9c3b5477a72e9315e9cce0c67a71099191148f4e62323dd385cb841025ba704011ae9c3f8c4ba704931ce9c3ac453a705b118e9c15a443a73a2307344fb4e1f5a2ed386ef8db4e1bf226d398698eb4e14d22ad387cc8cb4e2dea22d385af8f34e0a9e2cd38fff8d34e155e24d3873d8e34e0a4e28d385cb8ed5261a725531069c6ed47ea71db517a9cb54c6ea72b5313a9c13b476a70f8f178c4ad4e17b6335386f388d4e59863d53871b8ae4a5aa70e1f1aa9c13b408ed25538b7a8e54e16be295386fc8c54e60a6215387638f94e0b1e2e53859b8d94e386a265386e98e94e17a62a5382318c94e16c6225387f18f14e16262c538e0e8d14e6c06245397498e14e26ea285385428d44260a7054f1029cbe4c7f270e7b13c94be4e1bf2379391c98379a4f2733931dc9cb30c5727044715ca4ce4e1bf223938e1a8f64e1ba62d9385e98d64e08c6259385b18e64e1fc6299385898c64e383a21939b018fa4e66322e93876a8397a6d2704e51349c39ec7527157d1549ce04c652705271149c2abc79270b971649c7f6c69271c051249c3ec471270df91449c160c61270ba31049cf04c7e2704351789c28d46e270e351389c150c762704bf1589c3afc662722131189c38947a273a131689c39746a2709f71289c844c72270bb71489c3e646227049d19ec4844e1bf23e139cf18b84e5d46361387d68984e0b3233d89d09c126454270e991909c9b54176d22139bd183fba7827054f1609c377c68273fe31209c5bd47c05381386ff8a04e17fe3013870a8804e0a2a0fbe9ff1c37e45fc716f51bf1caf8c4fc71fdb1df1c2e8c38092be38fed8cf8e623223e39871870127bc7226316f1c15cc6bc70e0b0b274978e7e060df49cf1c100453c70bb118f1c37fc43c70bff1f71c3ffc5dc7125d1b71c76744dc70b631d71c707455c70be31971c3d4c45c70a151e71c2d4459c70f511a71c144449c70b111c71c2c0451c70a9107b84c38e0b0620e3964a8fd8e14d22f6394b18dd8e217a27639a888ed8e72322b6390e18cd8e2b4e236393318f58e08162d6387218d58e09ba25639b068e58e08e634ec94b1c37e462c70fb510b1ccc647cc710411731c42f46cc721c31331c160c74c7211d0ad34a98e1bf2326385d18b25244c70e731e31c14ac58c71ff914414d18e174224639bc187f6a70c737231431c701460c70df91031cbe8c7f470ba30fed4be8e3fb637a385af89e8e1bbe3ba394918ae8e0a4e33a38abe88e8e092a3da3856f8b68e0a9e35a39cd18968e4346059e9cd1c37e45347059918d1cc3d46c31) (ReplayFast.packedGroup 6 0xddf17e64b71e13ea35c787418971e1bfe39c796858a71e1c1a31c787c18871e08863ec787ab8bb1e0ade36c785bf89b1e17ea3ac782068ab1e1efe32c79a0588b1e1baa3cc784ea8b31e08be34c7850f8931e087e38c785a48a31e082a30c78cb18831e1e8a3f479f1883c925e8f0a991ba3cecb44e8f351d1da3cb42c568f3d4719a3c3f5c468f0dd517234f51e5a162d4798a38d51e1baa2547824e8e51e1bde294784ff8b02a628f2d0b10a3cb91c7c8f0e5d05074b91e1e3a36478cc98e3624c8f055f1d23c8ccc548f16f51923c2e5c448f0ddf1e23c55f4588f2d0b1a23c1254488f3b6b1c23ce61c508f04d11823c136c408f05471fc3c131c5f0f04a71bc3ccc2c15cd27879c4c837e2770f0df915c3c37d4670f0f0511c3c38e47b0f167b16c3c7b4c6b0f0a5d12c3c2c346741398796858a61e750e318782c28861e1e763e8785638ba1e1d1e368782d789a1e661609ee9d43c37e4550f3f071943c3edc450f0a771e43c2edc590f04471a43c376c490f0b371c43c38dc510f0bdb1843c28dc410f059912114fc1e5a162f07938382f7a6e0f2d0b05ef49c1e1bf23b079b7d8ac1e7c0e3307859d88c1e09763d0787638b41e0b1e350787d78941e0ade390787178a41e163a310796f08841e7a0635109f03cc81c5c0f0ee11b03c3d6c4c0f0a3b1d03c3dec540f3807055d4c81e600e220785fd8f01e08ce2c0784e78d01e1e7e2407850f8e01e774a2807858e8bfca600f054f1003c37d47ff735fb17fdcfbcc6ff70fef13fdc2dac77f704eb15fdc2c7467f7047311fdc2dcc7bf70aeb16fdc2c6c3b2535fb86fc897ee53f639fb977d8371a53f72b1918fdc2c7443f717031f7dc3aec62312efb858e8cc626df70e25137dcc1ec75f727bb157dc393c65f735bb117dc153c79f70aaf167dc39ec69f720fb127dcc3ec71f7297b147dc2afc7af530fb87b38f5ea41f705271fbdc2d7c5ef70df91bbdcc4644ef717031dbdcd44456f70a8519bdc3c1446f720c3143d4f5ee6af62d7b82938a5ea6af70b9f12bdc397472f71e0704fb4a5ee1bf2317b86fa885ee62323e7b8b818b9ee6a22367b8542899ee1e0a3a7b88168a9ee0ae6327b82cd889ee15063c7b82418b1ee295a347b825e891ee171a387b85be8a1ee09aa0e5e983dc3b8440f70f5b1fddc28ec5f770b3b1bddc3dec661527bb96dd8eeee16722bbb871d8ceee168e23bb85478f6ee099e330a96ddc86ec6b770bfb12ddc119c737709cf14ddc15bc63770f3f1985486ee08023ebb85008baee176236bb87d889aee1ffe3abb9a758aaee427632bb852088aee0a823cbb85048b2ee160e34bb85a4892ee13b238bb9b9d8a2ee08f630bb8cb1882ee3dc63f3b820a8bcee530a25ea9b9dc37e44e7704e51d9dcb3ac56771703199dc2bac467709eb1e9dc11cc5a7705731a9dc2dac4a77045b1c9dcbc6c52770a85189dc88746839213b980d8f8ee74762e3b87b38d8ee179e263b85778ac6a74770a01151dc3ec464770df9111dc160c7877279b161dc3ae468770bb9121dc3d1c7077058f141dc2d24607709d9101dcdd6c7fb7059917edc3b746fb70bdd13edc286c77b7047315edc3ecc67b7054b11edc5d847bb70b1916edc2ca46bb7049112edc3e4473b704c114edc2b0463b72edb10edcea147db7193d1dac4bb6e080236db85d889b6e09263adb85498ab6e1d2632db823188b6e16c63cdb82718b36e1f4634db82898936e17c638db85098a36e160230db82a88836e0b623f5b87588bd6e1c621ce29badc3eb44eb717031dadc3bac56b70deb19adc29cc46b704f31eadc2d2c5ab70f731aadc10044ab70a011cadc37e452b7059918adc3b7442b717611f2dc2c645cb70e5d1b2dc2ca44cb70aa11d2dc124454b70f77192dc39a444b704c11e2dc124c58b70a931a2dc3a4c48b70ac11c2dc118c50b70b63182dc138c40b70fa31fcdc65145f370a131bcdce9141601279b85008ee6e1f622b9b86fc8ce6e0b06239b970d8f66e56362d9b86e88d66e17a2259b96758e66e13da299b8b818c66e15d6219b87758fa6e13d62e9b82398da6e14e6269b82b98ea6e16d62a9b87458ca6e1696229b87658f26e14962c9b822d8d26e5e36249b82828e26e090a289b85428c26e648a209b87ac8fc6e0afa15a0978dc160c6e370ef5138dc2bd476370b350ff04ac6e1bf2331b988c88c6e2e063d1b9b0c8b46e150a351b87028946e1e0a391b8a368a46e4046311b85b58846e08e63e1b85cd8b70a5c370a011b0dc37d44c3705831d0dc3e1454370445190dc3b1c443723431e0dc569c58370a5d1a0dc2c2c483716111c0dc13cc503704dd17014c06e7fd6201b85578cbaa7fd7040117f5c2ec46fd70fff13f5c2f3c77d70a4f15f5c781c67d70b4911f5c27647bd7196316f5c7b8c6bd7041512f5c63f473d71cc314f5cd98463d705b110f5c12947dd70b631775c17046dd709e31375c2f8c75d70f511575c2c241e2132eb967588bae2e063ceb82938c46259d736cb06fc4d3ae1bea24eb87d78e3ae7de628eb85b58c3ae09d620eb82398fdae16e62f6b85758ddae1636276b8b818764a76d70b5515b5c2d7c66d7040111b5c2ec47ad72d0b16b5cc1ac6ad7050112b5c134472d70ad114b5c136c62d7054710b5c131c7cd70ba71735c159c6cd70ae71335c3e1c74d735f31535c375464d709d51135c271c78d70b271635c2d2468d709d91235c105470d70f451435c75ac0b61306b826f881ae14023fab87d88beae1bf237ab968589eae55563bab85208aeae0a8233ab877088eae14123dab871d8b6ae1e7635ab8583896ae150e39ab85ed8a6ae1baa31ab84ea886ae1d763eab85bd8baae46a236ab823d89aae0b323aab876e8d07255570aaf1955c37e445572d0b1e55cf4ac595705771a55c111c49570ddb1c55c38dc515705371855c28dc41572c031f95c37545e57340b1b95c3cdc4e5704b71d95c2d24565704151995c518c46570fad1b654f4ae0a4e2d2b82008d4ae5a16252b93658e4ae7f96292b87008c4ae1476212b87038f8ae090e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2ad782a38cb5e1d1e2142916bc134479af0ac710a14b35e623234d79dd28935e4d2e30d69c6bc161451af04c710a14c35e5a1620d79c058fd5e66ae2f5785738850a6eaf04db13abc3cec42853b5787438ad5e162e214299abc37e446af17031eabc9e1c5aaf102d1aabc15cc4aaf0e731cabc14ac52af049b18abcc20c42af3b871f2bc64b45caf0f9919fe4d95e5a16265785648e95e1db62a5782c38c95e082e2257828b8f15e17ae2c57988c8d15e4d2e24578b818e15e7216285793c38c15e14ba20578b3d8fe5e291a2f978eff8de5e0ae62797824d8ee1a772f0dff15cbc2ffc672f2d0b11cbcba5c7b2f0ac916cbc3b6c6b2f058712cbc105c732f051714cbc155c632f0ad710cbc2f5c7d2f049519854ba5e3fb63697954b870124d2f0e9b1d4bc653c0b352a9786fc8ca5e4c8e229785348f25e1f322c978ffd8d25e1f62249787ff8e25e5a16289796b38c25e5a2e2097950b8fc5e1dc22f1785048dc5e1c122717826d8ec5e17762b1785fd8cc5e1ff6231787838f45e65ce0a86968bc3ec46a2f0fff128bcb42c722f04d1148bc3fc4622f0409108bc3d6c7c2f0fc7170bc119c6c2f0a67130bc139c742f32e707734a85e1ffe321796858885e2dea3c1797f38b05e1676341782638905e0b1e381785978a05e1f5e301782b78805e1dde3fe79973837ba5fcf157d1bf3c153c4fcf0ddf1df3c37e457cf2d0b19f3c979c47cf2ee71ef3c3a1c5bcf04a71af3cfb9c15cd25e786fc8e79e5a1629e7856d8c79e1ef621e782438fb9e0a7237f29773cb42c6dcf22e71373c395c75cf0f571573c3f5c65cf0f1d0fff48b9e5a163ce79c738b39e1e3a34e78c408939e0b7e31189c73c37e451cf2d0b1873ced9c41cf05bf1fb3cfbcc5ecf05391bb3c3dac4ecf132d02754ed9e1bf22b6796858cd9e32fe23679bf98f59e0a720f7e96b3c2d546acf157d12b3c2d7c72cf0fb114b3cb42c62cf2a6710b3c28247ccf0bfb1733c3fec6ccf0f071333c2a1c74cf0dd51e364a99e2dea326782a78899e5a163c679fd38b19e09a2346787ad8919e08ce386782738a19e1dce3067878e8819e1baa38d89fd3c10045f4f0bb11bd3c27d44f4f2d0b1dd3c9c9c574f050119d3c2b44474f0ed11ed3c27445b4f0e871ad3c131c4b4f0ba71cd3c159c534f0b6718d3c2b9c434f35f31f53c37545d4f09d51b53c271c4d4f0b271d53c2d24554f04151953c3d14454f0ab11e53c3f8c594f0a131a53c118c494f04e31c53c2b4c514f0dd31853c394c414f0f951f93cd6145e4f0f251b93c37340a19272782008ec9e17622b2784fa8cc9e5a16232797a38f49e778e2d2787008d49e1bc2252785f08e49e15b62927859d8c49e13f6212787038f89e0a0e2e2782438d89e7706262786ea8e89e13aa2a27855d8c89e0af6222785a48f09e082a2c2787a28d09e202a242786f18e09e17c628278a798c09e08c6202785b18ff1e16a62fc785298df1e1dca27c784e683c92778f2dc715e3cdc1c678f0f1d11e3c37547b8f) (ReplayFast.packedGroup 3 0x34b786ff892de53ae38b7824a8bcda516f2d0b185bc2b9c416f0dd51f9bc3984138d2f37981b8dcde4286273786fc8ecde5a162b37829d8ccde1d1e233785378f4de13de2d378f0d8d4de1baa2537878e8e4de1f322fcc949bc3ffc626f0a9f109bc2f1c7c6f0a97171bc14bc6f05363786ff898de16ce3a37876b8a8de09de3237827f888de42862a969e1bc9f5c586f0ba11a1bc80dc486f2dd71c1bc129c506f0457181bc16bc42852037874e8ff5e1f4e2fd785ab8df5e1cde378293ebc37fc77af23d715ebc2d5c67af2a9702bf48f5e6d2e3dd7822b8ee5a5baf0dff1aebcc75c4baf0e671cebc2b5c53af0f6f10a14c75e092a21d79b2b8fb5e76ae2ed79bab8db5e71ae26d7916b8eb5e59ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x37030fed4e6de3fb629b79b1b8c6de7d6e21b782cb8da5a7d6f2d0b175bc2e846d6f2037135bca4dc756f3c37155bc2d54656f28b7115bcd2dc796f0bd7165bc375445f9) (ReplayFast.packedGroup 0 0x5b6f2d0b1adbce6dc4b6f)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b76 : f 76 = false) (b87 : f 87 = true) (b106 : f 106 = false) (b118 : f 118 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 84, 152, 175, 212, 237] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 152 ||| 2 ^ 175 ||| 2 ^ 212 ||| 2 ^ 237).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h237 : (2 ^ 237 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h84, h152, h175, h212, h237]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b42 b76 b87 b106 b118
