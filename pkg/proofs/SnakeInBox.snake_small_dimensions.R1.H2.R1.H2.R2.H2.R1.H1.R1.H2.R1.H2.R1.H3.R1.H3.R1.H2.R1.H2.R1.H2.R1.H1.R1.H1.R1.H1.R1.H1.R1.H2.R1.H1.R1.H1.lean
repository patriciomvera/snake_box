import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 114908697059469) (leaf 114908697059465))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 31337759301653))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119309428007063))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 12550627475)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 54428308889603) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884133)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 64324987412501) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 34638307680279)))) (.fork (.fork (leaf 65425170161715) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161687) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926090784102505085681668))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 57730333745221)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 51132727140421) (leaf 51132458639373))) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793800333) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 61028197556295) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))))) (.fork (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327672078421))) (.fork (leaf 64327135043605) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 134705007206549))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 47834326425623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 141302345474265) (leaf 141302345474257)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 141302345441489) (leaf 145080544100153216701431968))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 6913024067)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174052606756504830124) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 111225898279994892218925104))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4227433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4538845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 14227767307) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 10939990040) (leaf 92369177608216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1531971) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 876611) (.fork (leaf 1597547) (leaf 1925315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1990875) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab0eb985dcc11e60af30f158202c2c16152b0f0d8322c2d361e310fe1879243f2615290599825043d2209d90bf2857142e0a08b905d24c7263cb6095b0b9d4fb262ab61f809764c5f8c3f2536c9840082d742c6a0b210eee8592419d62cc98eb985c2a699309710f3885e8a71931d730ea54a3262c520c951470826ea7e931f2304694bd2612a6168b0ac5875cc3de6089b0bcd8214c2e8617d30469495262fe21fc89ca4c58a43f021dbb10a4c756c2ab53e499b00832525c930ac904d2825943f920b2906194c9264fe20a489124cefc42c913c49843485f9258930a8105f887f2248930b5d044d875f43f25304985ae8254c3afa09430fc989e2611a6089b15c4c75cc1335338985ae85c0c12a53d89854087fc46b130c710fe44962612a615730fb9875cc11e6089b0ecd8da263f26268985998234a751309531f84875cc2d16099b1df88234c2c923889854587bcc3d362089859987e4a7e1309530b858226c2c921f931df882ccc2b163d09846987bcc2f35350984518328c2ee139098429822f43bb9310996b88254a42131f91051d85ac25c1317910b144d82616ba09530b4587a2c2b161d73047987bcc113616eb0bcd88dc2501308010638859c4150217550590821d24fe31d4318784efc6159216e9067487f2247e31dd304694f7c6159209530e9482ca42fca15a5046982c8c44213ef18400831843cc20a809378c2d7412a615730fb985bcc3ae608f30f798226c3b3609eb11b84c3c616ba09530b8582a2c3ae61ef306758266c3d3623718eee8214c5ae317431ab8c2c8c11a52571847985baa72e31d730479833ac13361e1b19504b9c645621fce9b38c20043f420a6105404a9c613d2158d04b08592414ea3471864582bcc155538718b1f8295c17fe08cf05af857fc17ee16bf0b1b8fcc43ddd33b1860085d7419aa08d50fc0854f42b421da1047a823f4177217b90b3c82b624d631ddd04518214a55631f990bcc8229245630a030b974f2c6143a0ca89658c563412c230311de8829d251630a790aab4c2c610f20a7905ab4fcc62b1a39309798c33ac3bb937318a92827c24e630c010bae8554c2d860bc10f06831f412660c3905214e4c66f8226211a90884c61816090b0eb987bcc19d6099b0a8d8ca8264631ddd1118c75cc19d53c31918882a6a58630ce30eee4d0c62e4608529218c5d7419ea15bd1e884c0c613d209610ac6858c25fa30aa30ab882b324fa32bd104454ef4619562bd184798582a67a30acd11e8c974419353dd18eb98226a5ba3089b0eb9820aa4ba3177305354e7463e3a2c1094e8c227443a131d18b508232243a30c010b6488f843cf224d10bb0833843f02155b14288756c3b7616289268c5b247aa238c10eae82324184e1e270b2d85d6c1376093b0b14879a411613d51860085b2464a2162904dd856ec2cb6095b051d822ec107608b1046485a8417a132518b6482da42ad208b10464878ec70a31d5b055d4a1462aa60a5b0aad8596c3ab60c270bb3883827723175d067e823f43b6523919ec0833242ef208050af84964618021d5d06138789c2cb6175b0fdd824ec3ed23a91845082ac25523155304dd85eec2cb608db06438309c3ece0c950eae87c7455c13f118f8e8cb825e2309730b974dc4618ea27118f0d823cc19552b118eee87a0c3f85231184798786a7a2316f50f064b446448216289a88c5b242aa61dbb0b438589c2ece16290eae85da410ba3a11864a854cc13a532118b43832524423168306194f04657c20c949608c5b242aa60a3b049d8596c2eb609bb0eb38789c2c5209d3042e8757257c30a6504e94cf86113a0ade91f0c5b242aa630e10eae87c7465c2162904dd85eec2cb608db064387d9c192a2ae18ad98274a65c316c90aa9821742ed209d3064a8759c51c3165b06434c3866ec216c89070c75743e3a2f61842e8274a6ec30c270f138249c2cb6175b046d826ec127609870b14832c43ad20c9498b0c5d743a4e1e670a9e8d98614a60cfd0f294e98610020ac9054087f242a420ae90b184d186159217290f94830ca50c3085504064c18612a61743199087f0a5f43174304694de862e221fc893d0c5bac11e61d9a95d0c5b242aa609bb0fdd8759c454135a18eb3896862cb60c269cd0c574c13a529a185ae8254c2e0626209f50c2d7412a617031be049a862eba15bd0fde8794a65431743179048a862c5209d31650c5c24694316650fb4492861002340105644a28611e61f729850c200410c23e409f90c256c180d2f2185ae8254c2e0623211ea08234a66431fb3046948c8616ba09530b818ed026a43080105648c08415021d510430858c479821ee90fe44988616ba09530ab987dcc2de61d73047987bcc14361d9b04f58a70260430ac90b308d30479821fc89be0c2d7412a6168b0f458562c3ae608f30f798286c2dd6179b14e0c5d0c11a63d411da04fb062db215389760c2b242b9e1fc89360c22742c513ac18b6482fa43fd216289160c26ec2c513cc1857485d442c6134c18f74878443c6138c1845d82aec2cb61d5b0eb38589c6e8336010eae49d0614c6153c9da0c750c3bb92b4185648254c179208d29ea0c7ecc2d061fc29aa0c23241992088914a0c5bc43f0131418b308795414e93e418b3082a025c831d730f354d90610020a3505168308418e932418bb98586a4483165b04dd4f1063bba2c4185408d10613d624418f7985bca70831d73044d87e4a60831e830ffa481062cb61d5b052d82aec4f031f8104448232257031e830eee4ce062ece360114c04f6061802155b055d87e043e1208c894c0c78ec3b7616271f40c5ac4156216c90eae82da42b5216289940c75cc3d5522818b2d8296a79030c250b2285f9269030c010aad82aec11920cc90f848fc0615e21f809780c58a42da21f809380c573c10020ac905e78d002460316c90aa9876ec2d0e17671b008325418ca0a651f00c58a45c030c9d04e94d806600215529300c30042ab61ffb050387e042ef20af10ffc4d00615021fc90fb9823cc3d1530018539879cc13a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x239584c1877727b2b0ac9067585bac3ae608f30b8587a2c5229219584f5877727d2b1ddd1a208fbc26d2b1e790b6749a5612a60ceb0b75875cc11e60a1b0ecd85d0c4b7230609c4ac595414e9289584b8859544589209585ae8b194638a0a75063a87f0c197a3c64998ac3254190e1e870b2d85d6c680a093b0b584a4563f923bf10ff8859227c2b0a6905164b8562e16223116324985610021fff0688875041282151d05664b05610020a75063a8e9942caa0a35162048056100209e91cf2875cc18161f2b1818878c414ea0c750a90875043ea224a09cf2c2b2416ba15730b45833ac3f9224e50b058aa9411e60cab1172c29d418ea0cbd1a72c2df43bb924e5840082b2460621e310aa887ea415021d4104a0829d468e2084899b2c58c43c623cc10ea8824444941256585648254c7d421fc91e608302c554a1d730ec188ce274cb0b5d053a831d414aa3c65861a8777258cb0b5d060187ff43bb9386585c187c443c620bd913928282a5f4b15510fe44de963cee16970fb78e4c42bad33a58564833ac2dd609eb0eb9823cc3de6170b0f4585bcc3f923bf11f7887fc410913aa58fa1825ba554b0c0b0485875cc3de6099b0a8d8c892494b2b890f954e2963ae6168a9452c7d442c6130a58a9e88296772216529f92c21343ab615469b92ca2843b3527258bb98232a764b1d731592c302c3c6133259cd485a2a464b175d0aa98304c2c26252584e9854f42ece1d5b0e93484962e3a0a5d0b2687cb26c4b1f510fe44989617e216489d12c32342d1a09d69912cc7143f8522258ead85d9a784b1d6704e94b0962fee08f106648df147e420cba9812c77b413da1e0e9fe2c756c2ece09d29be2c30042eba1e19058c87fe2678b16c90aa9858a416d2085d04588274c3e3a1e5098e2c254c2f6633209f62c2fc415012ec58b64858a42b76095b041d82f42658b16710f2448b1614ea34710f244b31618120971125049316106a0a809c62c330c137128c58b1482744156120c585648266c2f361d730f798762c2b161fc91df8859c419512d4599c082dd43ab60c469ca2c321c3d0e09870b2d85d6c11b609bb049d8249c7d012a458b64820a413a20ab1049d8b0442eb62a049c22c554c137617bb0b2d8236c190e0c270fb3832543aba0b2511c2c5e7413a53d858b64877b4450a37050b61822ec2d761ebb1c608596c2eb608db0eb38329c2ace2f049142c5b0c137617bb0b2d8236c184e1f270b3387d9c3aba2f058581884126e0b0cc90464823c457f12b059a82832546af21d8506318294a6a0b1553059285fe413a60c130529484162aa61e530b29828cc2d6609d29d02c32a43f912a058f4382c9419292205854d87e4a780b0cc91c288ce02680b0c010b648296c137630058fc0826442c513ff9864e8bfe6192a086504e949fe613aa17c09dfcc228c3bb92bf98584858a267f308f30ad548fe62c361fc29efcce6a43f852df98eb988ce26bf31ee10fe7497e62bda1eed0a9f4a7e615921ee9057487f227df338c104644bbe63d361ef3054549be62e3a16289d7cc328c11323a68997cc75cc3e5522f99b8887f0a79f3170b0f244b3e615da16d505ba493e65c82089a9c7cc227473a128f986008759c2ece165b0ead828ec2ab616b115bcc76443f0133799ad08274a46f30bcf0eee4f5e63aba2d798fce858a26af316c90aa987e9410ca162904e985eec5cf308db0fb34d9e62cb61d66933cc2d7412a63079163c85c0c77713c7998dc8286a58f308010b008240472321d431b2c4c1e610020b5d0f0082c0415ba1edd1bcc4eee64fe216490f24886e418e239191cdc8ace24b731d8304694e6e66372244894dccc904119531b98eb9896a243733d391c5c8916465721d7312d485a0c667132b984a9824ac113617e504298569447e138b985ae8254c106633390eb98226c10a608bd11d44ece63c420a80959cccb646931333984a988ce613362fa09e9cc200415920b5d101c8bd243f920bf10bf887fc42e862c390eb9855cc4b520a810fae85d046dd12c3984a98226c48921f93042985f4c66d1203984a9891642e8608d312ec82c8c4b521d730495891242fca09a51e344976610a6089b064d82a6c3ae61773047985a2c10b6152b172485f9265b3080105ae8254c1a020b010b8182d743bba27f1067582bac2c921d730bb9830241012089b0f8d85d0c5d912d5984a98214c11360c9b0eb985dcc1336085b06198234a6cb3168f1bcc49966100e0c070b2d8256c13761d6705438eb047c91245985648266c2f361d730f79824ac2b1620989bccc200415920b5d04a98b2643e021d9704e4877744fe21743067585bac3c921d7304798342c11361d9b04298234c2e461f230bb84b266179e3499840082d7412a60a810b8189bc241331fc904d285f925e330ac90f0d8546c11e61ef304458242c7a331e490a94878c26a33080114d082a0272330b5d0fae8237419ba0add0b6e89aa461e226f10b248792467d20c0904048b7a46ed20853044d8326c15361d730bb9823cc1336085b0a958f7c267d308010ff382a027bd30b790fc24b7a61002090105f88f1a273d30a5b0aad8596c3ab60c270bb38dd026dd30b5d04a98c3c42c921e4906388f1a42fe21ff117b4822f42d0608530ba189e227ed32b8904694bda64ad2376985918b9a43f26174319b4c254c11a617e30acd8d5a62ee61f1a92b4c200410a63a690f4d82d043de630689734c226c3ae6099b18844e9a610a609bd064d85dcc3bd53c6985648d8243f9134698f4687a0c70d30a75138887f0a60d30a8b0f24481a62ee609aa9fd4c342c11363509042949ea63ffe17710f0e83094186523a984a985d0c464235a993d08234a4b530ceb11904e6a63ae60a1a94d4c226c3d361d730f7985a2c151624a89354c20041592088104d8856c4179208f70f7b8c92249533bf10f244e2a6100217410ea0879244fa21e309794c2d74157a0cbd1d94c214c56533c310fe14cca61656089b0baa82d3410a53529840082b2412a62a711658829d43f5217e10f95822ac1956) (ReplayFast.packedGroup 6 0x17630eee4c3f63d4a08e31c20893725efb0801056482c8c2d0608531d348b56419362f290afa828741652177314d485cac7de21e410eaa4d9f619460ae30eee4e9f61592168b04158c8343f913c7d8aa985a1c2ece25dd064a4e1f63ff6090705bc85e1240fb16f9053887f225f7b09d30b32832524f7b2d1106434eef612a6168b0ac5875cc3de6089b0bcd8da224b7b39dd04a94e6f612a608330be98eca2437b0cb304a94faf63b721eb904fe8330a4d7b170b199487922557b16c91548858a418ca3f111a964d2f6717a0c00925ec2e0c7e7938bd855885ac43da22b78905ec827413353f3d8fe18a6e43bb1373d85648226c53521d7305388c4d2467b1d731e9ec302c2c612d3d860082ac46d9a1ed10fc04a4f618ca09d1064a8c4b415612e3d84a985a2c2b161d730f798226c2f3608530fc985c8c4079243d8bf287e4c3e660ba4981ec76cc13a5203d8fb18234a7fbb1553045d82aec2cb61d5b0fdd8759c2d0e1f69064a821744bbb1f2504e94e7761436089b0fe18774c10a53edd850d87f0a5dbb176717004db762d920a5b0b2d8321c65bb1da9064a48b763f8608530fc982ccc47e124dd84a9820ac13360c85106ec238c11a53f5d8ed485b225ebb09530b7189ab411361d7304158266c4a1a0c8496aec29941929355d86008554c19da244d0fc087dc4199208bb1c60832742cb6179d1e124c9762d921e3b0edd8a31258bb09d10b144d1761802155b055d87e0415e20b48902ec2ea45a213f9d8f918fc74733a085293cec254c2faa0bb50f9588e763ae63d9d84cd8b676168608d29acec214c2bf2399d864d85dcc3b95319d8600856842d420bb8974ec23cc1066152b0bf24ea76180216c9055885ac43da209d118024d27618020ab10b5885a842d821f80904ec75cc2b953f1d8ea287c8c184a1ef8938ec7fb418653b1d86008232419920d091f804f4762d92155304b485994119208bb0b2d8759c7c3b0b1d04e94b8763c363ded047987d8c44092a1d8ebe87772643b0801044d82a6c2d361d73047982bcc7b59281d84008286c3c36151b0eb9823cc3de615730b45832ac121639ac9ef6c254c14361e1b0eb9823cc13360a9b1a188234a7ddb175b05fd4bbb66ada0c009b76c266c3b361d73047987cac3ee62c6c9e76c286c3c361d730479855cc19562c6c9876c26643bf120ed85ae855cc2de61d730f7987cac143609eb05da87f0c197a1ddc9ab6c2d9c2ece095b0ead821ec2ab61f811736c34242ba21f689336c33ac13d61d730f7987cac2de62c6d98508b05268db30a1051a831d270db089b054d85a6c3ae608f30579855cc19d6099b0f0d82aac614220949ed6c55cc2d16160b05558e6b6150230a114fc831d42a4216309756c226c72e20a9a9356c2514755b16e30fc94aab618020ab1051d8596c14b61fbb0fc0834243ed128ad93508c2b63ac631609056c7b5c175a1dd69796c21b46f49372d9e1685cd24e5b16c91a888756c157608c90ab4825a46a5b1d5d064a8249c11b609869896c7a1c2eb6093a9f16c25a419292e2d8b97875143d9d262d8bae833d4785a15bd0a9e488b62ad21d5c9e16c5d7416ea0afd067a490b6499a0c009c16c54fc2b5a1d3e9816c5b243ace1f670b2d8236c117617bb0b1487dc42cba0cc89ee6c5b242eba15530b618334c2b52089d0b1c854e45d9b0c7d06214db362b2216b09366c30042bda0cc90464875743b820989059682dd2499b16c10ae0858e2519b155304dd856ec2cb6095b06438309c110e0c950eae856cc3cc93d4d8aa987dc4199208bb055d8596c3ab61d670b438ffe25c9b097905674d9362d920a5b0aad8596c3ab60a3b0edd85ac4172216289226c5b242aa6155b1cf48756c2f3a2f8d8edd85d9c7c01278d8fc98226c3ae616cb04158f6362af20c8496c6cb9c472621fce92c6c25e42aad398d846b825e4155d318d85648254c138a0b5f043985f924d1b0a090b71859245df21f929146c7bcc3d353c8d84d6828ba591b17790ffc4d23611760abb0f5d8596c3ab608db0a938759c2c4e15671a2a4ec3610020ac90ab985a2c7a1b2fa505404b4363e220b830bec494363d4a08d29c86c7e1c188e0a470b2d8756c2eb615270eb38589c12ce34549906c5fc42d4a08849e06c2004150224a11e2a855ca701b15430eee4a0362e7a0c329806c2004159234c10a948dfd6150208090fc44efd63c620b1119b24cfd63b3631c491fac5ccc2cd13df585ae855f42ab135f586058782c3ae60af304cd874ac638a17e4977ac5dcc129536f5840082d7415020b730bb98252c79eb177d0aac4b3d63c5216289a7ac200419d609eb0eb987bcc181616f30f188344415012775840082d7450ea1e31068882a045aeb15730fb985bcc3ae608f30f798286c3b3609eb18e28ac424ceb0c870b438261c2cb61d5b046d8549c3ace1e6704938d15250eb0b5d06058aa943ae61e8317984ded62eba1f5b161a8236c12061e030593854f25b6b177306154d6d6180216c90bae8554c3c320b190bfb877b4584a162904dd856ec2f76165b04ad8236c11760807061385cec3ece08c904028757413120c6311c24ecd610021573136a88cd618420a809e9ac778c3d092d35840082a043ac239358ab9875cc3be531358b4587f22426b08590ffc4f8d62d920a5b0aad8596c3ab608bb0edd83324786b1ea90b144b0d614b6155b1cf48596c3ab616670bb3884127fab1ded0ffb4bf5677aa1d570b3c82d5a77ab1e7904bc87cba67ab0801040485fc4150224a10ab985ba464a929d58ab987dcc3ae608f30b8587a2c449126d58b65820ac2af20884996ac58a42f3a2e009e6acda542aad2cd5840082bac3dd609eb0bb982bcc3de60c2b04e585bcc1502157904048221266ab2d11045d48d5616ba09cf059b85a3c3a5e092f05e7830bc145e1e450eee8d9567b2a16e91d2ac33ac7b2a32558eb9859c479f13c558eb982c44564934558bae827b43aba2105182ac780c1206153c9fcac598c2a792f958ef682bc419912795854687f3a772b16490f2487fc45989))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b9b84008da8c5c16359d0f388eee414420a809ccdc2004159209b10ad8831227d370ce5154d884ac2d6e1745065b4aa6e3af23bf10f7c8c46a79370b5d059b85df416ba1ddd1f8d821e42bca27ca9f8dc200412a61fe71df889f2c14b234991ddc87904137a168317d04946e13060bd89c8dc55e41509291b94158886a62371e170ba28585a7c371d5d170dc7e7465a9361b9b928234a4c370b5d04a9833ac133631fc910dc8eac3fce36a3059b824bc16ba2beb1df885a2c3ae6089b0fc987df411c633fc95f5c200416ba24eb0fbe87c1411c62eeb13f8829644cf234990520831225dd7080104a98952c164608d31d448566c1442177304a58556249d70b5d0fc98226c19360a9b0f4d875cc2ee608f30f79855cc2d1616cb041585eac13360a6b058d854ac15161579133582a942efa27ca9335c2004159209530bf282a142fa608090bf88282411a60a810fe4829343a5208a90f24879045b16174d188485e8a47571f230651824bc40162e2b11558c12410020b5d0eee82bac2ee6094b04ac87564144232d89155c200416ba0ce510958b4ac3ae6089b0fc987df43bba0aeb0b7585dcc11e6094b0f458756412023bf09695c20042d161e4b1df8824044b521e589095c200448560ac89715c2d7412a62df304698238c3f26089b0eb9833ac60921ddc9215c26c43b6216f89415c21e42bca1d65047282cdc125e25ca93e5c200411361e9b0eb987bcc3c960a8b1605855624b970801056482d7412a6324b0f9182c8c17a61fe71b518952c3f26089b064d87a6c3ae617730f79855cc2d1616cb0415833ac17160a8b0abc87774150a16590bf882a0443c61fc892a5c200416ba1f7d0f828777419d60aeb0eb985dcc2e16094b11c54c92e751636a3040082d7412a62d8b04698266c2b361d730bb985c2c1136094b0fc987df43e0a238b8aac828842c912d8b85ae8238c3f26089b0eb98792c2d96082b0abc82a1410123cf49d45c254c5e1608d31f858238c3f261e9b0f7982a2c5a160d05057c831227e17250b05ae4bc2e16ba159b16f985dcc5c16094b0fc987df412b12d0b85ae8902c4a172e0b0fc98b3f43efa0aeb177a825625c170801044d87a6c3ae61ef30f2582a2c3cb22c0b8510874842c91240b85ae8238c3f26177d10fe4802e12a615cb0ee5875cc2ee60ceb04cd8326c756523f3859b87f9c6de52df385ae8266c3b361d7304798226c2dd608531b3e87e4a6de7092f12a98b34c179e09531db98efc42d161e8b0ac58840c3ae608f30f798fe74113616eb0bcd8eaca76e7080105648254c77660853044d8326c3d361d730bb987bcc2ae6168b0bc585b2c13361dcb0545875e47f3a1ef91ace8234c12ca08250f3887f2415020bf10b24820843b3a16689dd9c254c3a460aa30f918328c55661d790b6587b2c13961d73047982bcc11361d9b0f758eace59fa08d29559c2d7412a620b30fc98226c3ae60ceb04cd8a2ce3bba30b384a18234a41670953059982d7412a608d304cd8766c2f361d73047987bcc2e1615cb0e8d87dcc2dd6158b0eee85f3c3d1e0c2f0671828bc2eda2c33161c85be258670801060082b242d9208711a64829c415021fc90fe082ea417e216490bd08d9c47de215570fe785e34600629810fc08756c2daa0cc716a282f342e3a152d0b148757479a725a104dd4b34e12a6160505e78ca8c7f3a30fd17ae8234c1336179b0eb987bcc1136158b042987e4c77e20ae31f714954e7f4636a305e78b24c10a6089b064d87a6c3ae617730f79855cc2d160ceb04cd8e9f43bd60a8b1df88be4c12ca1e25126e4be4e10020ac905ae8254c6d260ae304718777411a6168304de8bdf45ab21d650594879243c823b349b49c2d7412a6278d0eb287a9411a62f7d1c064b24e100209531b0987e4c4f1a089b064d87a6c12ca0b650f52875cc2ee61ef30ab9820ac13363a7d05c582a2c2d0a08d3040482f4c43c60a809b09c2b2416ba09530b7182b8c11c633fd1df88fb8c11a617d305e98774c2e460b230eee833ac15d61d730bb985c2c3b160a1b06158c8343f9221e3166a8759468c521e393fe820027dc70801056482d741336159b0ecd875cc2ee608f30b858286c18561f730b758c8343bba1fc9045e8228c3c523463043c831e414f21d650b6782b3c145e17cf0f47830bc2aae08850bb68202415020c710f2485e847de21fcf0bc68e30a68c71fc306178323450c71d1d04174c18e16ba0b23150e4fe8e12a615790b6587b2c13961d73047982bcc11361d9b0f758214c3f263ea304698238c6d453ea385918ea8c6d4709cf0ba287b3a75470b5d057188de265470ac910818efc446460cf9047c8209410a61fc9044d87a6c3ae61ef30b6582a2c3af217f1062448c8e10020ac905ae8cd0c618608e3168187a943f261d73064d82a6c2d36082b067585dcc11e60af30f428772c2a5617f3055585fc410120a090bf287f246e7a0879063c829e43c520a710bd0877e415460ca3146182a542d2a1e950527878042dbe09df056b855bc2d5e1d610bb682ed4111a38c39bfe8fff251873cfd05ae4c30e123e1d790b658272c3ae60af3044d87bac59f9334384a98f90c3af216cb0f65875cc11e6089b0ecd8fd2410a53e43840082b2416ba09531681875cc10560ceb04cd8234c3e460853064d82a6c2d361e9b0bb9823cc15e61ef305858772c2ed6085b0a9585fcc15560a8b0efc829c43ce215710fe485a942fe23c810f428592414f20ae31f8185a543d2a0b010eb082ed43d1a0bc313d44fc0e16ba2f038eee85a0c3fda2d589d81c5db43eda153e9981c554c3ace08e7181e4b40e2e16089b042987e4c15f20b0506244840e12a6168b0f458562c3ae608f30f798226c3d96179b042987e4c3af21f23106e4a00e2e3a37fc9801c91343f3a39e89ffeca60442922d3c9bfec2c74582127fd8638832a418821e4899fec2d7412a61e8b0ac5823cc3de616eb0bcd8c7f66ae21ddc90fec2d7411360c9b0eb985dcc19d61dcb0eee8328c3df13cfd84a18777259fb0b5d042987e4c1946) (ReplayFast.packedGroup 6 0x1d5b064a82aec1192096915c788a142c512b8f8f5485b22671f16c91e47829bc12e61ded19c08e514780a1d5b064a8556c157608c91a4e825a41476165b04dd8f0d2791f0c010b648b43c6c021d670bb387d9c2cb61d5b046d828ec2ab617bb055885ac46d9a0b9117804b43e57ee0b910b58828ec2c76165b04ad85dec3ace0afb0b53832745fed2a0f85648254c176a1f2b0eb985a2c3cd6099b0fe48234c3c1209e30f164bfde2aa638f704e985b647b992bf7860085b2478ee1ded067682d7c17fe15ff05bf82a345aee20f7055885ac46d9a1f911e7b832545dae0c869e7bc5b243ad216291b6d826ea71ef15531bbd8af846f2d20f78b648554c1476093b0b2d85d6c13761d670f438bef42c512d778ae98c5dc3f7e1f95173889e7262ef1f91042185ac41476163b18cb8596c12b6177b057d8fb0278ef16c919c08f0144e5a1d5b0b148d934157609bb04648dede2cb60a3b1a4e4eede122a3db70b974cede4f3a23b78ac187f0a7b6f3c3704768ce045c8e30030ead82cec15760b470b638c2dc656e160f0b268acda656f0c010b648f0144c6e16a904c087abc2a4a15f0985bc30043d02098f0bfb85c942a4a15f11e024acde18021553131b8203c3e4a172504e98b0441026179d05588db34195a16a10fc0498de2d923c05046485aa443ae349c9e1bc30042d921ff70ef68ce04728a2e471e028756c2d520b3b0f9d82aec3cce08c910eb82ac42d621e690b5085b0413122b050af84875e2aa6153316084bb5e2cb636d7852d826ec5e013ad784008fbc477e217b50fca83154189a0a810604858b42c921e4505f14fd5e13361d9b0eb9823cc3e561f731f78831d246af0b5d05c18fcf43f8616bd19188286a52af1d8304c18a4ea42af0b5d04a98208c18460bff0bc9821cc5651325784398f7b43f853c578ad7822bc2d5e1faf0437829bc191a0aa304398f11c10a53797949e83254662a1e870f6885d6c53b53d97856c827ec134e3ebc92cbc309c45022aba94cbc256c3cb531978f928a4f46c9a37c6974bcce04728a2e470ead8556c3ff60a070ac385e1c188e0b4706638749c114e1e67168b87a3c557634550fe74ec5e2d92155304e982994742e0c94968bc5b242aa62f2710338274c3a660a65064a85f147cce2fe71d0bca05c144e1e2704ad85d6c160e093b0452826a42d6128178b64875743b52085d18134bf9e180216c90bae8554c548a1d250b148b044137615bb1c2285ac42cb6095b0f268576c2b8e0c270afd875743fda09b31c7382a74697a0919068c826e271cf0c010bae874743ca21e810b6082704179a1d2304b1854f4785a16bf065f85a7c3e7e2e71049f821cc17062d589f33c30042d92098f04d78aaec3aba1da90bce8b044156216b10f6887e041382372d16a24819e180215530ae987c743d1e15331d9d828cc193a0c9504dd85e942cb617790aed828ec2d621e510b60827043d820a051e538ca9e17fa0cf517384f29e3d9e172f0e978a29a494f0cd91c648286a514f087305e78ce242b9e393a9793c7b64764e0b1d10134ec9e2aa609d318e382994129a0c950a928981c2a6e0c4f13a382e3a424f0c010bae85b0c142a0a731b0082d9c6ef6095b048c83464187a15fb0ad38e312504f1d6305294c09e77f616289013cc71c6f8e2bc70f274df1e5a7a0a3b11208ecea578f0c010bae85b0c3d021fdd061e8340c19ea1f1d0eea4c71e2eba15530b618274c768e0a65064a85c9458220ab10b588b4f46d9a1ed10fc887f74187a1e4f0eea8340c2e6a177493a3c7a3c5f0d3b478b648554c13a60a650bce832543aba172506138b0442cb60ab104dd8b1725c8f1d670fb38596c11b60a3b061385eec7d013c4785ae8226c15361d730479833ac3c3620478fe187a0c70192f879bbd8d8044c0e3b0310fd8bbec47f63e8710c38a61c2d7e16ed0a9f4a61e15da09ed0f3f4861e10e636869f43c59fc15da0cbe9b43c921c11361d7306758c7ec44f522878f0782bb41a1d2c8784ce859a2690f0a090f424921e12a62dfb067585bac3dd61d73047982bcc149615cb0ecd8272c5b3a3d078400830943e46085305c98200c2dc61d791f8e827e4168209989303c5b242aa633811ca28dbec3ab609d30aad8299455760c950eae876a410ba2c110b148b4f477f709bb04528596c1a0d23fb8b6f82bb43ebd2dfb85ae8c7ec10a61f9306518b0c263f728fb05ae487ee18fe0aed0f9f4bbee7ef61d3e9b7dcecec163a09bb0ed78596c14763ffc9e7dc238c2fe20b93062482be4150928fb840185ff43bb920fb9ccd878da7ef73b030576821fa6ef71d670bb387d9c2cb61d5b046d828ec2ab617bb1d4e495ee159209530bf2899ec11a61ea50ed2875e440f9267b8f918fc74172609050ebc489ee12a6393b0ea9830943e460853044d875cc19d633ba9fddc282418912fbb8ec185f643bb21f191a3085a4267770b5d0aa18bc0a7b770cd90bec4b6ee1802175d0aca8765411be1edf05768b5127d77080114d4859246e7a1e711f624aaee184e1e270b2d85d6c1376093b1d4e492ee7b3a09529c5dc84243e5d28bb86518a4ea61770ac904b287a943b4a27da9b9dc7d8c11c6171e9d9dc5b242aa60c9d0a998a4f42c512d3b8f1d8c9742f2216b09c9dcc0ec52770b5d04a98f0ec11a6099b0ecd875cc11e6089b0b75888ee543a1f929e1dc2d7412a6094305998777465b61f92981dc254c1946085311ce8226a6fb7081d061949f6e3af21fc90538827e267b7095306758266c75652ddb840082b2413621db104fc4a76e12760ab098edc2a6c11e60c4b0a9588b6a6db7165b0ae382a7275b715270b2d87c9a65b73dd1067548b6e159209530fff857142b921dc90af48c63261b70ac904a9877143af12f5b8f91877e26eb70ac90bd48f12276b70b5d054587bcc3afa1e9b0fc94b56e711209529aadc8fcc179e295a9cadce3e46979295b948d8214c11360c9b0f4d875cc2ee61ef30ab985a2c2d960ceb04cd8772c3bd60a8b19c48f26c7d36399b0ebc8ee6c3fce2b9a9dcdc21e45c15)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4328d089e742faa168305da926863bba22310f955468616ba09533d508777415d616eb0bb9823cc3e361d9b0bf195282f5430b5d0b41822f466d21592b950c254c3e560aab0eb982bcc1336169b046982ccc2b2554a191f88564ac94308010b1b9788418821e410b208550c16861f43319087f0c2c361e1b0bb9823cc119609ab065587f64176a2def048682e34101a1fbeb190c2d749a421ddd04c187a0c82414d2184a9833ac2dd61d73047987d2c16961d9b066c8234c2bb215832090cb7bcfc430b8d0fdf57886ac426e218f959e00419557621a5108fbc2ac43080137e09d084176a16210540928862ae61f730b79875cc11e61ef3050d8766c13d626deba10dff0490425fc12210c254c2b0658218aa19a08616865f40a410c2d743f865021850d980863ae6402186758e032ff8308552fe0c74743f7d6fc1840087514c5821d730ab9833ac13360a810b1082ed42a8641c0a9e0c30042eba0cc9045d832ec1576165b04ad8756c14b61527056d82c1c2d0e1f810a9e83254556217c0a0e0c2d7412a61ddd065e82af43f86161b0f0d85dcc11e6085b054d8564c1666271d046958b0610020b5d04a9877cc16560a1b0e8d8226c2ac21fc30b1082ed4197a17550ac185e8c2b260b330ebe97d06417e08d2b7a0c5f447e62500135a0989048e831ff705a285cbab68322e505ae5ad061592087304f282f94638a0a8f04cd8766c2f363f5704b0875cc11e61ef333008302c2e161f730ac58f46474c161418400829d494821d411d92833aa9c8309110f188302c2c161d730479833ac19564a4185ae831d4628234e4b120d0e04151e7c41b10085984c8821d730b458a7e4b08164418f95896f46282293aac20c2d7412a60ceb2bc0829d415560af30b4d87e4c10a60b333bc0c75f44c355781840082d745e521d410eee878c42c1608f3065582df418e94381840082b2416ba095304f482584cc02281d0fe192204c5021d730ab9878ac19d6099b1cf282a043d924a81065e8db243bba0c7504a1832ac11a60ba5174e52a0610022cb10f108a9c2c503080105648302c2e161f2b2e80858c43c621e49063a831a42a42152912505220616ba6701053a831d4197a0b7d1b64984044eea1d73059585d52ce031f2b065582aac3ae608f30579855cc73ca160b06459f406601a1e30ae80c2b243fe60c0b0b85824ac3e561e310f2485f9414ea09d90a9482fd43d216101840082d742ae60ceb05408777410120cbd15385980671520a750f95832ac3ae608f31cf28582c6981620185ae8254c643a281d042987f0c3ba608bd149d5900611360a9b3c00c75cc11e60ceb04cd9c0063c3626dea800c5b242eba15530f7685c747cfe093d04918548c2ffe16ef04398bdfc2c522e5f06328756c2c4e32ff0eae8747447be0b090b84885fc3e3d32ff8b64855a43f3a08c90ebf822ec70da165b13568581c3f0a1f1e97bfc300413761dbb0b2d8756c1176155b0464833242de23d810fc087c7c1112217f99ef875fa7cff333f0f4785d742aa6387f1cef8b97c3ab61dfb0b138d4445dbe1d5c9c3fc30042d9215530b148f8d4137615bb0edd85eec2cb6095b0ead8236c11760c270afd87d9c11920cc90eae85bc4163a1f811c9f856842d4234bf04e9829941366319c9a5fc5d742aa608830641856e2617f15590f42482fe16ba099b0ecd875cc11e60a1b0b758ac42667f16c9151f858a41376165b04a38c77a727f0c011c388563c10e63d810fc0879bc111233df04774a8fe607e35df172f488fe2d92175d0b618217416d23c7d056c8faf2607f0ccf04398df7c3a3a23de9befc2c242e12178f05a78cf7e70da26ac91efc5b0c11923f25055d4d77e3ab6154718ef4e77e7a3a0c6505774c77e2d861d1d04264fb7e128a1f92976fc220c1906251e936fc2d7412a60b430aa18234c7a821ddc966fc5b245cbe162904dd85eec2cb608db061387d9c76be1d5c93afc790c3b653b5f91d78554a56bf175d112f8554a46bf16c90b338b17c5a21355f8bae8554c3ca60a53067e8248c2d661f12972fc30042ab60abb0464833241a122940912fc788c12460a52962fc5b243cce15670ead8236c2c4e1ebb0eae855a41191379f860085b242eba15531a888756c16760abb05bd87e9c3cce28ad0464833241a1215690584879a42be21d5d0ae08309c144e165b04ad85dec13f61d67057d8274c127216d9198f89c7e14a61653158fc76f43ac5331f8aa987f8c15661f5905dc4d47e476e08d2928fc5b2416d21db90fa182bba423f1f1305294f87e180216c10af88747414a13a1f8b64833ec15f6165b04ad826ec19760a870b148f8b41191301f8f5483322403f15a90b644ffbe5bde2fef8b9785b143fed27ef8fca89e74176a1fb3065588c44676d2def8bae8554c65de296f0f118248c191e17ff04b9877b453020a531577c756c3ccd32ef8b6485d74147a163d0eff8223c12e61ded14c08756c2ab60abb046483324693a2b8f051d824ec2cb6175b04dd8789c445a162894b7c5b242aa624cf1ee7896bc2c1e1e3f0f6f825cc785e338117238f0143ab60cf1055d8799c6ffa08c90558879a42c5209bb0b2d8309c3aba23af858e8773413a616b30529496be695e09731b0082a3c3cfe1d670bb387bb42cb61d5b1e02828ec1176155b1657cd274119134af999782a3c14de1e7f0f768ce04780a1d5b15c78556c157626371e3b4ccbe785e33810ead8556c1576362f0407876bc780a08c906788dff46939362f9d17898dc3fed3a2f9a178ae3c780a171d06874f0be2dda1ded06874d0be2d9223cf068785bb46ffa39451ffe82ac4192a1d690b148a334163a357891e7c77b478ed3dcf8b6485d743fba0c3d06678553c2fee09730f768ce04780a1d5b067882aec6ffa2285046482ac4699f1e690b144933e1802175d04a68eedc7c9e1e810ac087f74187a0ccf0bfb825cc3bda33811e028756c571e0b3b0af889cb47b0a35b49f27c993c3fed2e4f84768784c1559264f8b6485d74671e17dd041e878fc12e61ded19c08e514780a) (ReplayFast.packedGroup 6 0x584985ae8254c3bba0aeb0bb987c6c16660be2bfc4c2d742de61ef30ebe88652ef1375f13c848756c3b76176705739722419924189046454e26161266f0b1c4c2d7412a642090af18234c3bba15831efc833aacb130c010b6482224ede15989b37887e02d3130c010b64994243b1a64893b4450626180216c9334495a242d914e898ad983172ed131f812b44c3424786966898fc087dc42c5209690ab492a2612a615530f2182ccc3b667c899cd08234ab9131ebb3f848236c3c0615670b29592262d9215530664823242de21f710b14825a4192a40898a9982a72fe13175d045d87aec2cb608db0a938559c2a7a09030b2956c2619d616eb0eb9823cc12560a1b0f4587f0c3c867e08b684c2d743b3608f30b758a872ca1316c91a469a5c2f213175d052d87d6c2cb608db0b3382c9c60aa1652bf04c2b242d9209530aa98234c53f215d304198274c2fca0ca50b52876cc3f92085d167a5082613c61ee323785702610020b5d04a98554c3bba0ceb057585bac3ae6177304798302c12560a1b05d587a2c2d561d9b0fe18a7e411a608330ac18790c16a217e50ae982bd42c620ca504e9858843b66169d0f86537c62f1a3380baf8c799ce2e21e030b29517c6180216c90eb385d9c3ece165b0ead8236c1176155b0bdd83324119276f18fc085c24cde31f710b1451bc612a60b33327856bc62c1216a5136a52bc615920c251e408268c120a16a504fc9b3c63ae21fc8a678c5b2413762d7915d0593c616ba1ddd0ef18d5a415d568f18571955c291e316c9052d8556c2cb61d5b045d876ecdee30cc90464833c42e121628b3b8c20042cc20c75053a85c343a820c30b9b8c29142d8a7d712ab885cbafae31d7d05ae575c6128a1d450b5b8d204196d5571a6388254acae30ce30fb1901c2f2e33f5d064a565c611121f80b4b8c33243d523510b8b8c5d743a4e1e6720b8c54f42ca61dbd05295b9c62cb61526a738c30043eaa16f105ba919c63b421f80bd38c798c3de20a5306648559c11b61ebab138c26142aca1684be38c596c11755c7184b0827a410914c71a0388754c527554718e998234ac8e31fc31c348786c2ac208f305f9521c63b9e70718ff385f3ce7616071a9689bb4280e369613eb05fec63b3608d2afd8c2d0c8f620b5d117c831d4ad2249a0a3d8c5f54db2251a1296882514fac173b199c494ec616ba09532a2885cbc10e663513ae895ac413361d9b0eb9823cc113616eb0aa187774d2c20cbd0b41822f4128a1593059989e74f54156b18aa18254c3c86503129e88200416ba09530eee833ac15d616eb04f5875cc2ee608f30f7987cac18d6089b056582eac169616ab0b798c284f6620cb50b1082a0414822d9d2b98c254c3ba61fd305665ecc61002095305da879043f2a0a81057a87f0410420a2116ce8254c2ba61dd30ec19ad444b7a1593046c89ab42aca1d4505b1832e4105e1f0d0b4e8555c171a152f0f478a3e4846216ef0f8f831bc143e17a50a928de5a8463155304e99d0c414ca08650f375d0c6180233030ed98596c19ce0a3b04ad85ac43cb62b78a818c200416ba73d10eee98f4419d620ed0eb98fbc461421f2b397082ed43a8a1e4131605cf4612a653d18b418b672c7a30b5d0eee833ac3ae61d1b044d9fb42eba30b5d2b4894b4499a26ed10eee833ac3ae61f2b0e8d8226c18ea7ed1ac4885f54d6a16ed185ae8254c16fa1d7d04a1831d411a60aab0ee982bcc2d361592a968c266c3b361d73047987cac2dd65b40a668c2d7412a650d1063a87cac15561d730579833ac2d366e50a868c2d7416fa080105ae8777419d609eb0eb987bcc3e5616f3053a8595449896b5184a98754c4b7a094528d058d4684a21fc3050d8586c3c361d730bb9823cc19d6099b0ef5832ac15366d91061782d7412a6465105da82954dca31ddd04a1875f411a617230ac95194610020b5d065a858841502164135c88228c137942518ab987dcc3ae608f3050d8cfd43f85545185ae82534de82691120c89b64497226f9118e287f0c45f20a1b0fea8c8c2df230b5d04cd8766c3ae608f30f9585bac18ea6b918fea8777297235d9118e28266c3ae61f2b3fe0829d2bb237fc11c345b64610020b5d043987f0c45f23869050d875cc2ae60ceb0fea87774c3231e5512625064616ba09532d889024410e66a912b48c2d742d060cbd045e9ca8414e96a918eee833ac2dd61d73047987cac3a36089b0ecd831d4b1221d5312de825142faa51a0ac48c254c11a6293b0599875142f461592a048dec44de221e832fe05bc4616ba09530eee85bacce2308f30ecd8b672f62315832fe056c4616ba095304e18250c3afa0b7d063a87cac15561d7305798266c2d3608d30ee98560c2b265fc0b488c2d749cc272e10667877fc2ffe163734088c71413361d9b0eb9823cc3e561eab0fb985bac7de20a8f0f769bb84171a1fbf2e08ce034d82308010f4182154176a090d0b1082034b0230c4105405a0468022154304a987474d0421fbea008c2d742a8677e10b418fa54b5c177e1840082d7412a61fc3050d8586c3c361d730bb9823cc2ae60ceb04d5877ac19563ef10eee82a3c3dda6ee105c687efc10aa0bb50b1082a0418821641050697b8617a609bcb770ca604780a1d5b06788556c157637fd165756b863b0615833f108ffbae5c3080105ae821ccdec21f5d149d82df43afa1f93064d82a6c2d361773047982bcc2e561e1b055587f0c176a15830f2085d52dec3095334b09f5843aa6293b05ae92d84117a6b61b2008214a96c309530fe18786c11e60a9b10445f58616ba09530469896f43ae60ceb130d8777410a63c311ea05a58616ba099b0ecd875cc11e60a1b044d85bac72121fc2a730c27943eca762132508251410020b5d203087f0c1436161b0f0d875cc2ee608f30675877ac195656210f2085904176a1fd50eee826f41686261aa830ca60470a208c8a030c200416ba095336d087904197a6fc10f95822ac3ae6177306758266c2e561ddd0baa8560c61657da185da8929411a56da185ae990042a86)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16870b6c8325496f30a6517005cde6128a1d453c8c8d20417dd7d798aa9822ec2b8e16670664941e414a565798b648554c3b521ea90b8e83274192a5d390eb18274c10b2086516465b9e618021f090ad0856e43cc966798aa9822ec7182165b0ad9929e63ace2e00b93ccc07c2d9152798b64989e62d0e1d5b055d8c07ab8f30c011fae8d44446be1d5b059d82aecb7720cc9229c85a0459be15f0a83cc28cc3b9a0a9ca03cc5b243d52171d0664832ec3d76095b046d85e9c2ace2826addcc30042eba15530aad82aec3f4e1e6738b887e0419920a5305ee858cca39165b9856491464de720a6f0bc682e0c2c6e2aa50fe187c4414361d730b4593ae63f9229f92b5cc7d44146166b9a15c8756c2d0e0c95063287e94c5723edf04e758ae63e861eeea15cc556c15763b1d171687e4c2e5d74b98b64902e43ab60abb172f8232412d20c9505438256c3b8e0a9ca05cc554c2d0e176717de5bce68a321d8d0fdf5dce62d921ea9044e83324ba7215aead9cc5b249492301ea59cc5b242ace5339846d87aec603d433998508e252fa7309a31bed574e62d920cbb04ad82bec2b521538b29cc2874186545398b64833242ff20a530b338596ca2730a5b04dd8ec742c517e398600998e42d916e3985b19cdc4da12152f22ec598e62e1208890b14826ec3b76165b0ead822ec2ab62f950fc05f0e62d9208c9045d8596c13761d470563858a42c9a1f9d06565a0e63f3a1ecd06565c0e6180216c9064382a1c2d0e165b04ad8756c14b609bb0bd382aec3cce0cc904648294ca3921f810684858a411e20cf10eb15b766119208bb0b2d85fec2c0e3de8a2ecd2a64142a091505979476293b30cc9252c82322a3b3162f060085d743ffe52d9048c82c643e9e09731b008333c16ce456904ad85e3c3c0e1784a96cc5b2416ba0953312c93aa412e636010eb385d9c3ece165b0ead8236c11760cfb0aad85eec199208c904389962494b27a5905bf8227c14ae420931c48578c11a61fbf0eee833ac2dd61d7304798572c12560a1b0f4587f0c15061dd304198760c14de41590b0f94566763a08f10b14505662c8a1df904fc85c64120a1d390bf287e4453f21636bd2cd15a4e4b20ce30b8f52966a4b216c8b92cdeba4aae15259a9c48f602c4b31fff33cc878bc16ba095304b9857b419da1eed052b82dfc2d7e1e7f3eb887774b0920ceb1336908243ae6163704698286cb5c21fc2b3ccc224c8ad215430fff955c4a7321e2eb9ccc25443ed153999b00857b42aba1d6705b385d9c2cb6095b0ead828ec3c0e155b04e78b8b43fce6e9906228d174cd320b5916c685b3add330c010f8482c24605a1f80b34cc3004188a345d0f5082ac42aad4a998597932642c5e1fff0f17857b43bda56690fe7532662c5e1e8f224c552663f9216a51e4051266ccd2689927545626615863302b44cc2d7412a67d710eee833ac3ae60a1b0fe18790c16665919228c915a4f23209530aa9959a411a655710ae98760c3a8a09af05f78549469021d5b0b4385d9c5ff14519ab3485afaf23348710a8f5646612a615533c0c8232411760abb0b2d8756c137617fb0b038759c11ce168732b48234c2ba609d304e785b24b83208650b148217495115c198aa98327413a608650fc2832543a4a0b78bc0cc5b2412a65f6938f4858148ad246f1046985f34c71215d30fdf87634e7d22b8f0b14825a42ad2330325f4c96843ab973e98b64856ec2f762a9104ad8236c3fca173b0afd8339c3ece1f43254487bbc2ad2319d04c45c7a612a658490469955c42ba615830ec18751489d26ae90edd8756cf5d309cf1a408b8b2d5d30c010b6490ba416121f092cc450ba62d9209ef0e8f832bc11e21d8d0a9289cb42c5144e98b648556c3ab61dbb3cb4827bc3a3e08f10ec68a1442c515f698664822ec2cb60a5b04dd995a4b0920c010b648254c11a655710ec18273c5c5a0acf058487c242a4a16291ea687e02cad3172f22b4c2514d1e179698aa9876ec2d0e176730b48274aa2d30c8904e7585a62d920b090432858a42d520c94a734c5e74126a16acab34c7cd490e1666984499de2412a67f892b2485814841208d30ae99aca43ffe76a928348332494921e7d237898e243c5e45a90f6b824fc171a3c04a834d3aa4fb521ed725d491bc4c712093f05c68a604a0c22b8f160896ea63ab6155b1a4e52ea63cfa15e3362492924f8521d3ebed4d16a43cfa15e3362492924119265890517516a616ba1ddd2378833acc7121d73050d87f0c3b061557041782e347fdd4ea98fff878baed530c0105ae85d743ffe09bb0edd8596c3ab60a3b045d82e9c2cce155b38b88332411920a530f3e82f743bba46f1067598e243ae60a1b0fe18760ca3921f810b5091ca42fae15bf0bd787e443e6147298aab820bc171a349cb594c200418020b5d3114826ec2b761dbb0bdd8596c12b61d5b046d822ec19ce155b38b887d9c19921e7d0eee833ac2dd61d73047987cac3d161fe714fc948a415021fc12e0487e042c8a7229857887b3aa45353490fe7588a63fce5c28a114c3324f85365890464570a616ba1fff281485cfc3afa0b5d0eee91bc419d61d730f9585f548c915029840082d74b19273c906649292481921e7d0540877748de20ceb0eb987f3c3e56346cb9e4c30042eba41c90464822ec19761ebb25248596c12b608db05ee8296c2f4e15670fc08294ca39316f105788758a83937d710b6485d748de217cd0f219b32412d2156919818596c190e0ba70b33832542ca60a530bfc87734563d6cc9860085b242c5209890fb885cec532e1f80ac64c20043f820a81206483324c69208c8a064c2d7411764a490b2d879f43ace08e70eee96c2419d61ee50eb987f3c3e565349985098502c6930ac90b6482d741a1216290f14823c419e27d710eee91bc419d616eb0eb9823cc12561e8b14fc87f242d4a3c810ff7899b417dd564985ae875f4b09146498fff8565c2e7e30a1063a529262eba08bb0f5d8596c11b615270ab3905c2d893175d052d87d6c2cb608db0b3382c9c82e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37c6b1aac5b24eaaa301ebeaac23d4baab0b7505de877529aab15ad06175d5562d921553045d832ecccf2165b04ad876342f1a177b057d85a9c193a09d3053287fb42b52171d0b6c93a14844a62552e2a857fc12fe15ad063f5895617ee1e770ad6855dab8ab70553c2a856b4137e08ef0eeb9fe54175d78558b1b87efc3dde7f9505375c1563b5e1ebf0aeb87dbcff2b08d11f5093652df2b4fa52b729cf9411126395064a93aa42aa64b15064e8274c3d666594b1cac5a1cb6ca1d5b2ecac7dc415760cc8a6caca7e4eb2b0b830f8894052cb2b355d0bc687634111a542519c485b242eba15530b618334c14ca4765185887dc4199208bb065d8596c12b6177b0ea382b1c15b60afb0b5385b642b524e8510928590c3c6a16750a9e85f043a7a1719358a982543a5e4f14b04ac2b2412a609c505e292414133d4f158b4785b3c47525b150ac18760cee715b159e3c87f0ad62b1f430ab752c562d925be5053291d9410821f710664822ec19760abb0b2d8256c3ab61fdb0bbd82bec2d4e1e3b0b6c98054ccf2088d0ff6856a42e3a089d27429fd94eeca50e530f2821e4844a52251c3892394f1ca08011f508bcb4127e1ed7043b826bc3e22256514fc8d46417060821280acaa94146160158fff82bfc3dfe15970bbb85d3c10be1ddf0b9f97b9419dd7be58f91830cab7cb155304e9832749d5173e58464822ec1576165b0ead8751c158e1687064a93aa4e3ca54250aa9856cc195a171d0b265c7962aa61eb31700587963ede0b6f043687bbabdcb08791f9885f5c13225224ab72c759c8be2165b044496b96117608c8b572c5b0c18a20b91042654b9615aa153cb172c5e342aad42e584a98238cda1208d2b672c2b2412a609c50ee2857bc154609f8bc72c5b7c10da1f5eb472d3d943f9d48e584a7821b42c9d50e585ff859fc10da0cbebfb2c2d7c3b3e086d0b4f53d9610da0c2ebbb2c57fc3e7e086d063f51d962aa61eb339b256d9618020c87102085a1ae6cb0c010aa995194119208bb055d8596c3ab60a5b0ea382b1c3c7616870aa387e04192a0a650ad9832b42d5a164d04d0824d42e3a1fff0b6182bfc3dfe15970bbb85d3c10be1ddf067785cfc10f23f310beb87cc4156217910fc655196180216c9044487e0414b668658b2d822ec603d706586008599c2ace165b046d8296c3d762780a7d2c549c3a4e0b270b2d8756c11b608bb0edd87d6c845173a58aa982aec94921d5b0f598c842bb4b175d0aa987acc2b664a490b2982bf42d5979a58f428b6d42b3569a596ba82d72934b1ef30f4188652a34b081f04d687fba834b0ac90b45879ac3f92099d04965da962d4a0a84ab52c59fc135a157ea352c767c135a0b9ead52c575c135a1dd6a552c7d7c2dbe09ad04ef58a96908a42a5ba9293aa2f94b5b4534529fd142aa67b2506699dd143fc6703916ae85b3ad14b0c010b4087dc4199208bb055d8596c3ab61fdb0f1d85a1c2a8e0c952b1297492f64b5d252c62830042d9e7d250fc08556c3ab62300be92c7c2493895d258aa987dc4918a0cc8ba92c3004d04a16810fb88332411760abb0b2d8756c3fb61d670f1d85a1c2a8e0c95333c95094ac4b16c93ba287f8c14ca5c890ad482274c44a522585e887cc2c44b16c304265089610020ac905f082044152e6d85060b550965c021552b212c5d742c2616530b7e82112d04b16c90aa99fd148b8a0cd33ba287f8ce0724079064a823c410ca0a650664822ec1976165b04ad85dec2ff61e7b057d8301c2d4e16d90bbc856a4113a4e85109a517162aa649c51ec08756c5db949c5bb6283274c38951c59b3085d72c38b155320a28274c19e21d673e3883322ed8b155304788332411760cbb0b2d8256c2ff61d67060385de413a60c6306025731618021f8118e482622e98b095305da8a83c3e5608b31fb4563162aa608c92462c22ece18b165b253c5431614261d3505565031665f20bb4bfa2c5d7417ba7745064e96912ee8b16c90aa996ce43d666279064a56d16a4f20c95333c9c9e2e68b0c010b338799c2ace165b0ead8236c14b61e3b0f5d87e0463a21f30bca2c552c145630beb4a2c2b242c161e8b275c5451612a667110fb9505162eba155304e9969143ace176705ee8596c3ab60ba71856569161802155304e98759c16ce17670b2d8256c3ab608bb06338556c7b0271710464965c43e2558458fd18240c3ca548458fff8ae3c199208bb065d82aec2cb6095b0ead85dec3ace0afb0b5385a1c192a698529c298e143c5d5385846793012c70b09452ac250e1617061fc314dc85f62db0b0b830fe19a7e4181955858aa98327413a6086504e7566162f1a1fceb4c2c5a3c980a6a852754546162aa60a650bd28274c2ef20a33060253a162eba15530b61854e42c721e33176656a16157216d8b542d99e4111a4485043c831e4ddf21ef50aa98327413a60a650b6c9bfe43e5d4485a4428327c17be083f39fc5221616ba09533a828208c2ea61f970f7b8855c10a60a83054d85a6c11e60af30b0582aac9a0a0b8305df87634171a0cbf061b99dc464394d05a4fc821baea0b6505250255416b6821fc2b282c2b2412a609c505e28297ce2094905925e82abae20b1553064e8227413a6099f043282994788e1e1f0b6c8214c3f260ae337fc88d5c155d4a0599c482d742aa60c9d04e9874cc80e21f5d2a7c530163ffe0bf705af82ffc2bfe09ff052b858fcccf2088d2dfc9bce43dea65b93fbc9bfe62d92175d0b61832742b5249f91766858e2b7f31553043c92de43ddd73f98aa98227419be0c9d0b8e8274c2dbe1d33192b82a0c170649f90b575e7e63f86080d34fcc81a42c3549f98b648554c193a15a904e9854e414ca16d8b77cc554c193a089d04e9829942edd46f98f918a2eaf5f308530fc98328cdc714af9844d82a6c3ae608f30b45854ac53f217e4b67cc2a8c10a623d10466553e6166e6e39227cd90043f2578f98ff78228cd6c168f984de877e42fd60af30be5583e62ba640f9ac108254afef315530664822ec1576165b0ead85dec3ace) (ReplayFast.packedGroup 6 0x9450657879bc3eae1d1f04689d6528ddb0b5d04a987c0c2bfe1fd70edf87ebc10e61f1136c25f3b6159209533eb69ac54beda17c50ff29bdb4178a0a5f05af8235c133e772d043987514d25a7fccafb6c2c74e9716f6d8be287f9416ba09530b819b9b413ca62b90aa99cab4955a09d30e9987fb4b3597d6d8aa983194447e2e6d064a854cca0d9656d8aa9831e414f230b10eab83194447e2e6d1e3e8325419a6506d37d65b9b61802175d0aa99bf342f8a1fe53b969feb42a660a5d37d68274ca0da0d09173687da42db2785504d085494985a1f7505bc8ee44c95a153d0ede82f32a0db0c010fc085bc4c7597fad843993eb4df5b40890aa953eb618021553395692ab413a61d33042e87fb4b35a2e6d0fc098eb62daa0bcd2ad68558c2a4a0bf90b2885f02ab5b175d05ee876f4f35b17350fba566b6a95a69ad8bae9eab42b061fc3050d8586c3ae61773042d830cc3a46261b05e6879f4a5c97aad84a996ab611a61543105f52ab62a661552b956c30042aa61ef10b7882de43f020d093256854cc114954ad8fa185dbac95b0c010b6187c9478fa3fdd042e8574413421ea10ae687dd4170a3b910b8996262ee5b0c0105648254c178a0b5f05cf8235c133e08731e239a0b43b3e692d05578f1f4925a085d0b7887e041a121f690ae88ea92d25b1f1121c2524b6180215250f928f1f410ba562d0b6a930b43f022e6d0b6c558b61802175d05e68748c2ac61d9305ee876f416c616e30fba8787c2e6a1da136ec530b62d8616d5056a8294418860c59049c560b62a4a6dd8b416c56b43f260853067182a8c46ae7fcd8af785494155d6fcd8aa99d2e4192a15d3065287e947a3a0c650519878cc2ef216d938e6917343b3e0b5f05cf8267c3c3e08730ad69cb328b9b52cd3c2a97154180a08733f665c73618024e850f1c87b0414a17ecd856482d7452763bbd0fae9e3e43f9240713d7c820946e764af927a65cb36788e26aca966d0b34c59b5ccd3c2a50b369d0a242d05285733610e670cd121682bc4b8aa7055149d8f15c5e5278f904c18ebe2e19b0a510af893a14100a5c55042c874f452754f4d8eeb8575c13ae15ad1e2399ae2f69b16c90414878a4c46a17b30fd9821cc15ca09e50ef282f94946a4ea93ca685cbaca9b16312c08828c2f29b4e353d9a972d4125e538d2fc6959349c9a464d0fcb95234197d4e4d8bf3952342c9d564d8b8b952343ebd464dad2687f3af49b1e7d0eee5693610020ac904a99523417c217e1040885f2411a6099b0ecd875cc11e60c0b0f5585bac14621ee705c682a5c16ba154304e19fe3650c21ddcafc6c200411020c810f7b8ad04196e099b0ecd875cc11e615cb0b7597a32a71b08f10664822ec19760abb21468596c12b61d5b0fed85dec2ff61d670f3d8301c2d4e17a70f1d85a1c2a8e61f4af46c5b2416ba175d10958b76c3a4616bd0eee879f42a7a428d066487dc42d527f44a146c22ec3d76165b046d8759c2ace72f4aa46d66d4f9ea0cc9045d832ec15761ebb0b2d8256c3ab608db0fed85dec2ff61d670f3d8301c2d4e17a70f1d85a1c2a8e1567397a8748cc3ea1d2f0b8e99034c41a1ecf3286954362b9e31c4b286c200416ba099b0ecd875cc11e61f2b0fb99b8342d2a1e95255282ed2dc1b08010517830bc135a0b711b7682a042aae0a3505c69c836176a1f9504175883610020b5d04a9828642c321f8f0ec7922d43df1640d840082d7412a6600d050c87e3c3b1e48b50efc580363d9e080105ae8254c8fea16950f4a8327c954a7da0a3fac573c1002095304698266c3b361d7304798572c3e561f730efc828bc185e09ad160a8dbb42c821557054082e34146a27ef0417587d6180215530b618749418c61663064a8274c113a51852b128310c2db2168132bc5cbd62aa651c51fae9ce945c017cf5856485b2416ba175d04a9821c43ee208f1067885aa415527f450a9e879f4cf6a41750ee287e3c193e15ef0ecf82e7c8d4a63750e918568ca38a1ddd39a2899b411ad637585ae827e42b961dcb05e59c2d43ae61773047982e342ae60ceb0455856ac133e1ddd36088b05282eb095333da8234c13361d9b0eb9823cc2b961f730f6585bacc4ea64750e9192ce4a389627585ae8763c3bde081f0ff7946943bba0a5513ce591d610020b5d0efc827e4143230db0b02932d43bba0a990f5e82a04145e0c2f04d6828d4e98967b585ae8254c3ffe082305118588c183e167f2b52827e417961fcb047987bcc3ed6166b0fa6823343f2a151cacdac5b24adca63950f548554c199208bb055d87aec2cb61d5b046d87f6c158e1e3b0aa38559c7eba0c95064e8274cbb4a08892b125f2d6614228a4ae5ac5b24d0ca1526a65ac200416ba16950f4a8327c954a09df3a628247a916b20bd04695c2d62b961dcb0eb985dcc2ae6099b04558c7143b3e0b9f046b91a9458d97b35b29a8549c3a4e0b270b2d8756c11b608bb06438571c3b761f5b06649a62411916535b93c822ec15761ebb2e448596c3ab608db0eb385a1c2ace3f5d3b1a832529c6b3f5d2da25d8d62eba15530f598274cb08a153d051994712946b523527545c8d618c609d2a91acfd749ea962359fae91752846b5c352c1a5f0d63e860a16ae1ac2fdc2aee1f37045b832dcc80226950ea28b7eab06b7855201a859bc2fde17573fca822ba806b1d453fead9004f5f15fd584a982e0c3f860a1b0b0d875cc2ee6099b042d9f4e411a54bd58ab59e0043ad553d585de8794ac7ab0c79056750f563a8a7af8beeac753c3a7e0b9f0abf855dcacd155d5938f85d72cbab1f430b6751756c54a42a537ca93aa4adaa171d28ead7b5416fe1d3f0436821fabdab76d50b5f826b43cfd76d585d68e0b2adab171d2e6a935543a9e09df05cf855fcc5aa4f55346a58b5610f20c79053c95d52b9ab0b5f05ff8233c2c7e4f55346a821e418f20a793daa5a3562d921ea90664822ec1576165b0ead8759c2d0e7754a7aac2234b6897755b1aa83252aeab08ef0eeb92d54175d7b558f77829bc2c6e4b558bc68e3dc7c6a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c92851daf0cb2e160a3860085b242eba15533ae18d4443ab6155b059d87cec157615870bc38311c3a4e0cc90464877c4ff8657c31ce88d274d7863d810fc0857c41a1208890ed085a842c5208f505ba856ec177617bb154882ef412b6175b046d87f94164a153d0afd823ec3ece33b104e9879f45162168f0e999508ce847168d0aab5508e2e5e08732d419260c754a338920389140c185d5023858f85c7c804715ad170e5ff0e180216f10fc0876842b9a0b74abe1daf0c1802175d0fc087684faa96bc3860085a043b823c2d05ba85cd42e120c8932c48f34c4d9975c3860085b24111a1d8d0bc690974199208c90438877c4e88617cd0b84822241912162904dd876ec2cb61d5b067d8571c2ab61f810b7885b042b820af117168a2c4153a15d30b978200416ba095304399d50ce286169504ca85c5c17be0cdf0b6f82b5c3bde0aa316ce82b241336179b0eb987bcc18160c6b050d8562c199a1fc314fc830742fea56b90fe45d50e3b3e595d367287c943b961d390bb982a0c47f171438b47824bc16ba6a430fae8a4ec8c8609cf05719590eb4860aa30f675190e3ffe4bd504b65690ec8021d92b521c273c948709530617820bc3d9e20bf320082a8cd88708d304718764ae88716c90bae8554cf8fa6afd300190c0c743e73032c4182bc4516278830b2d854ec100e0c87064a825a414ca16290edd85eec3ab608db0ffd8749c3ece09d30ae9828cc3fda239105cc854f43cfa718328c185cbc9307094504e75c60e10e6172ea8c1c5cbc67125a833d4187e3c173e099f0ecf8787c788e15ad1d565ea0e2d1e6a82ad41d480c2dbd6a83b941903e43d7d7283a6418dcec8a0655710fc98228c5e5233d0a641c254c80e208d30ad6882fc137d7883a89c85b22b1070c010b648554cb206096906849d2e4192a1e33064382a1c2cb6095b052d8776c3a761f811f0f857043a7173038b6482c242f4a28c8a181c7f942a4a1f250b649e40c161216293281d08f4137545038ad6828baf20776032c81c30042d92162904dd856ec2cb6095b0a9d85cec2be2168104c45d80e2d9215530ab4834243cd27c3d0b2d8759c880609d2a901c200416ba1e9504ca8277c123e15ad0b7189ab449f2162ca201dbeb42b8e165b0abd827ec11ce75fca801c560c18656003860085b242aa616f12cfe855a412d20b090684879a4beda2e5f177687e043e4a1d5b0f2d8274c3bf60ae704ad875ecebfb1e432afec5d7417721db30efe87d62b3fb0c010b64858a42b761dbb0bdd8256c3ab608db0afd8556c3ece1f812d7e8790c63397afd8f9187b3ab5fb44fd0aa95abf62d9215533c7e991f4beda162904dd85eec2cb608db064387d9c192a44fd85328f872f1fb16c933be825a43cd2723d0bae8554c2d860c953a5c8321c19a6165b0bbd8f65acefb0c010b6485d742aa616c30b14826ec2b761dbb05dd85eec2cb6095b0ead85d6c11b6153b0b3d8201c190e15c70b9d857ec110e15a70ffd823ec3ece0ad937d6832542f4a0a6504c48274c2d0216a1373c828cc47220cc305ee82162f8fb30b1358a85a3c887a1fe537de944f2c8fb15530f78941f45cbe1d5b0a9985c1c1149507d8b64858a41376165b0683958f2df7b15250f92942f42de20c010b648554c14ba15cd275e858a4137615bb0edd85eec2cb6095b0ead8236c3f0e15a706338339c2ab63d810fb387e0413a61da13c5e87dd43b663b910b8953af61802175d0584834245cbe1f810ead8296c3cb61da705738f1f42cb6095b0fc38319cf17a1db30b89857f477221f74bc5ec5d742d860ac31dc887bf43ee950bd860085b242eba16c337d68571c3b8e0bc70be38596c12b61d5b0bad826ec2ef61d87042382cec2fb61efb0f53858a42db215f11f0f834242b821dc1049c8310c17ba15bd3cd6544f62d92663d0b14826ec2cb60d070ae39beb4ac7b1ef1251e598f6e47a2e5f0f788756c2e0e4a3d858e82292e47b5c3d1d8e8296c847b165b3e1ec571cdf595c3d8aa9854ccdf5a08a50fe38236c3e0d443d8b648554c743e69dd064a89964190e0a870b438596c12b61d5b052d826ec2ef617fb0eed874ec3cf616a70b14927642db274b92fb68ec742ef215d3051987fb4859a7c352376965745c5a62ccb4eec5b242aa60ca504b4858a4137615bb0edd82eec2f76165b04ad8756c2eb608db0aed854ec2cf608070ae382a9c110e08fb0fb385b643fda42cd237696574f2ba0b1d0f788274c6af21d33234e9e15410e642353dae99d74f55a17ef0fe2856bacebb0c250b12822baf6bb54ad3d568560c3f860a1b0b0d875cc2ee616cb04158216c186609930f9182a4c723609eebcaedf0d49cb9595d85648254c138a0bc505af8235c133e0aaf04399a4b2dcbb4e890aa9539762aa61fed054e828cc859a0cd30ae991bb43cca34810ac28b8b4a599425d8b648554c11760cbb055d85aec2cb6095b0ead85d6c14b61fdb04dd87eec2af6177b04fd85fec2c0e1d870ea382b1c2a4e09a704338759c11ce0adb0eed874ec3cf60afb060382c1c118e1dc70b9385a9c2f4e16870523858a41752409d0f26995b4b53a74b9064a831943fda1e330b6c9c7342d1e77ed234ec295c10e64224ad4ec5f143fca6fad3eb69ac542d1e080105649dfb43fc217c90ecb8295c3dce0a9704399a4b4e55a0c171e3e942763a661fed34d650276180215530b8487e74d03a5f6d058e8f47413a64cf12b0e8b9b43f0216f10b6a91474a78216510a92820e4ca3a591d270e9a0e2ca3b0d1336ec5147677221e350fba564762eba15530a9e94f042f320839051c859f412ea16ad270ec7d64156609b8ab0ec30042eba16d90ee885a049cd2093505288244c1a2608ad0a9e85de43d9a09cd0b6687dd42f7a15bd0502824e41149681d8aa985934f8726fad054e822b4192a0cd30f1a93fb63f4a0b12bbf6c7934cada7ced35f69efb618ca6fad064a5afb6159209530aa985b64d62a6fad3a5c832543f4a1fed0f199c7348dda6e6d0f72827943eca7eed05e28235c133e692d05575fbb6f0aa) (ReplayFast.packedGroup 6 0x1f80b1c5c2f94638a099b1664883eadb17558b06005362e3aba089d16bc5562e11c216e10fc05162e3ab6798b8e938799cf915698b8b648554c2a4e1d270b2d8756c184e1dbb0bb387574ed17089d0f8e99a2e5ec21628a345cdedc13757a8bac45823d2b5171d2306295aa2e3b0617d8a545c30046f6a528b8fb082b843f01428b99628ee52f917175d2c459d7c43ca608f5067a857f414fa153cbc45c5c2c1891588b982a85d72d1170b5d0fc98214c19c63bf8b045d45142b064250bf85c5d742aa6161306099dc2e2a7a1fa304e959c2e2ae23fbaa385c7fdc3c8a09cead85cb744c4e16b0ba9858343c3f5a087ea985c56b414da0b0ea185c25c415017d0b84f48d9c42c916d0b8bc68e5129a1716c911af8d4443ab6155b059d82aec14ce0cc904648b37c9be60c010b648554cb8f24c0b0b848ec74161215690af8875742d820a2704ad82c1cd8160cd30b19947143e256c0b9bcf82292981716c90aa9858a4137615bb0b2d8256c184e08270eae85cb42d660c5ca005d824c9de6088d1a888756c2ab60abb066482324bbe65bf38b6487f9412d279f30b1485634131a2a91049f577ce2d9255f326f9c32544e5a27bcaaf9c98dc151a168d0f6b5e7ce2d921fe504b4858a413762a910b2d828ec693a5ef38f6b87a3413ad4ef3a57985cbaede70ac9050d8586c3ae617730b4582e2c74094af384399ecccf9e6168f30b9959caf9e70c010b648554c9f4a56e524789d9cc11760abb0b2d8756c13761fbb05638239c2a8e35110b1485c243f3a3d1d0fb482c7413a6637318ef85b442a621f810b789b5cac6e7175d0489876cc3dfa16acb6b9c5d742a7a15d529e0555ce12a60a1b0b0d875cc2ee6099b042d8234c2b067be4b0b9c28bc175a1fcebf39c32fc175a157eb739c7cfc175a097ebb39cd504180156738e9793cccb0e54673840082d7412a616950f4a8327c17be1f5f05da87cac19560aab0eb9823cc15e6099b0f0d85a6c45b958738fe782f3c2b9e5072b839db974192950738b6496ecc3de20cc9045d8596c137616290e8e97db42a4a63d5239956ece8e6673b32d298a2c2e767092f043c8a2c43d9e61b3172f97db473be1d5b0f1d877ec2e0e4a3d0b67827443e6208390f21876e2c3670c010b64858a4137615bb0edd85eec2cb6095b0ead8236c2bb60a3b045d8321c2bf6155b0fb383324119216f10fc0822242d4215a10f9887944a1665afd0f5c9c2ce10720c94a859c5dbc11de56d333695fcce11a615830f918b5629e6716e50ae787f3c179e4733859b959a2f667080105ae8254c166e523304ee8577410460c23051185d4c3f2e0cbf0b3f943942b26089b064d85a6c3ae617730579855cc14d60aab2519830dcb4a60bbf0fca82334176a0a750b108290415014a33853c90ce464395233bec985a3ca6a60c79053c82394179e15cf0fe79fb4c2f9a0c2f0436830042d925bd339c98596c11760cc9046485c24111216290edd8756c2ab672290fc056f4e3ef20aa304298226c19361d730bb985eac2c961dcb053582934e726165b0a9d822ec199208710af8823343bf20841052a82662fda751d504979db4cb4a61556bb69d534c185d56d38bea9cb4acda70953042987e4c5bf61f232569c7d8c6b5172d385ae8226c2d361d730579833ac15560bb53a69c2154701954d3851787f9cfea608530fc9820bc3ec60ce30bea87e54818a261abfa9c20042d360af30bf982aac582a6b530ab0879042faa0bb4b5a9c28d4e4194b538610828843d095353840082d7412a615cf212994754cca616950f4a82f7c3ebe16df04ef82ed45c3a1f2b055587f0c3ae60af304cd85a6c10a61f930ee9880f2cca77dd519c49e94ecae244f8ad29c2e346a2250611e028e744b75162538ac18a4ea84a70801060085b2416ba73930b2d822ec199208c9043885c24111216290edd8756c2ab61f8105789ee4c2d2a09950faf85b7c3bde086d367c5ee4ed1ca566905f787cfcffa973938b64826ec3f7641930b145f64e2dca1d4504a285a3c2b9e0bcf0b649b24c3ab61dbb063d858a4832651d5383887f3a83270c010bae85c243f3a08c93e1c822ec2cb61d870ea382b1c10ce164d0456857f4f92609a1059a5f24e3ed22ca127f65b24e1802155b055d833241192509328ea8222419121f810578827baa127707139bc5824e10020ac90f9a9aa8c11020c8105e4823dc3dee0bf704399ce8cc62616570b469978cd22563138b6485e349be23c0528308756c2ab60abb1a4e898dc1476272d16885a44e2fa20a7932009384c99461d8d053b9a84ccc2616b6a709c55dcc4aa5613b2b887e4acc2716c927d295b9419124212b509c5b24ebc64fa52b7294f8c842708c9045d832ec157616bb0b2d8256c3ab6175b052d87f6c13761fbb0abd85dec13f617fb0ea382b1c10ce08e70eed82bec180e0b070ee385c9c2d0e0a47204e858a2a7c716c90b84858a41376165b0ae3983e4153975e38abb989544d5965e3860085b24d9464aa30b2b8763414f20a771e239538c3ab6155b055d8b97c199208c90b1485bc42b7617bb0fc08256c11b615a10b50857ec3ece1f43045b96bf43c860bb8aa71c5b2412a6155305ed830ec3b760c7b0fbd85bec3bf617070b4382f1c3b4e17670573858a4beda17c50ff29b18c2d6e1f43045b888fc5cda153304e9874cce2c60cc9046487bc42e120cb70abb85b8c3b261f232d565c58e11760cbb0b5d8596c12b6175b052d855ec2ff61d870ea382b1c2a4e0867056d8301c118e17270bd38291c813a1e4d28365b18e2aa60b090464822ec197616bb0b2d8256c2eb60a5b0abd85fec2c0e1d4705638549c10ce0c07046385c9c148e409d0f269cab4955a509d04e95ce8e2d9215530b7287b94bae21d4504a28756c196e16b70edd831ec2d0e17671a88937c42c52088d0ec68595c16121fa5053b832542a4a0b250f9b8274ceb2a085d39cc5aa8e3a5e60a2a551cd4443ab6155b055d8311cf9470cc93fe182322d947178d37705328e1802351118018756c3e760abb0bc38311c1992)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d730ff987cac14361f9b3bed820bc10020ac905ae8254c3ffe409b3f5585e8418823ef1063c82a4415021ec90f14820d418420bb505fa87e542a860b430eee82bac2dd61eeb0bb9823cc15e60bab04b5823ac3b36086b0f868234c189a0b9d1a30858b43a460b630b9b87fdc185e1eed2fed9002c14a6156739a28236c2de21ebb066457f6e2d8a0cc53d7e85cbaefb7695b05ae55f6e10020ac904a9820bc3d0608552d6d831e4e3b61f2b0455875cc2ee6099b0405826ac3bd61ff50f9482d0c152208d30aa097b82e3b7080105649026c176a0c41041a82a042ae61d730ff987aac15221f290ffa56b6e10026e211a3498d6c176a0c41041a991c2f9b7445b04175736e15920b5d04a998d6cb0b61d730b85824ac16560a1b0fe18550c16861ddd0b75827ac11e61ef30f458766c2de63bf104698fbc43c92164904198dd6c50121fc8b1add756c86b751450b4190942bab73ef13a2d5b56e16ba5e5b2c2d875cc2e161f2b28ad8fbc4d2b716f324adc7bcc13d6380ca8adc20043c920a750ba089af2bcb70b5d04a987d74c4b61d730f958226c10a60b23055e829d41686361b1f785896e2ae63ef13a2d82aac15e6169b38655d16e10020a7530c8831d288b7685b0b9b9be6ab0b7402105ae5a16e148a0b37382ddcc6cef3608e50ffb85b14f9d6172eb7cdc2cdc8f36779baf0d857942dca401aa3cdc2d74e63616e50ffb9e26cdb361f2b0eb9833ac2a862b813b755b66e813617a134cd85cbc85d6741b0f7687e54185d699b8ef693a6c2b860b5d1c06833ac3ae61eab0ff6830329d3708010bae874f43d060855143082ed42b5608350bea823cc15020a2f05f5821042c824fa504de9c1942a7a1d2328e25e26e16ba15730b79875cc3de61eab04f59d46a8137080105ae829d418ea0855062a9c06aae3742510ac18254c3ee669a504798250cff61731b85ae9faac1436161b0eb985dcc19d609ab3a8dc550ccd55551b85ae8254c3e560cab2c8dc75cc11e60ceb04cd8786c3f861e830ac18a2cabc370b5d3f5599fac14361e1b0eb9823cc19d60cab0aa1829d410aa1ddca90dc7cac15561d73057985a6c3f267d7138655d06e176a501b0fea87aac13561d730bb98326ce195701b841a997aaa03715c304065806ef69a400aa00dd9fac87d61f2b0eb9892ec2b0615433b7559fae16ba3ef10ab985bcc3ae61ef30f95827ace9a645eaa1f5c200416ba0a75063a8215418aa36c932f5c7f54788145eb853a9a7aca3d63ef0b4f5c29d4176a1fd530f5547ae65021572b0f5c2d747de20cb50b799269410194eebb24487e02edd70b5d0f95822ac3ae617730675826acff194aeb8b6487e44196209d1136050baef69a4af2be75c570c16ba154305a193daca1d61d7306758986c3bba08531430881a4193550eb84a987aac11362861042982f4c52754f6b96ac830346502261ab3b5c5e7414ca08130ed956dae13061fc2b5b5c20ac18561d730bb98286c15d6159b136f575ae11e61e1b3f55535ae2b06702b0469555ae86961f932ab89b424fcd5596b86058582c554a1d730479833ac19565b40bf35c2d74dda20b7d117c539aeb0560cc8bb35c5b14c095566bbda69824accd71d5b0aad931aaf4d74a8b1c869162c53014a6b860085d9c6ef61d5b057087d847d915c6b844e88f82d8d77d4b0eae531ae18021761067087e02c8d708c50562827baf0d716fd2c35c798c70f9686b8fe18260c4641706baa55858a2a0d7165337d58794a80d7165333d58794abf570cf127255beae2eba155304098284cee1567ab8bae8554c14c6086335d5c54f43fc609d2b9d5c5d743a4e1e670b298794c14262740b6d5c302486154dab8564833ac2dd61d730479824ac3d163bf1104c526ae2f321d990b8e8c2b2c3571d5b3255506ae2e4a0c94bf55d10843f855eab8b6b85e3411bd4eabbcb88554ce18a0c86b355c77743d062860bd55c318c10c61ecf0617855c418da1f95116250aae13d63d952e55c7bccd95716f31f78532ae3ce20a80ba55d66142aad54ab976e8554ac9570c473cc587f3af15708f90abc562ae571e3c04b455c5b242aa616290af8982ae2f7608db0fb38f872be5716c90edd877ec2c520c6504e8876e28e577e393e1c5ecae2cce15670b2d8236c14b609bb0f5d908a2865756e51b005f4ae9d960c651e3e5b4ae3ff60a070bbc82012aa570835042082a028a570c650b145e4ae2d165bcb0eb987a0c7db9712b8aa9876ec2f761d5b046d8c5843ece7234a715c554c137617bb0b2d8236c2cce1f67391a8294a94571d8d30255c8ae185e56430b97588aef0560cc8a115c2004159216090fd499532985708010f429e5142aa20a210b185e0aea2b216c8ac15c5b245cbe0cf10b145c0ae12862874a815c79e42aad602bbda685b3cff9717a5398183254119238510b4355f2ea8961d5b055d8799cd8955bcb85ae87a2c11e616eb1e7e54f2e2aa61fbb043d8596c12b60c8705b38e842eb971e1338b85572e10020ac905b2876943f920be10bf0828c2e3971fc504fc5472e13d21f88b0e5c2a8c3b2541cb855d8311cb8955ecb85a38331c95954ecb8b648be342aa556cb845d832ec2cb6095b0ea38231c95971e4d05e65cb2e2d923ef90fce832742c517ccb84618299466061db30b2d8339c1176095b0664823243cb615bb32c45c32e12a61f93042982ccc4c357f4b8f1b9dd2cce964f4b84f298e2aee9708490f7282922ce97170b04458322c3ae608f30579833ac3c360aab2a8250d2e168a424abea5c5b24ed161552b6a5ded34b4a54d4b860085b24b91275f13c849452af2976c49060085b24e2e24a4928a5c756c11920cc90edd833c42de24e4b8b14834243f01564b8bae9622cb49652e5067a5692e18023c2d2c4585b5411ea624b8a9a87e0284972f292b488e1a2b8976d8b3e515b12e19920cf1166f5d12eb1161e52aa25c5b242aa61dbb0b1385d9c3aba0b1d0b8e99a2aa0976d8b3025c5b24691a390d3cc58332411921d5b0edd8589c3aba1ea90ab4858a2d7171e35049a854f43daa) (ReplayFast.packedGroup 6 0xa31304b820842c820b60ad4bc2004159216c9062087f442e220a810fe4830841752166904ce8550c2c521de30517930ac137609cf0b2d8784cfaf16097840082b2416ba0a310aec820843ea20acf05b087f243c820a4106549985c183a1ddd06178768c3cfa794b0efc82d8c2af21ecf064285494ff9609ceac8bc2004144215430aac5c45eac2e51178fa19785ac22f0ac91e608de843c615e17866c85b3c2cf22d0d05675585e3e863cd4b30bc7a0c3fda0a0cbd0bc5e34f4d55a17852d8556c3eb6165b0ead8236c2cce176705939622cf2121e5333d598deac82f1f35240b5105e3ffe1f8f064f9df9c10bd481785e79005ae02f09530ac182f4c3fe940178b4797f9affcf2aa50f1857f9eefce4ea8b7f3c22ec2f765dfabbf3d651c3f720879063c829e42bca1de50eb2823942dca28b1059b85cdc2b9e08170ee7858bc165e152f0f4785f3c159e16cf060c9bc9c2f426767338387fdc2d8a1f45066285cbc139e1ecf290d8b7cc81ce7ce705da82d0ce90e09f50efa9c16af9cf080105ae8254c3faa16210eee98fec19d60a410b20875cc2b96089b17ad883743f2540e7840087a0c10aa0ca305da8e9a42c4263a6b3b3d9c1c16ba09530ffb9019cacce172f290d9aa1c185e1f9505da87f543bba0ceb0b75875cc11e6089b0ecd8214c3f26172305518234c3d9e1f630471828bc139e0ced2b435599e16ba089304b9877b47fde380d067585bac3ae608f30f958766ca0ce080105da87e5418aa0c2f31fd83084aa0e0a2f38bd923c49bf550678b8682434a575406785ae87d743a7a1e83042a99e9c12e643a6b3d3c20042e5e521b354382ed4185e162133fd98e9e2c8263faa1d3c200411261ded3da69da9cc7f6162105da87cac11561d730bb985a2c2f1617ab0f358266c101609ab042d8790cf78d76a7840085d7410820a410b209929c176a17d5051793e94e0ca153d28e28284c3a4668f90f678798c8e5564a78f95822ac3ae617730b4585eac3cd6171b04cd826ac10b61e4335135bc9e10020b5d04a99951c3eba1d3d0f418215414ea1f2b045582aacdff61d730bb982bcc2e5e15730b4585e2c2f561e6b0b8d8266c101609ab042d8322c12e61e432da387fdc3bda16c53de382a0410826a272635965eca58d6a2786008254cf69a0b4304698574ca58e1f810f6895f1c145e17d53be3830bc189a54870f988584450c20a0d068685874145a0c2d17608782417c577c7840e99b1aaf8f088926789f1c411917bc7840085d7412a615530fe082804e776090d068682d0c161a08d30ae994b1c98d641c70517917c49f4a09d30a9e8204c2f3a7ccaa0e3c2b248d8e1669051687f24189a161d3363c5a8c186546c78ef882424139e602b0bd288c94b05952c78b6485d742aa60a5b0f2d8556c3eb6165b04ad8756c11b60c870afd8209c2b4e0ce70edd87dec2ece0b2704e9854f414ca676b0ff1876ccbaf6223f0b1456d1e2c921e493d7d9b9ecd1f60c2f051787b3c2dda0ac50f318c5843ab6717ab2a3c2d74813660210f955651e166e5f8735239091c3d06085505da8573cf8f6571b1f789691c638a099b0eb987aaca1755a47848698a1ad48f1f2b0eb98266c2b9e31c52a8d5091e2b9e571b20238c71413361d9b0eb9823cc3d5616eb26435611e16ba1fd50eee833ac3ae60a1b3f555011e16ba7f87a8109faaabf0f7b870ae79546c81357787840082d742ae60ceb313d5ee1e2f661fb32cc38573c10020b5d04a98234cae36099b0ecd875cc11e61f2b0b75829d4a4f60c74acc3c215414ea1f2b0eb98266caa19618785ae87cac15561d730579833ac2d36223aab43d0bac690222251b005ea1e1096092b116d5aa1e3dda55fb21755ca1e14f209613fa558a1e10020bb53cfc831042c4263faa643d704416b97487bf998254aa90f0a3b0f1d8596c3ab609bb055d939aa910f1f4704638331c2cb6095b0ead8296c13760cbb054382f1c99f5670785ae8fbc43cc215730b7995c6c3ae61ef3063c87fcc3e561eab04f59d34c8ff575079c2883322aa0f0ac90b6482d7412a61f2b32038550c3bba0aeb0b7587bac2ee608f30579825ac3d16086b06268d9042c5a169d0f4e8267416c608d30fe48574c3c527d790f218596c660609bb22955901e16ba1d9b047985bac70196807860085b242d620ab10b6885a842c520aa905a45bfeeaa3616e5290d5dfee148257fb8b20877e2cff71e8329fd51fee176a7bfb85ae87f543bba090d39dd5cfee3d066252a9fdc228c74d163fb840085584726a0a80aefdc7bb49cd56dfb9b3c828ea9bf71d5b055d9d9caabf716c91b008759c2ece1f670b2d8756c11b60a3b045d85eec19921e8f0678960ac2c521d6f04e88797415617afb8fca829d43e560aab0eb982bcc2ae6168b064594deab9f71649347d8792299f70c010b6482324199264892fd55e3ee16ba15a31c065a3ee10020ac90538879c4589160fb8aa9856ec2f76095b046d8339c3ece737b04e959dee18ca09d10fce87da42d5a081329e55cdee3c86676aa9bdde9ec2c91637b8b4382f1ceaf57d7b8632888fabaf716c9041485c94e0e5757b8aa99f4ac19a60a6520d582a72b2f715d316ce5a5ee1026179d0f965c5ee12a615530bb382b9c3c860b433d5d5b9ee10020ac906048f622acf735890540599ee2a8e084d2a255e9ee10020ac90f24859c4512a2c48a93dc3154c4f71ddd0b1a82a02f8f70801053c95c6c6142487b2a8d956ec14ea0c75062a9a1ee2a420a80a43dc2f94638a099b0bcd875cc3de60c0b0f958562c3c620c750b888344474c17bbb84a98560c11a61d333e955ceee15921e8318208a1843e520a90aeddc20043d0628610aa0826f2ab7746bb14fc85a2c3d161d73047987cac143616eb2a82586ee17ca31c504cd8766c3ae608f3060587dcc61421630a35dd65ac2c617abbb3b59f222b5770801053a831d43a8224c4a95dc2d742fa20b8d205d8c71413361d9b0eb9823cc3e561eab0fb985bac2a861ddd059b942eee8b66c110417502eef9b61611059b95f6cb0b6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801056482f94638a099b0ecd85e6c3ae608f30f7985c2c3ee6158b0f249b8bc2c916b2f8b648554c11da3e1aa997c7e0445021edaa197db88458297d2f84e89e35aba5f080105649363c10a6089b0f4d8a6a43ae61ef304b8859c42ae6168b054582a043f923bf113125b8be12e24e2f8b388b122ec5f5a2f36c7558be151a17d53710831d2f45f6e7b0b24568be151a6400b517c254cd05e76b704298b3f43e4608d319ed9b0be3b36179b0eb9823cc3de6170b0fb98562cb9f5682f844d87a6c6e7a1d730f79833a42ae60a8b1f5d5bf3e185e1fcf05769512aaf9f72d70fe759f3ef1560a84a3e7c2b243e460c250ac1830cc2c3a5498a9e7cd7e43fed63cf84008efc42ae2355b1f5d831242c822334aae7c5634131a093ea2e7c20bc131a1556ace7c3234105d69cf8662959ac6c021d670fb38596c11b608bb0bdd920da9d9f7acf3b6b5db3e3e2a1e152d2759b3ec46e72d6a367cefc485157acf8b8a8d804780a08c91bdb8759aa59f16c90aa9876ec2fda3ac0ae67c2d7412a6089b2c8d82a6aa99f0a2f0ad69133ec8026d8ebc67d5b948e9e08890b8487e046aba162904dd856ec2cb6095b045d85cec170e6bc3066451d3e2aa608c91f7c822ec2f3a165b04e9826ece595434f860085d7419ea6b8b047a5353e1a2a0bcf0a97874bc3fce0b3704979a53e2c5e62372d7b9abdcd3161d5b2c4587cec157617870623874743e867c4ea327cb8b4168a684ead27c3004119229d10ec887e043b42160d05ba5f13e2e5e08731b4a9113a989f0c0104648a74411122b78a227d6e3ce09e2e2d3427d260c69021ff6b827daa3ced1e0c010aeb8bf5412ae08c9066499e3ca1461dd6b3c7d008c2b5a29570fe156e3e168a6a8f1df88555cfb1e0c2eb1c7c2ac413421f80bec7c29b4ab1e6d8f84299363e2e4608a3149d5563e11360a9b3f47875cc11e609710b38855cc2c163b0d1b38858c2fd1f089b14d4875cc2ae63670bb47c7fdc165e4c8eb347c2a8c9fed468f8b64875742ad23e34b547c5a2c3d16158b0eb9823cc3de60a1b0b7585e6c4dbd4c8f94fc854bca91f082f060085d742d9e162f2d7b9abdcc46e64010ead87cec15761787062382d1c2d8e1d273d07834542e2a08150fa28331498ee1d1d04e787b3ce456164d061782a8c16c616e3051793fdc3c86660f0eb98572c12564af12172874f42a7a3c2d0f1a83354155a319d0fc05983e19d6099b136f5e83e180208c90664939c4185e780f05679dfdc6c026bc30fc08f604111209cf0517856b44d59780f8bae85b0c2cf275f72b35823f414e63601066182d9c12b615a6a7fbdc0dc986d77f784a987d9cadca08db051785eec2b5a4837341b94b5c3d9e09cf0ec18260c5be63c3b04695d7de1802566b046482854122a36010eb382d9c2cb6095b067d857ec633a1f81066a821442eba3c2d1316854f42f7a1d38ad7bc5d9cb1ed6af7bd9b988dc6c021d670bb38596c3ab61f870e9396f5a99ef0b750fc38311c2cb61d5b0eb3963de6c0241d6b47bc25cc86ee5d76b87bc2d7446421f390f9e8946afeef77770fe157dde10020a811c9a82d82eeef0953243b896e2ceef1f5105a889282f6ef175d0e938799cebe2588b0b098fe543ca543778b6485fb42aa55d77a6bb9b5de10321ff6a6bbdb9dc180216c905c085e04176217b1061485bdc3bee1677049b876342d8a348d0fa45b9de102e17cf0bae8554cd0ee093d056985efc191e1d8d0b628ad7c2cce165b052d9b62cd8ef089d11af531de13f615fb0b2d8256c184e15bb05b39b1aad0ef152f23db521de16ba1fc304a188e52c0ef1d9b0bcd823cc3de61f730ac590edaef6f16c52b2b55ede3c6243b70b1851ede3d1e63b705078243c3b1a698b2c459fadac76f16c526db50ede10020ac90588824447a194db78ee79595cab6f1d8d0417596de10020ac90b75827ac11e61ef30f4585bcc3f9234c105405fade141e088f0bfb972dc121d76b7867585bac13d61d73047987bcc2e161e8b0b79973eaa56f1e310b1882c4412223b0cae5bdecdcf3ae1ff6a65bcb1943f9d74b7901e82e4aa96f08013b1b82a02896f175d0aa98298c10c62524a45bc5b243b76162726c5582de188e798aa05bc5b24721a798b0ead876ec2c4e1d5d0bce87e74e0d57b378ec69a62c83ae62370ead8311cb7ad6337860085d7483ae623734c58756c3f020c4705a385b1c15421d750faa82354185e164d0a9e876b4a18a0a2eaf1bc554c2ce60c7304e95d8de10021e490b249a3ec3c42233d0b455a8de3ab609db3eeb5c8de55de1652a91bcece43f1162378aad8e7a43ab61dbb0bb39f52a986f0953050d8786c3ae608f304cd82a6cd88568378fa292762906f0cc531155c0de1436161b0f0d8246c3ae61773047982bcc2d161dcb054d874ac95e21d92adebc30042eba0cf5047a8235419aa624b0a9e5f75e18021de10b40857829baf168b1dde875cc4b7965d785a2859b46a5179d7b6c5876342ab61d5b20eb5c75e15921f290a9485d3283af1dbb0b1385d9cd8d56ed784a98b7e43d5576d78bc6962acc62566d7ab3590baa8daf0ba9137c5eb5e168a0a0323395ab5e2aa64ad78bb38f872e5af528b060054b5e5c3a1fc2b16bc2e0c3e22080cbe6bc75cc3fd55cd785648266c2f361d730f798302c2b1668d6bc6bc5c942c5158d7aa558d442d1af16310f1887d446f4150d785d985ecc3f6608730bb282b9413ca1de505f28c7141336159b0ecd82e6c2f361d730bb9823cc15e61ef30ef98302c2e161d8b0fa58572c3d561d1b0fc58252c18561f1b0fb987b2c2dd6174b0ac587f3c179e6656bb2bc2064acaf37b528255995e3b9e0b2f0a9785f3c2e5e0b370b9b8205c2c5e1e8f04f69c45cfb2e74ab0aab83064f4d60ac5046285b143d9e09cf0ffb973ec10020ac90bd08a6043ab6155b06238749cac960c2f0ab883124184217f1054087f2418820c1d06545f65ef32e36710ffb820642d8a1f43066c9865c2d9d7997840082b242c621e31068885c447a196197840085e846ce21ff73da69645cb52e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f48ef00d5afc3f720879063c857943bca17cf0f47858bc2a5e737f25ff8773c18020b370b678573c165e0acf0fc8b60056002172f520097ffc2cb60a5b04dd8759c98d61f810ffb87b441962093b0bad8789cd65e0a2f054685f5418ea61ef5c006900610820ce10ffb9f9bd70031d1d0617760062d923601297787d9c13a28801846d85eec4d81b001d000833843fee0a8d36ad68006bffe165b052d82a34dffd5fff851d9dffadfff4c6b36ad87fdaefff0c01065887c843f02155b0ead876ec95d54bff8ee782cbcab3e52af1b00927fc11263fef059b8573c159e15890fc897d7c2dda746f0617527fe180216c90bae8554c166e172f0b678573c159e2d3b0fc88756c2d625f5f0b6d82dec3a4e0a3b0b1d8596c12b609bb0fdd827ec2c8e08e70f2385a9c2dea1f1d044e87474fa9609d30b14830bc14ca667f04e885a0410821f69375787fdc161215490ea4957f4d37e20f6b9bfc5e849cfe089304b982cbcbaff1dcf1ff782cdc159e3ef10fc8855ccbebe1d730b76823b43e560c2f051782a342faa0bb5052a9df6a9cff0b2f275f919fc2d9d667fb0cf97afa8cff0c010b6485d742aa60b370ee782b3cab3e377b169d87e443ab616b12faf85b6c16f61d27051d858ec2cb6095b04dd87eec13f6164704738791c2d4e16f50f8e822743a3a7d4b04e9858a4185e0a6505d4827443ed21df12f5f85a04108249bf0ffb82c242a921d492afe8de5cd37f08c33377526fe7de20c610ab989c043ae616713c4557afeb73e2aad05f653afe2d9e1dcf109355afe2c5e46beb35fd74fc8abd46bf8ae7912faf57f0a530bac961aad57f175d39d58204cced608fd38b850afe2eba179d040987cb42ca60afd38b8552fe3e2a473f1b00512febfbe0bb30b8a87c5412e60a730f399b4fc2f426f3f2e9f85d7ade7f1e8f2b9f85f3c8e7d573fa19f974fc3bfd473f8b648759c3ece28f90b2d8236c147617bb23b750cfe6c0217ff2e9fc2a34afbd6d3f8aa99a8fc2a6e15b70bdb833dc13ee0bf704e98759c2ece1f670b2d8756c11b60a3b045d8556c2f76463f2635968fa8c7f28f93403968fe813e1e36b51fdc8fc8abe175eb91fc5f3c3d1e643f2e1f9b57c2e5d5c3f8aa9931ac2ab60b2f0a978ff12c87f783f22af877faf07f0a8d3710968bc18ea1fd50fa197ec43dde17ff109357f7ebbbe17a13eef8773ccfbd57dfb9ef9cb82cfbf17cf2def51f7ea28a1d83212856f7e2a5e1e8f059794f7ae7bf08733b1754f7ec46e56171cad99752fbbf485f38af5777ee6be0b373a6f8773ce5be17cf0f47958bc3e863cd50a979d57c5c8e298129af8756c3aba155b0f3387c74f5be17ff0b6290b7af5bf15531cad8274c2f3a08eeb96fc77b419da709eb16fd31ac845142df95af85ffaf9bf16670b2d8296c98d66c76ba6fc2d74debe31c504cd8766c3ae608f30f9587dcc2dd60a8d206fc31d4e8b66b90afafce3e42d616f5f85469b884b9b61ff6abafc200416ba0a8d37109dbbcc6b665eb063a5cd7e10e64d5ea9afc309c3c4e165b0bad824ecd33d6d5fa04f87fda9abf1d1d32af5d57e98d60b2f311b5957ef93e455f85469e57eb45e505f2fd85a57e17ee1ded0f1b5c57e7faa7c5f38c19d97a82bf0953042987e4cd116172325695d97e2e5e762f05469cb828cbf15730b79875cc3de6089b04f587e4c10a6306312c45f17e181e7a8705af87bb419da1d7304398767c173e0ceb18ed9a22a90bf15890ae797e7aa0bf0b5d0fae87f54c30e0c74afcfc5a3c67121fe70e979ec7cdd3e1fcea3cfc3234788e6d8eadcfc30042d921553052d826ec3f761d6730cf87e042c5209d305448d282ab3f1ec704e38596c3ab61e3b34cfc2ac42d621d910bc89867e180236d70b645fa7e1516228d34455ba7e993e0c610f3096a7cde3e08013ef782a02b53f0801064082fdc9e965c9f0abb85db4f93f762f0f3b5727e151a5a2f2b095327e1002789f064082fdc9e96409ebc4fdbc7cc13e509f0bb69c27eac5e0b7ea84fd5c7c3cfd609f84399027e151a5a2f2ab557c7e3dea676eb78fc58fc10e60a8d3d6b55c7e915e5d2f0b9751c7e3d3626b0bd8fc5bb411da0b3705e798fbcf5dd531f86208290418921ff10fe48307441894d1f840082b24184208210b10831242ce21fc904ce859a43c5a1da50aa182f8afc3f0a093b0f5787e17ca3bf119929f3baec3f080105649907c638a7cef050d8786c3ae608f30b458222c189209710b38855c45a6a1fc9051096bc2c83f080105648266c2b361d9b0bcd875cc2ee608f30f7985c2c18561ecb0ac58312412e216710ab88b4d43f92157905108c832e7df082f0f469df9ac7df1fcf1f789f7be2ae61f730b79875cc11e61ef3050d917be3b3609eb054689b7ad3df0ac5046287b3cce1609ceb0f7c7cac15561d73057985a2c191646cebb77c2a34dc427caeb377c9cc44ff2153cbd77c7f3ce5de0a2f054690cbae5df562f043f54bbe3e2a360136fd832c2f9df0c8d3f55573be14361e1b0eb9823cc2d16088b2367513be191a7a52bc77c7b4450060ab0b477c27b4f51548ef8681875d2e1df097114d49b63ac1df1ddd2077c33ac2dd61d73047985c2c3d1624a8abb7c5e441161676f8f469205a8edf0ab10b5885b445c116b6f8bae879242c9215710b38877c467aa3b9532358273c145e1e13047696bdc3ab60b470b638799ce2e2164d172782bf42ca57e6fb937879242c9215710b388cf543d9e3b95323585494145e08ed2e355c9be1002170b0645875cc15e6157305559f2bc1501746f84008300416ba175d0f4782cbc159e16cf0fc88b4ec2d621d5b0b1d8556c2db60b3b0e938256c72b60afb0476828bc74aa54af2f5782a043f820c09051a87e042c920c8b057982aac10ea1795052a877743cfa153d0bcc87e0c2f821d39044e8dcc2bd5f0a8d144a5babe151a5e5b2557875cc2ae6168b3bc394dec68e20c74a557c5c2c3e56515aa957c759c6ef6165b1c5d5f2be151a0835063a5b2be100217d90aa087762a95f15730fb9875cc11e6170b0f4591b3a915f) (ReplayFast.packedGroup 6 0x1525303b82b3bcac3fe613b5ba268522c2082f2b8daa5843c921e712a5b6a5862e16088b0eb9823cc2d16160b3ccb64587700215710f248222c11e67000ff30c7b3d94c215250e9282b3c6a22eba10ead87f0c3a4e1e6705c1820bd34c21fcf330090e04ce96094d35b766986ebe2588b77d08794b94c30c010baea1184105e64170fe7899d4721a0c9505329635c3ab615870e938799cc95675f12c458794c2cc61e630a9e857f43aea0ac10eea61186113a2abcfc30c598c18c66baaec30f8e856742f9a134c596bdc3ab609db0f3385f3c2d9e7dd70b3c9622cebe20acf0f2985a35df419fa18ec1994e3df43175d75d0aee843d9e7b770b318798c2a7a0c2f0f3e8284c915e5b6b11aa6ee86ed6e89a118e29fddbd7430a1b0a8d875cc3de6090b295b6ce862d1a08d11098858c3c743f1a16ed068e861802175d0aca8765416ea08deeed0fe684b5ee1d5b062385f3cf31616cf0fe7859e42b1a2015056782c44b2d61e30fcd0c5b3c8b9e082f0b3c82b3c17061f113ff362686d85e099af8d0cfcc42f9e61ab2d7bb86868b9e082f1f50884c4c22dfea18be8b99043d1e9ea1859bbba863a5e17cf515073a862d921ee105ba8b5143f0e084706238291c1a2a09790b2d8256c3ab6175b04dd8759c3bb61e3b0b1385aec3aba0cc90f548cf134543fdc10522834542c2a1fcf0bc6aaf04125e15cf6c50732861802155312cb9e3bc3aba1f81058e85b5459f209d31e1685e742e69d8a1fb9094f3c9be21d5b0aad8311d66822fef505087fdc3e8a09ced050c7fdc198a082f0f67bc4845be608e50ff682d0ce90dcf218ac183094fa71f721ca9085e84e5ae155b1801988dc3ab60a2f04179bf3cb9de1fed3e77831e42bca08e51d2aa8c842e5e6a2f13468da8b46430ac534f787b3c3e1615710bb98592c3b960a6b3c7d877e4159a09550aaa826632a434df10ead8556c2b0e0c470e938799d668286210417ab8842e5e81217890df3bc191a3c47050d8fb7c10a61d735820604866d4659cf237c9733c10a59e21935685b8cb615ae2184629622cac9609cf21a7830bc145e7cef2f0f9f87cb9dd8621843c831e42bcad8210b9785b3c118a0ac534779622cac96259704e787b3c17aa0cf521a7830bc3aba179505179a7bc2ae21fed0b4e828242e161f0b0eb985dcc3cd60a6b0f1682b3416c65a8aec10c30046ab6171977e087e043f82dfc135178da8c4d1a175d0b67828bcf1de434f049a97553bf8308010b208b4d3df83175d0aa985b0c2d9e0acf169e856442c76095b057d85a9c3a721e331316821f418859bc18eaebaf06163a2384d5e0c24bc2b9ea3c126f88756c2ab60c4759a0a5703478357cf311ba570307830a09320f7f707fc82b5c10fdc821e43f9e178d0b678ba5d9d8272d6dae0e97057d81d5c18f7ab97032b83082f72e0c3234a1ada5c1f4e0b17063cf265d4c2e0c7f3c721a798b6ce0c756cb5ee082ef4e0de85c3f9da9c18b64923c4ece608bb0b2d826ec3f7616290632827443f3ae040ff60c760ca8e1bec1d76087f3bbd8308010f20831041419aec18bc6a5b039d83155b0ead9635c6a220a651b6e65b07f18272d7052d8796c2ab662371cf48c00c2cb6095b0ead8321c104e544b19c4a0b042e5e0c2f0417821cc8f3d82c185648254c138a0bc505af8267c173e087306468f11c10a61f93067188d5c155e398d2ebd8d443f18315cf5ba06e3062eba1d5d065687cb4184e0a270f4485a2415fa1e750b2d8256c680a153d0b238791c4861bf41aa258756c2ab641caf7a0d88dcb5ee1d5b055d8311ced9db7418b97824bc10e6db41042982a6c11e61e1b3e77a6d03b683fd414da0c20bcc46e5af70ead8311cac2eb341860097d7c113a160d0ec88e744c71e0b74fea0f45043fee0c8d32009f3bcbc3e1f93050d8246c3ae60af30e959585c16ba6d0b6ca085f94437a7780eca0c5f14737a0c953d568238c139e17a50ba185b3ba283479f237c830bcdf9e1ecf0f789d41bfc838e410fe785cbc168a1ff729e7b3906ac2e566ac720c7f3c2f1a56173d35759062ad20b2d04c4799063e6a1d2f542071906171a5af6c320c5d743c2675cb05298594c15fa6425055682de43cc6164cd920c2a843f01d2418aa9826ec2b7617bb0b2d8256c11b60c87067387d9c192a6abf12ee73106171a62371cad7d1063c267abf3ae57510611860ab33ca5791062d921e3b0edd85a1cbe56162904e883194e1661f30d420c24bde081c8418eec9b2bc2b31f041cbc093aa360830ae304718986b20836d8f3970781062e121f68d020c28ec1276165b0bad8759c3d0e9f81af1b83253df030a8d3710aee039f0316c90aad8d9343ab60829192e65e061832f381044682e343fce77e704176ee0610020b5d063a829d4aebe1fd50ba0983bbe703cd810ff39cfbba70316c90ac4877b4f69a50611e028ce049a161d5b04b48556c8d161628e6c0c7bd582020a450b7287f9c2e6e1dcf0a9782cbd5d021f1504b9829cc3ce617cf060085b242aa6162f04e985d9c3ab6155b7f4083044142252eeff40fba053d024740ef40c2d143fed9e818f47931abdd031e8f239f6ba062c5e9c810ac48205dc50208930ea285f3dd5021e8f654096bdc3ab61ecf4d40cd2049305ea818f479d57d95030ced588082a34166e15cf2b0b94ec3c5031e8f0b97877b4c46e17cf26359585cda959c818ffb82d74168a1e450aa2bbc0412f22e4d1e6a82cdc3d1e15cf0be78273c2e5e08176c8082a3411da48b7371089a543ab6635b3d269d72bc10316c906138789c2cb6175b04dd824ed3e03576f0b147bc07860208172d7b8756c168e16c70f3385f3c2e5e1e8f0b6485d74139e1ecf72808784ceb960a530b298798c15fa164d172790afc2d124e2b136070c06102e950105af82fdc151a6e213b10958bcaebe0a7505bf859542eda1e7eca80c23b5ca0315cf0517b6404ac5e1ed90bd0975fbb2030b370ae7828bc159e0a8d2b1791f7c7de1b1018bd08573cac5e0a2ef080c30042d423a90e080c7f9c102e17376f006f8062d8a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc931840082b242e2208a90518b7b0410425f76d098c2b25bc62692cc098c2b2562a25e176f18dd654144a3624f718c2e0c17b1ae318aab82005c46208610b3082cdc1502e6318ab987dcc2de61d73047987bcc14361d9b04f5aa8c62b9e26dee518c3454198a2fef0ae787b3c10e643d4f118c2cdc2b9e8bd105f28c71413361d9b0eb9823cc3ee6d7d0e618ca2c5d3a217a119c48555dcfa20a450f7282794166eb03164186e0c61816090b0eb987bcc2a36660ee418c573de2a2f031ddc8a674360630b5d67c8b5f443ae60ceb04cd8573cb2d6abd16ee8832ac11e61e1b0fe185cbcdda256910eee75f4618161f2b6ee879f46166e15cf76e8aef442d8adbd0dde8eaf45b7a3ed5178a8988dd1521abd1ab2b87f3d17a3596b67c8a4f4453f2bdd0c9e8c5a2c3d161d73047987cac2dd6d450dee8db885bba30a7550a8831d3dba30be518e28266c3b36179b0eb9823cc3de60c0b0f9587dcc2b1695113ccbbc54533a3623704177a747eda20a45068a85b14198a092f0aaba874410e62feed0e8c2cdc2e5e1ecf0ae7ab5449bae7af914fc87f3c5d5a5ccf2a477db47a1a215cf7d6875b4612561d2b0eb982bcc19d6091b34357eb4731a2092f059bb2b443dae766b672072b4799a2dcd10f7a9435cb99eb4d10fe7afd042e5e6d8f06177f3469a161fe5155e77346105e1fcf26a79d9acacd5ccd184f287d95a9a2b4d1a82587f3ba9a3601b0fe7b6344105e1f4358a89a4b4494e7ceeec68c7bd4d29d98d199c4bfd44166edf510aab9f1edb3829150e868c5b2414b63e351cf48596c2ad25ae4ffa8c2cddbaa2df51abe58555cf8f6082f63a88c2842cc21f730b798a07411e61ef322f771d46b5ee1d5b05a385b1c3cce164d0617820042aa6562f3b779b884145e0a75215f95b942caa09d305408574ca289dd51b00db3545daa3172f56a8c21ccf881cd519e6a858dc5d5a087348209e57b2aa31e251e58795463b4a159d0b34715461802175d0b61856543b2a17dd041e923bc11bdc951858487e941709f151b6c587f3b62a30acf0b3c85b3b22a3172f4d408b8b342a308010f18ae4442c61fe51f528829143a5e28b13a11ad9435ca309532578bd9431ca37b371d127d94613c608d2db28cce242b9e0b3743288555b4ca37b370ec6b69430ca31ff704f4a694374a37b376d28da62cb1159a51c628ada43d4a3e2910446ad144166e33890ae7874bdc4a19251902382d73c4a31557053ca31443fed825185648254c2fca16a50f5287f2411a6161d28016314694423670fa28d2d4c1001b4519458a5143a8a340df05ae6514610020ac94828826c42b620bc9047b87bdc3c6e4f4b3fa5821dcee961d8d0445975ac14ed905199c4874bd87221ee504f2abe4412ae0c0f25109b8858b21af918ae7a9e439f2315730b79875cc3de61f2b050d827acaa09a7918aaba6c457722fb91aadb87f3b772309532b8db8e443ae60c0b050d9e65c3f86158b3c958560c7a11e3918b458266d0ec1c39185aebd64411ae09573710b36442de6435b24ad73646e956745b77c07d647c3220c0f25109b8858b22a591b5478a7e38b23095354c88783c3b1a090f2e6baed858321a99185ae96aece8b60c750f1887f5464620c0af0c8c27a42b9eb690e0c8c20043c621631068882d4415019e918f0d8546c11e61ef304458242d3521b6918564b6d843ae6168b33078546c5e321ef30fe48242c51499a918b24bf2443c91aa918b4f9105c133d8a918b97820bc2b9e0873232fb6443c5231e8f0ae7b924385231d270f339d12bf92308010f18858c412823b38f648c30042eba16130f09854f414fa1d75055085cd3c9230b377c48692462b1a7286e248c2d15c9c20c48fc48fd4442dca1ee5704887fdbd12316870b13875742d9215532c6b8d4442b6632dcf048c2d143c8a15455988874bc2f9e15570b97824bc2d929b110f6787f3c139e7b770ead96bdd5ec2e1a17cd085b3c6a221da9653066c462b1a596b100a8d304aebd8b118ead8799d3a21b3118bd08555c6ce2096119c4874bc2f9e172f4688826350b819d118f298594c2cc60c63119263446ae3685c0fa88c74bc125e89110ffb654461002158d30dd878c414ea0c755c88c7504d0f5d91184c69cfec9bae2aa56488ca7e4f32d8911ed0885e842aae0a7904b08d9c43ee608f30ecd8c7148cbeb61151d08311c3ab65af757b095c6c15bdb6118b9787f3cc16e1d5b2d7babd84ae36082efd08c21ccb99e6d8eed08ca2c41802095377b0a27841082e7e10b6b858dc10e61f43232f9c3bdc9c20b570aeb9512c3ab6155b048387e056822b8111df86d04612a66a2f0f24859242eae0c710ef8a80457023168b0f458562c3ae608f30f798226c2dd6179b042987e4c60c62688d008c2b242d926e7b0fe48775c175217f10fab85e9416b20c4506898f354708a4eab0b1479f8613d2bbe10b9771f8615921fc90b468d30377c308010564821cc3e86e4e13517879242c920b4104a0831c593c21d730b458752c19d61fc9066c87ea410620a0b0b058782c2ee608f305798232c2c560b1b054d874ac10a61f931bad8c18c124a251b1a64727862d1adb60c4f0c555c13d2e1e138c1ace85adc1e1e18400833ac2dd609eb2077875cc11e61ef3060585c2c3d1616f30b24a1b841501d6e18400a53841502dae1727085cbb0dc30ac905f8a3d843f91dae18f248592417e208090b979a8bdd1c2c2e10eb98302c1a168f610bb870b86159209530b45878ac3f921d2947b08582c3c1608f3057982a6c3a56243cca70d197c2e5de4e18b8582a2c76b61d730f7987a6c10a62d5b130d7a38616bab0e105458ed6c3de6471ed870c2b2416ba1e490b24859c417e21fc90b45875cc11363fa9111d7bd879ec21556d7b0d6bdc7449cf6184f4b9d831ec308010564854a418e23b39041879d87b0c217cf59d0b0d830ec309533ccbaed869ad62aa4edb0c200415920c0b0b85878c42c621e490b24854a412821e210fd48928386c316cf0b46b9584638a099b44d0875cc3d9e0c0b6530878c42c62) (ReplayFast.packedGroup 6 0x16270bb39acbb7a9348f13b397752614dafa10cea4c30042d921da10fc0827042d62093b0bad8789dac821d5cd2a4c5b2414b6155b0b2d8756c14761dbb0558aadc42d61c949852d896848d1df1498b648559ca672235ec8a4c30042d9216a10684a7c0302930c010b648296c13764e4acf24c33143d9e40f90ac1830957911f64992fc88a1b6c93175d0b61bc9c32c93b83163d879927bb62571b1850719262f3217c0c324c30042ab60abb2efd82324199215bb0bdd85bc412b608db0fc0857ec3ecebc48d124c25cd09e2f8f128ea7f126ad960cc8de24d6bf46339dc498b64876ec2d0e0bc73df6858a31893155b0f9d82aec119278831d8e8be542cb609890aed828ec3da298498f2887cc3d0931553172394d7c3aba1f1d11c26c1262f4af440e824c748c62c190498bae8798c2a4a31610bde9b4abff131f356944874bc125e15cf0fffa36242fa20a79178885cbd4ca20b3722e7820bcae36f90972d88a7e46ce22fef0ffba4824f9de4bd50fa18286c16da1d6d0b67875cc129a17cd0ea5bd62419b21d5b509898dec159d8d899788a3a23eb130c010bae8556c157615870bc38311c3a4ec2913af8833241192588b68c487e043b421f75053e87753a3130c010bae85a043b821f750afe85cd3fd13153b045d920dc199264890af86ba262aee1dad0f3b63a26e956172f3bdb87fddb5121d5b0edd8589c2ece6fcf3597aca23b513155b06238749cb116564b21a7bca26185eb2898ed6828bba5130893744487ee410f20c79053c98b95b911bc898f9189c73b91316c90aa98a2c42d9e0acf12cb929ad9f023601169e87574147628030b2d830bc137615ad170d828bbd113fa097844832342d1ad608f844ff8243dea15cf0e9782cdc125e5ccf7c84abc2572121ff71df8a9824ac2daf09f18487eb414da3bf10517830bc6006ab091b008759c3ece165b046d828ec2f76a60959386ac26df9e1d5b0bc38311d4c12155742f899753c6131ff75284959ac3e8a0cc504e787b3d5a12094d76f86b426185e61cb047182b8c9486081d0612955ccf9dda509c278be3c4a99e0c2efc84e16c412a5b9098b6487c541a2ad0d15fa0830bca99e56e55cf891d3c3f0e08890b848596c6aba22c0ff04c573c3a5e0b370497ad8243feed6090fa19aa3c991db609f304b5826105eddf10aab7982613d2a609dc18928846ce2c7b0fd04c22342f1a1d8d4ff8ab0242b9e082f0497874bc166e56174904df3bc3e860a1b0b0d875cc2ee6168b0ea58232c53f28130d604c254c3a5e082f4a0487d4c11eea408ca04c2cdc2b9ec408d204c24bd8813b4f12e67a60242aae36716ed866026e9567cef050d875cc2d1629f9500487fdc3e8a0cc57ff868027cf6236712b3587fdbffe31ecf04e799a3ddbe19ff18b8a87c546c021d670bb387d9c2cb61d5b046d822ec2ab617bb04978573c3a5e082f5a789733c166e7cef3a55b9ec46ce21ff734e79a0dcbbf656e52a679408ddbe21feeeef8d52fc3a3a99f0f6f8c254c3ffe4bd53e77825b4143616e30eb98764c13361f2316ce617c63cf24a6b66506e7c6180278cf0b64667c61802175d2d7b9abdcc46e698b0ead85b6c16760c4705a385b1d6682164d0f0a834543cf2ef413585a6bc42a7a3c2d067e82bf419aa0aad0fc085a843e3a089d0b068b04411619af1860085d742aa61dbd05de85ef416ea09350fc0876442f821f1d044e8b04413e208b136958bb143f3ab8c10eae8344c66f1b4f18ab985bcc3ae61ef3050d827ad24a184f18b8a90cabf1e317151b008759c2ece1f670b2d8756c11b66fe6f878f21c4176617150f8a8d80412e61d670bb387d9c2cb61d5b046d828ec11761f870f938556c2f769371044685a3576e1a77184009c3bc1502e1e174706edc7d6e216d77320b1543d6e31e8f65b86adc6155234cee5b8ecdc42aaee6412be76cdc62aaed371a39f9673b26e31d2f059ba35c346e30b4504f49975deae2d7d1179487f0c3ae66187067596d031ae3092f6ab87d5c6168a36714f48755c752e20879053c85f3d72e21fcf54208a2c372e31f350f47b49c4e5ae28b0d4b8e89c42b9e91710b6bb9904bd56c550c8b8c7a3dbce28171396b8555b02e3be7154208555b7ce357cf0f6b779c70ce215892b72920dcbbf6d6717320b19c5a8e1d6718b1b85d5c2bae1d452a67719c62f1a4ecec338c7fdc2e5e0b45232fac9c47de2434b36c8981c4aae1f271847e8330b64e31f436938dd2ac2aae3a9d0b67689c62b9ee7b10bd085f3d18a21e8f0ffb95b9493b25dfb0b97830bc930654ceea38c793c3c1e16bf2b7292764906e5dfb0a8f82fbc2a7e16452a676a1c6944230a0e438ffa85fca215890e979d08c2f9e1e8f4038681c63b1a4cf6e038c259504a18071e618824bc5162ae31059bb26c5af61afb186758d3d43ae60b511e9e6dec62cb615daebd8c573c2aaee7b1dc18a96458f63080105ae858c416a21f5132dbb0ec43ae60a1b136f8550c2f361ddd0f7990d6c2b16bdb0e1d8c20042ae6168b5ed8f1f841501ddb1ab8db96c417ca31c504cd85e6c3ae61ef306058562cf32de5b184a9aee4453f285b18b458562cf2561d730f798286c2f36351ee4d8c5e842b9e81b165188bfbc3f9e08730ec69733c105d81b18aababac5f721beb18eb9b7ac6149615cb18767bac6baee172ed758d5c6dab820801056485b24f9de6b6b050d8586c3c36091b0a8d875cc2ee608f3057987bcc2d16178b0ea5833ac2e36099b0465826ac10b61d2b04858a7e43e868131300d9ed3411261fcf0b67becc43ecaaf310fe482ea43ea216290518826ec2b761dbb0bdd831042cb6095b0ead8236cbeee08bb0b9d8749d852275f10fb387f0411926fab3f85826235e63080105648254c3d921711051882084beee0a413b79858745b39fb318aa18200416ba1ddd0e9e87a0d6a6217e5619885c44146208212fbb87904cc2dc33185648254cab961fc9046985a942ba677c704e7830bc464a4d4ada98c2b242f8a09653fe58273d92621fc90fa882d0c845616692615826743bc5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e6d050982cd41159ff19d764ab3237e333c8d061777c6619d616eb0eb9823cc18161e8b14fcaeb236e3356e527d29ecaca0d5e71984a687f9c3b9e152f76b4be3c56dd2811905fe8280c18061ffd0eda85ad45fdea9194e74874bc2d1e0b370497af52411920cc9265b828bc3be20cf10b7882bac3dd681490bb982bcc2cb6096b04358599c189a165305b1858b352330b5d05ff857fc17ee08cf6eb4877742c6e09eb12208c2830233ee190497874bc2d1edd6943747b866112616c52be59521c125e168f787882ad4136a1d2f437485f44171a0b3705ae8573c105eb0e90517a806413ca1f653f558286c2c361d730bb9833ac1336085b4a0c9e52cf4e21e7d0f67877743d0640f90f5189c732833175d04a985b0c168608d30ae9b2064139e16450f6787bc5fdd1c81986098584c464a44b72d2285bc42baafc48d00cc2005c3d208c90664877c410e20cf10b78a05242cb616674af485d9415ca0be518e28266c2b361d9b0bcd875cc2ee608f30f79877cc3b160c2b04b587eac2b160c4d3ebc82d8c125a099d176087fb4163a1dcd06549471418825a450ab08304de8a209cecaf4dfaac1436161b0eb985dcc2f561e6b04d58313481f215833ebc82d8c125a41a50b0e834343fe9e1e9865d8256c118e561752747fba63cc60cc92b6585aed39d20bbd0bad833f4194e0b02db74c5a3d26d208930b6295f2d15d2bae8c374c24bc2b9efd68dd74c24bc2b9e1d2f059b8555dd7922862c574c2e35a9d20bfd4e748232419920cf10b78a05242cb616670ee68794b39d308bb0f5d8596c11b615270eb38559c80d5d4e9f8788ce243a5ec4e8d274ded35c1d1c4e98ae7ac3a416ba0a2f041785f54dc421fb5042a9901c638a7f86d874c7ffc2f9a4bd50ab6783a62d9208bb065d87aec2cb6095b046d826ec3a8e15270eb38239c3bb615670b14879347a3a5f6d4db485bc50292619f1feea612336d3175d0aa9adf24955a153d04e987f8c14ba20a4c9b4c24bdbad222b10ae7874bdfad30b3756648555bbad322b10e97bd323dad3826950b4ad5a445621d1d42b46d5a698d6b6690f2d8556c6006179d5534615a62d1e092f0417874bc2b9e0b3770b46a5a618020abb0fa4822841912e629066089803c2d3e6490aab685a612e616c50e8e8554d8cd2b66967348f8742d8686a8e734c5b242aa61f9d6b146d9a62aa64c6b0aad8756c95ada669cfa48274b8cd308130bceb49a498d61e5b0aad8c00d54d3095b0ead874c410f62ca15cd4749a7b95216c70f33a89a6857e1ecd0529609a62d1ed4690b8a85b143a3a93a9483488ac5e1e2f4c94964b68a3a8d3c869052f8257df0d20b5f4964aa8a3f0d316c90aa985b0c12e61d1d5114a36a390d3092f51d4a41a412e61d1d5034641a617feb2c95514681a62d9215530b61a36a57f534c6b067085d8414b61e5b0aad82d6c3eb6165b04ad8756c2eb608db045d87d1c2cce087b0673876ec2ece544b0ba382c9c3a6217310f26ac0a3275315ff6964aa8a34753bda904b9829cc3ce6ddc8ded4c5b242aa616c30e8ea88a5b4528da9f054b7aa5ec520cd35cd48756d33520cf10b14b12a41375b9a98b64876ec4df199a9860087cec15760b4706638799c3e921e4d0450b74a56f92e6291192821941582ad28ef54c30042d9215530b61a0aa4129208a104b4b98a41582faa9058e8274d0d53c4a90eb37eaa62d86c4a90bae8751c2a4e1d67047387935da521d5b06638799cbd96b7c933d58c29305539ca95f0082aedb9531d5b7694672a6180216c30b7887bc5cc520ca10f90b62a42cca1f690fddb12a62cb609470613821343ab9d8a9b56b8756c3ff6090705338799c16f2c9510ee6a42a6a38a211ef054c30042d92fb290bb4855a5da521d5b055d87fec120e0a670f3387d242de21ef1731482de419420b850ee68d57bf653175d0aa9b94a42b6616b376948756c3e760abb0f339c5c42ca60a530b7e8798c70fadd290ee687d23ba530c01045082623da5316c3333d6b4a62eba1f3b0f3397b2ce2e209893c358594bca530c010aa9bf8a54252be010450b98a58c52086304e982d9c3ece095b046d85cec2f7683c904c4684a615761d5b052e9512bfc5316c9067885bc43de2162904dd8596c2a7668aafb14c5b242aa6d6298b8e982ac2c51e629860094cbc13c1c629860082b04bd961d5b356b768a7945209bf50e487efb54530a037878728a724520a033bf3a2b25d792eac8c914c2fddd7921636d114d31ac19c21761052d8796c2ab60b5b0fad8596c12b61d5b0bad8236c11761f470b33821ec19ce1dbb0bb39512c2e8e0b270e9885cc43c9ab0291158bd323605316c90bae8554dcf9209495be4854f4a38a83c9058e99eacb98a09d3052e8594c12d23b90dbe4c5d7414c653d505e679f262d92be010678858a4163a0a5d205c87f943ed1ebc9f3248b19419d616eb04f5875cc11e61ef3060587a2c2de6fdc8c1e4ebd242d91fdc99850b24437b939781041b777274b92f8f10f62856dc2cbe155f0bcf85d7c14060bad5664a17234b9317a10ee7be7230b939781066b7e7262aa609d30bb38756c2ab64c6b1738bc3c52592eac94564acb25a592e7b0d0e4c280c175af0f0c0e4c554df1e209d30bb38756c2ab6f150d764cb1959d930ceb0b75827ac3ae608f30f798302c3d1616f314fc8c285759316313e5aa6b2616a265b6f564c82b42c6daac9851782eb42e5d8ac98abb82eb417edb2c9bf3982ffba5936e730aff64b2616be0bad05cf68b27f992169f73d887b5bf99315cf6e646f326dee216c8ee64c555d39930b377664c563559936a8f14fcaa1c52c91f4c98b648554c2fa2e64167a4854bc2e5e1ff70f4782eb410da4c6b0517830bc3cb6155b18018256c3ab61d31043d876ec2ece9f4904e985e74594226f8cfa4c554c19a66ad6d7a4c2c244df1cf498f47854bc2e5e1ff70ae7821cc175a0a8d0517aed258b8266d6dda4c34555692082f05c6ba12356937cef0b0d85dcc10b69e48d9a4c254c16ca1ea523e78234b4693166d542070d263b76) (ReplayFast.packedGroup 6 0x9d30eb387d9c2cb608db051d85eec3e6209d124d5858a309f31ecd215f7e3e61802175d0e9882cc511f20cc10bde8316311f3175d6bbc82f74a38a16fd047e9eaad3ef26abf053285b9c7dda0bb8cfbcc554c2d8609d30eb3b6de42cb60aa7062175de62eba15530a9e9c5c44d42081371bc8f875b6f31d6705b38596c12b60cfb0afd8569c3a72b6490ff282ee3c6f30c01065087d6386f3175d05fe8b194e75616530f29830bc14260c6d0a9e9dadc2cc61eceeabcc5d7548f20bfd39d58594c3ca60a1304098784c2a7a1fa30b3182f3c3a5e092f060085b254cf20bb10bd88579c3b6e0c7704bb87adc156ebe01163285914126e09eb0636855c52cf31ef33655903bb4cf3164d0fe78b19419d616eb04f5875cc11e61ef3060587a2c2de615cf513c87f9c7de28278d13cc7f9d18f282798ee787fdd6e32853926358555da172fdc90417631e62b123bf1061791c2c3d9e0c6d3b5b691e63fcecdb90bd087f3c179e092f0e9785cdd10f2e6311f78621e610020c010ae7bf5a43b9e1ff705c6b02e5ce320cc90464820bc139e0c2f0ef882224cb12608b0fc0826ec10820af10fb8857042d82165b054087b3c19f60a210b229f5e42eba0b630509854f4f87a26a1445c82b3c3f8aedb935b597f543d4af450f6dcc5d94f34a31c4e6dcc5cdc179e092f0e9787f3c2b9efd690ee7be6e5fd72fea0fcdcc20041802fd690ffb82e3498d6e7190464820bc185e088937109822c3f2a1f812a9587ed3fd730c6d437482e34105e0c2f37109822d1d73080105aeb8ae4638a099b0ecd875cc11e61eab0af585badf1720a81062a87ed43faa1ddd0e9e8c5843a46090d2edd78ae610027cef050d8586c3ae617730675877adf1720a81062a87ed4b08e1d3d0f418c5843a461e63625cc26f415321ecefc5cc2d74106a74d30fda662e63e4a242d064a96a143e6188b984bc874e3e17315532b728274ba17316c90aa98274d10021f66e05cc32250c8180b9e1a4a85a56e720c890ead87fec120e0b470b638799d0c81b7398aa9b0d2460061d5b059d82aec3ff60a0705a385b1c3a4e1fa70f3385de42c9a42bf429cab4e47ebac33938628309b867316c90eae832743d521f4954b485cb4aba9ad398b648554d7c72162928358274c1376165b0613854cd52718539860087e742e12be010456823056481a939860085d742aa61d5d05198c58414a617bd0b96820157c0208c10af86f8e62d921d670fb38596c11b60c270bdd8f5e3ec73158d738c93d93ac731f350ff382f3c3fee0c01040ca88e42f421ee1047085b84102e15cf04978555c3a5e17370fc0be0e5e061a2398e978205c2e6efc39e868824bd287217d10ae78b8b48c9e69cf0ead87c555ec2d4d0ca1cc555dfc822e2d0f8a9a73b0873d28978787e0e6db161ee1701c760e63d220830cc1cc549c3a4e0b270b2d8756c11b60a3b0edd87d6c7539e03990a4abd8340730c1918019cb5b0073080104f49f42cdb561e48cfecceb05dfb309bb0edd85eec2cb61d5b046d8599c3a4e1f67283569f662ad61d6b0eb9823cc2ae6160b60c866f6717b2c348f5eccc00d869272d745ecc756c188e1d272c4590d3b27b3544b0ead8556c188e1d27396b9592b7bb3ff897878777662ae616f30eb987bcc113609eb34457d7661406a348daecc21cc1406cf912f8fa8dc34bb308010aa0826630bb3080104908f7d373b31d2f6d6c767662eba179d0409876cc1186274106297c767162281d8d8ecc200415921fc90f4887ea4128251cac0ecd4b3cb5edfed9fd6cbaf25e2b2c95905fe8594c2cce1e670b2d8756c1376177b04fd8269c11ce1687616c7eb67f72209616d6ce99654c119ad98ff687f3c19ea17950fa1ac54417061f115e6c82834a3d63670e16cffd6579b28d59726c6f36616ba1f110f18825f418161ddd0eb987cf43a9638650fa183363c9b31dcf0a97858bc159e3ac1706c8302c3ae6168b0fa185b3d61b21e29686c6c36716b216c8e86cc5b2506b22ec0f06cc78c42c621711068899ddbfeb316c91b38855cc3ee61d7304798302c3e961feb0f4582d2ddab28d590ee7854bc2c5e0acf1d6087d0c2d9e935934a2878a516b316293ebd831944ebe7d2ac9acc2b242d9217110fe4a0d66175216290b92832553ab30a6527657b56616ba1f117f4cb76631ab31f4358a87d567e2b231fb64ac755662eca0ae504f28c7146bea1d9b0bcd823cc3de61f730ac58d9c4af6dc959ab8d8d9c57721f159867585bac13d61d73047987bcc18161e8b0b79b99637cb31765057282794638a35f50ecd85e6c11e61ef30fb98562dccb336713ccb6996658cac65984f589105be31fa598fa58232c3ae617730ab98282c6ce252b6c52cc2e0c3e22b259ce2cb91643ae60ceb04cd8c7ec554acd997d4cb7a65c9319c598fb2b91643ae61d4b06758c7ecd25a75950f9c83363c8b30c0b44ccb366388b3097378a48294bf0b30c010bae856543b2a15df0fef82b7d40e208def82cc5dec3ef608fb0b2d8756c2eb608bb06438571c2ab60bbb267dbfa23df330c01067d82bec3df6165b04ad85d6c14b609bb065d82a1c2f8e4eeafdccc56b5b531bb998fe48238c8456eb99fa288f7d43d09cb9985ae87c459b320c0b05058582c3ae6177304798752c1196081b6eccc3365dc62097d0f9e8580b9b3308010518878c410425f770b2087905f3321d730f55b2663f3331d4b066cbb8c419961ef30ed5b2666161a62d6c4ccc200418161f4b1dfa828c43aa21f392fbb85905dc61fe998f889c3dc1461de9985648254c12ca09a50ad287f2411a60b11734c822e41461e699850585dcc1196173935457ea6612a6162517d076a6612a60aa3454c7aa662d921de90bf4858a315333d073a5b7ca662d161e8b0ac5875cc11e61ef3050d85bac2f3631fb3fbb7726616ba0b3d0f9e87f6359330b5d0f9e85cf43bf1f4998600833d411ea1dc1233879267ada217e4d24cc7d453591c4998b649ff2c16121f090f92858a590321dbb0ead96ee311331d2f7f8c7c2662d9216293e1c87e7418ca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bb0b8e829742c5296a584e887da5da8a1f30e352c200416ba15430eee821543f6a0835048682a0415321df904de8250417d633f9143068a97e94a3ffce152c7ab50e4a28b0fe52c5b8c1002f4513bfd82a03d94b1ff7040b85cdd09498ca58658bd2962aa60a3b049d8596c2eb61d670f13a6f03094b0b2f0ff38573c166e17cf0546a42943d5ab0a50f47bd8e3614b1e8f738cb7c93214b87250a97bc3c43dda63513ae8aa1c42aaddf25c792bc3c52a8a086d7d928575b1e4b0a7f0436af7236e4b0c270b138596c3ab609bb055daf3230e4b17d14bc07ec966c02a249333585d9b364b08010564826c42b62a4910b2b7cc963b761d5b6992c7b3cf6ee09cef192c200415921fff0ab8829c43ce268fb0f3687f241502099d0568859a3ea4b0ac905ae855cc2d160ceb1b3887f2414e2097d0eeeab2643b961773050587c2cfa0189258f5285a9411a61fc905889aa2bc24b1dbb0b4385d9dd5329f80ff12c5e0c117a2614ef12c759c2ece1f670b2d8756c11b608bb0aad85eec98d64e6af312db9c4b115a62584c6827a592b1862584648332415e208f152a48dedd0291aa259df887eb42d161d73044d8214c3f261f6306718cff3844b1fad1b389f42c81de8f611eca670971e8a0a80f612c773d1849ac258be1b5563984b087379e263097084a0bb3044a825cc5e22f3c50b1782ff4d5ed8425dc1282c551049b825dfe2858bcd5ee0893043982ff5e7898825a967bbf143ab608930439bcf142ab60c470e9382ff4b7adbfc59788858bd74a2172ef7e2d4b3c3ab660b70b9763f1614da31fb0675827ac3ae61ef30b8585bcc6ce21e4904b8b8783b78b0a5b3e38823241992c9490f8aa9523e78b162f05e785a3c2b9e17cf51e2f3714148a16e50f7287d94168a1e8f0ee782cddac71cdc58e978773d8b89f5c5840087eb5c9c2465f3e858d9c52e89c5c5e8e287ee414f217375462988dcb5ee1d5b062387a3c5162d4c55562747163d1e8ac50b9bb9b13438b080105649c3bc3c924e2f0b2477b162d161e8b0eb9823cc113616eb0fc98214c11463063149d79b163fce8439047483064125e1557059bb8315118ab800d562d1cfc6c02b340c562c5e843fce092f040082b25298a1eb104d8856c5a98a16570b46bd314a3961e376662c2064c46e6d8afa62c5c2cf002088aea62c3064cd9d94c58e8eb23142e6ea8c57878988ddde8a72d704ab829b42bada8c5860c8555b918b168d73d86231614dad0c5232f8d9c3a18b0a6d232fa9dc3c18b08170b4685f3dcf6217a10ffb820643d1e8438f7a2db62d0871af458b46a98239e8b088d226763d1615921ec90aa8b60e3ae8b15ed0ffb65d161812bbe1054069d17cc821656e3a2c226c19361d730bb98752c101608cb042d8336418666caf0bec828742d219345851087563c68b0ce514fc85a2c13161d73057987d2c2e963dbaf6a2c564415121f80e6a2c2434e02d8d45860085b2415e208f11ca4655161406f0f10b36821b5e99215d6fca2c560c4e39b9458fff87ecc638a099b0eb987aac16d6090d1820820341922091cf0a2c224c166ec145e7028756c3b760c7b0fbd85bec178e17670573bd6142cce15670b2d8236c14b60ac70f5dba9154889fa4585ae877742c067cd706757a9163b9e1d2f0ae787f3c125e0bcf163285bac11e61d9b6122c254c2aa61e430fa182d0cf57616cef622ca2c5588b1fcf6622c2d7418061ffd0aab824bc179ecec90eee691163fce1dcf5022aee1410f228b105c698b7c125e1fcf0e97820bcc82e16cf7ec29cdecd5ada045860085b24176217b10fd8876dc3f6e0af70afb831dddc0a1f490f2b824dd2f020c6d04bb82974d5ae081306566ee163a5e0bcf7878a4e14125e1fcf0ae7a1ba4c5be76210ffb64e16125ea2c9316f87f3dbb0afd858617831b43feddd85f6c29ab5b3b0b17f117607b6161026179d5cd4859944ebdf5858ff385cdc2b9e1fcf0ee7b8215420a092f05e7874bc185ef0f1063687fdd430a1fb9043c831e42d9e0acf67829f4ab430b175d437482e34105e4a213710a9c142f424fa55b8cbaa143b7a6fab5882823f5350a155304e982a742f3a1db3060a9ed33350b0a330aa97aa1610020c010b6485d742aa651c50529ad414102626a10bde8274c193a15d30b1487e742e1208c90ff6854cc1176165b0ec38751c158e164d0456bc264166a16d90b6787f0413426ed7054087da5bd820c1505c1878e4159de085b56b85d741026179d0b298294d73521dbd0b328ee456209cf058bae8204cced616530529823f43b7ab104d382c20042b12e719061787e543f6a1fd5041a82a054a0a31c52c239f3bc3a7a1e830b0d85dcc3bd6b5050e91a5414137a0a9d064c8fd743e862e4d118085b3b6a0b1e5328e2ac4132a0b1d230631b12e34a0b0b5d04cd8766c3ae608f30f55857ac2dd61ddd0486976ec3a9a3040d882c5d742d86153d1d6d82c0b420b155305fe8594c3ca6081305198274b3c0b0a7918187b81614f2acc8d702e59e413d5ce058aad82aec12f60b7b0ffd8241c168e16c70e9387e9c3cced5790fdc821e418f215e5047285b94179e17376902c30043fce28b10fe7874bc2b9e1dcf056782e35600a1ff72635833241192b7193b3982224cb120bfd0b2687e05df3209bb3da690afc2b22165b782cbc2e414760c874c5c6c0162eba28b104978773c2d9e0acf05c6820bdfbf217a11f78879842ae616f30eb987bcc2b961d1b04f58b195e1e20c6d0bc4830bce756b049482487b3d2bf293f972fc85c642f7ad0490efc64fe62ba6086318b0874f43b46deb0fefcf0de5e1e20c6d06179cead609290497c7cb8be4163ae5f94afcc204d44d1e5f9860085b242eba155304e98759c16ce1f670b2d8256c11b60a3b067d8251c154e087b0afd8569c2f76b649737c854f44d42b2f93572856442a6216290fc087e7418ca319d0fb479be62d92175d0b6182f7415fa16fd0621acbe4d5ca15310b1482ee412d2677ad97cc5b243a727d2f0f9878be62d92175d0aa985ef462c20c593d558564509f2) (ReplayFast.packedGroup 6 0xefd5cbca82cbc3d1e17cf7beaf1954c0360bfd0b47b1f551ca2cc94e3eac2f3d992a1f353d9b82cdc516215570ff3aeb543c520ac90b97820bc10e631fb067582bac2dd61eeb04f5875cc2ee608f3057987bcc18160a4b0ae58226c12960c2b0f458766c139616f314fc87f24f32e8a59056785c942e3a0c2f6f6a828bcc6f61d5b055da45441992fb99047887b3bbdab09530aa995b94c72a0c95065285e9414ca09cf24c18274c845615d304698238dd731bad58b9782cdc105e087304018c7ec19d60aeb0b7587bac13d61d730bb9823cc15e61ef30ef98302c149615cb04958226c3f361f8b04a5830ac12d61e8b0ecd8272c10d616f314fc9e65d14b20acf5eaa83005b8920c2f0ead8556c1576915106648232410e21df173aa828bdf7321ecf0abc82bc469021f8104e787f042dc6fb64f3aac200418020ac904a9822242e1251690fc0a351410821ecf04cc82d859e42a15559a482884104208d30fe488fd43d09bd55840082b242d92094d0626bc5545c5a1ecf4caa82d841042be550518828bc2e22bd490fe488174117599558400834442c820a4150aa9a513e2ab16c90f788549419925f6d19aa68556104a17e50b7cacd2461b5be55840082b242c4208210610828c42e221fc904ce824b42d260a2cf32ac23cc3d1629f8e32af71542d1ea25505e7aa955e4a99a5584dd85cb497d1aa558446bf344ab9e5ef2f92ac7f3c51621fe7059ba22642aada255bda6938d4111a1fe7059bbb113b8ab4a2b402a9ecd42d92bf9526a5aa154199208c9442a834242c521dbb0bdd8756c11b61d27614887d9ccf55a855845db989539d18855860085bc43f020a5b2d0b8596c11766afd0464601569f4a588b5b8c6fe57b8921d5b0aad82aec3a4ef589066482324b116efd932c465e562fa2168f059782f3dfb2a088d7448b3b04728a50611e028ae3c3ab60abb0623a0e543d1ec671131b96fcc192983958546a8e83fb2b1e8f674aa36555b2a76d7664a6b6563c7ed9e57c2c636561802175d0aa9aba543b2a0b950ec082b7c171a1f1d20eb8b91c728af14928308f01467c22c116b728274c3ab616b1055887cec2d8e1f9104e89a5ec762e350504c46ba579882082ee74ac7bd42f9e76d7664abea54f69aab15067882ff539d20cc8fd4ae8a54129a54876f1295f2c910ea9c17074a3f94199208c9323eb12658fc9a295ee248756c2ab60abb05bd8299c3cce0cc9464a82323992b2e71300d63257292ab71970a282ff5a7019495d04a87f95092a650324ec61257b12a59030a92a3123b12b155304e883424b7727c3d0b2d827ec3ace331f04e9858cd2151a09586009cc0d9e2a0c6504e88342540821f810b6087cc39e2b16c90aa9858a4b20609bb0bdd8596c11b60c870fb38325414ca09d3485487e8ce255ab158b64820a4f69a0bfd1738938d56e323f5d5c8aaf4543ab65d951ec06f4562aa6b9150ead87cec15761fa7066482324a71a1f7104c49fd14fa4a0cd318566145611be5eab67506e4573ab2e124ec8ac5f3c166e0acf3b6b87f3db3ca172f77f2830bc3f2aa2150ff2854942e4a1f25268587b3db8921d5b0aad82cec1576097b05bd82d1c2d8e1d270fd38799da40a30ad0664afc643a7a08710af8b990410820bfd16328794c19d61d235f5868857bfca7fcb6e248f1dc139e1d5b0aad82aec12f60b7b05a385b1c3a4e1fa70f33b481411920a2f5f8c877c42faae64105fe87ff458ca1653067582bac16c61d730bb987cac12960c2b0bda87a15e8a21558eff2c5b2410527ca4f7f2f78959bca171d47f2c5b24beda162904dd8596c190e5afd064a71f9777ca088d05e7b0f9377cbe8911fae9418443aee1010ead82ac43e7609d104c4adc95c7cb1d5d0bcea079387cb1e8f6ef2a6794edae1fceeef2c7cd5b3cacde50be7a9d939bcb1553063c82b3c2f9e172f0b9287c95bc4a09d36a20b91043ab68648ecf2c7cd57ac999e5af558b6ebd3cb158b7c8487bcc2f3631c4f8f2c20041592ae050b2485fc41012567ae0f2da5ed03cb15537f72c2c742e3abe3904e967b9619d616eb0eb9823cc14361d9b18e29f3bbadcb155317238e5147821a6e5853cbfc638dcb154305a1855647a69bae58506829c4192237f4f572c20041592095304698768c3d4a8251041287f242fe21d9d67b260b96f9de0a1b0b0d8246c3ae617730579833ac10b61d2b05ae8550c81f21ddd061287a8d04a184e5845ab3513f1cb0b5d04a98550c168615c30eee8234c3d46f945042d8316c2ee608f3045582f2d8d4980e584cd8766c3ae608f3050d85bac58ca9250e7b2c59a415a24cab0fc46dd97cc822c6504f5972aced6da7658f76b9c638ecb1e450aa2827bbf6cb3df531386ed962b125c71170aa6c93d6cbae050b3890aab96cb1e4560b2903bbe6cbacc91632876d58cb19365856485f942df20c69367860d97fd82c840feb2c5514b9f5bd658449821cc1406168f0e97824bd2aca1fff0f17858bdfcc995658ac482d142cda916544b2829e42b1a09e904b087f9cce9620fb5aec625962cae1ee7046bb8594cd7d91658be8bd763c2cb0a797aec8a2c382cb164904b88cf53fccb1fcf5b328306410321de70f1b8303c12ae0a7976646d9963b9eeca50fdc821e418f20a790a9782cbc2f9ec2a50b9b87f9c3d1e08170aa9bc3c410da1ff75564830bc2aae16cf0567bec956ad2cc4151529806c102a161568d2b1695d782b8650b2d826ec2d920b1d0b8e8b17499e1b865860085b242eba1553066d828ec11760cfb055382c742e3a09d369d2ae6a42c521d5b0add85b1c3a4e095b0afd8339db74a1ed10a9887e049d0a16f10b5c876cc1226153d0aeab1923b74b0c010aa987cc42b221f81044485d24139ad5a4e9d2c30042aa609d10b84ac6943e621749063d829ec2b2209cd0ead85d6c3f0216c705fdb5696195a08ad055982e841771c5a58f2d8556c12b61d5b043da2694d5aeb9a904e88b283134b15530bcea99a3634b96a5060074696180216c90eb382d9c2ece1f670b2d8256c3ab608db051d821ec2ab6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe24d8b26b8135d1221d5b0b638799c3d1e16cf0567ac135e1e2b76505fe8b1943d9e16530f29833ac2cc615250f318318c3ae623251c7b830bc2e1609cf0bd0b2d93609b17ad7ec2b0794145de04de7c6b0133409b17ad77da701363d1ee145051785eb5e1e22c6545da8e954185dcf8d9f7885bcc3de609eb1632bc3c42f5a1e8f60a2828bb0f1b15cf0be787a3d3719db8d8b8eaf8e3371bbaf559c685a344f2a7a170aab7ce362f4264aad9c6fa7043f9e1fe7059bafa343dca09e564c687bd4125e1f430aabaaa343c8a15450aa985b3c139e1ecf3dbb85e943ab616870bb3ba244192a0b2504e98304dfdb1c98d8aab9a3dc3c8a15450497abd1417fa082f04e787b3c3b1af1d8df46c7d0c125eba8d6746827a42aadce8dc146975dc3dea868d0b6787fdd3faa6d8b2d0b82b3b0d1b0b830f88b8d13751be88d4146975dc3deaaa8dd14685e85bb6216cf0ffb9b62cb42ecb99056768a362d9edc550ffb60a362d92095705aba7f54ecae79d736c5855d414b6155b0fad9e4242cb61d5b046d8599c2ece0b270f2999ead8deadc48f446c555d511b9e0d0bd08d9c414c21fa15328855cc16e61f73067985bcc6dea1d730bb9823cc15e61ef306058292c3e9615cb049587fac3f360c2b0f4582d2c3b3609cb04f58c7157bb2830d205bbfb641426880d05ae85d743a4e153d0e9e8e033061b175d0b67820bc145eed590567bc434c6f60c2f0ead8749d852275f10e9182d8dbc1a09cf186d9eddc2c261ecf0a9e855c43a7a09990afc7c4376fea1d5b61489d7c43a460863053182d8c464a09cf6f06f01c4690d9e0df30482ff567ea1ef578acaf96579b20b5d0baeb8365b06a5cd753ec8302c1416160b0f05875cc2ee608f30579855cc2f16082b042d8222c3a5616cf0567b4035901a8cb504e798dec3ab61d2761489d7c43a460b630509a09442a7a09650e9e8598c3bba1ecf0abe820953b0a1e84e406dcead101b1d5b0bb382b9d8489d00d8517a17d4185eb7f50eadb0a44ebe21d230f318218c14c61ecf1192bf595edea09cedbfac5b2416ba09530edd85a1d216a7bbb0b148319412fa0b43064abe91411a61fed0be28a03367ebf9f506058582c3ae608f30ab985a2c1116082f64fa87634d31616490f24ba244721a6e7b0ead828bc3ccec291525a9d7c30beb1dad401c7e7d62c621f5105a8b0ec43ae6db6164fac20bc3b1a698b74488e4343ab61e6761489d7c5496a0a2f0ed6ae003bdeb088b04798582c2c621f5105a8b0ec3edeb0a0941289472c12cae324f37ac5d75f0c21552e37ac20a47ebab914fd7ac2794915dbaf58f9a82a353cea092f0ff382cdd29ea17a14e7abc3c505eafd8569c0b85157e3182f5fec28562536eaff192d52673d658ca09eb0f7985bcc7de21ff70fa1bbf542d9d94f5eebab6dd531eae1451801aa3d498d60bfd5b8c663d711eabf1978786a3d7d122666b69c0623d617fa2c650617828bd7e320ceb0eb987cad76eae891161a8756c98d60abb0e938799c11920cc94312898dc5c8e16530f298ae3c4e5a7f0b2c816edd6171ae174edbae9b942aad9b758b64b8515996ab7192b7291d3c17fa0c890b849ed342c524d0b0ff28a3341672f7d4eebafb5d5f4ea1ff6f6baff615e1e20bfd1632830bc3fee0ceb0b75827ac3ae608f30f7985c2c3e561e8b0b798efc5facacb650f678273dfcea0a2f40bab85d6105e1f950bea85ed302eb0b8d78ec7f9d7c28a1e13391bba2433cebecb5543a824bc3fce1ff7663a82cdd34eaec7570a2ba2443ab6da757d3ac555c13d2b9d8ed3afa12585699a7585fe8b19419d616eb04f5875cc11e61ef30b8587a2c2de63bf158da8756dd122ac4505c6a2ed3d8ebf0f10bd6828bb98eb0801063087984166e0a810ab987dcc2de61d73047987bcc14361d9b04f58b1955461a8758bd0b1ed560ea1fe7683a6c1d7c28aacb4e83aebed43feed7b50497820041592ac4504d8856c53f6bbb650b2b7bed6f45e40eed7dafc3c5af6a1f0f0f1bbcd9412add7b58bd68775c12fe1577537271ed62fa21fe740da82e34125e8bb5787887fdc2f5a99b4c5dac2ff43ffa2c650ffb82cdc105e0ceb057585bac3dd609eb0eb985dcc11e60af30f7985c2c3e56096b0f8d87a2c10d616f31df8ac6d43ab6176774daa66d7c28a0a2ef4dac554c2f5a17d51d6b874cc7c39b1b58f33a0ad43ca617ad0f31bf5943d9d81b5856482d75d1221d5b0f33acad5e1e20bfd0ffe8300d056a1e530b29824bc3fee0b370eee8218c14c61e631192b1d943d9e40ef2155824a56ec9b2b5849787fdc2f5a82b50e8eb0ad7796a082ec15ac2ff4e7560a2ede5ad5c6c166e6e21475c7b2d62b12a764d65ada8ddd121ccb5f0a2a02e3196b1e130bd29d7c43ab616873cb8b7123496b175d28358284c3ace153d0b2d829f4184e1d750e9687573116bc9350bd087a3c2b9ea0b4c85ac5b241052b9a8d05ac5cbc10e6168f0e97824bd2e6ad734cf9ac2b2412a689250bf273cd610021f016cf28225b6e6b0a796e9a75cd6179e9134cb9ac7cd50e6a17cf4c9a8a2c30e6b17cf4c9a87f9c166ebd350aabb0cd4179e833504f4820bc3b1aa3c5719ae3f157001a3358605b84d3866b0b45419ac7fdcf3ae082ede9ac555dba6b098d05e7b76c463f60ceb0b75827ac3ae608f30f798302c3d1616f36488614d7bb6231fb0b75b99555f6199358bc69cb5c4292e890e49ac7a3c2d1ea13505e785cbd226bd9e50fe7784d749321630d09ac7cd5fc6a65d4c09ae68d4105dfe35859c8573dbc6b0b37060085d75146a0a950aca876543e2e17df061fbe1643c7e0873651aa68d42dae5eab16a2668d614f2098d04f4bd563946b9fd50b07628d6125ebfd50e9787f9c3feec43505e785cbc10e60b45421c82ff4e95615577448b3b0530722e970ead87eb4188e434f0517690d7d84a082ee21ac29e413d2168d05e7ac0d3b06b168b0f45875cc11e60c0b0fb98d9c5c1b1b035e01abc5657cb2172f18fda9893806b082f0ec6bb093ffab0a716f586ff562b121d2f77ea67f56125e) (ReplayFast.packedGroup 6 0xc490b8587c2c11161d730bb9823cc2d16178b0f25820ac13360b8b0ee585cac14d6085b0a95ab9453c3a09650f5285a95443a08d30fe4b3c84143a09a34aa882b343a820b54cf0ec2b25843a0952d70ec2b2412a631fb067582bac2dd61d730bb9823cc2e16092b044d830ac3d161d9b0bf28f204104a08d31e7d87f23643b0953046985e8c11c60b92d10ec55c55931c21d8bf28f204690e08250469a1765caa21fc8d60efd1447bea3486c60ec7915e3c9f41df4f29787d1a59d41d85d985d9415ca09e505f28c7146bea099b0ecd82e6c2f361d73047982bcc3de61ff30b8587d2c2b961f2b0fb985bac2e96158b0b97a7fb62a5e0b2f7b76b57b42b12cbed4bf66dfb618323bd54c6665fb7d7da17d1060cbba84e9561fcf0be7a4f65d7b2f288f5f6c555d57db168d730472fb67de2b5ed4e64aa315e1e2c96d056287b3dfb0a0a8d14318200416ba09c30aa1b1a943bba0abd76967d7b63f3a2590daf6c31b4915dd5edd4f69b5dc5fde98cd64b68563461423f3130dd878c4c0eeb150d4f6efbb57e5a2fef0aaba47b4e956f16cc8f6c30042eba15950eca826050a2a160edf76cbfbc3fee17cf0fe782065dd6251174dc67dbb62f862c650be7932dd55da2fef0ffbae3b4103274ab7758a6e35d5db1f4353e66abb705da74ab0aabb25b4183293d975ec830bc145e1dad34f760bb610020ac95612af9646ce21e310b18ac7642a5234c1291b6d3b610020a096248825c42ae20a810abc828853c41b8ede4b685f44102e836d4c6687f9c2b9e168f7fb682cdd41daeacd0fe7683b62b1a092f05e7a9b93fedb09e957b682cdc125e0bcf74b66bdb6179e1fcf1c8682cdc125efb6d57b09173c3ab6b8250bd0a4db3f6dbf36d0bd08d9c54ca2082f78ac95c6c17fa9ad8f9b6e4db43ab681d9636664db6c16edbcd0aa287915a649836d847482064758252cf0bdd8756c11b61f670ae785a3c3fce0bcf059b824bc3feee96d0fe7bce34c956f2cd2385baf33d2db158d04b0ae76392dba8c544b6d585d3759f16ddf96a6eb43c2a258d28158205c2d1e0bcf0ffba79b5499a1fcecf36c7cd4151a1557040b87fddd96a906d79368756c2ab60abb0f33af1b498d608c9622c8794c17faf0f15f8ca6954c5bdf26d8b1385d9d86921d5d5f8cb21c417fa2c3555d68841378db0c010b648556c15764c6b06648232590da846d0458879a42d421f810fb88bb1308db16c90aa9858ec12b61dc7051987aa41539c86d86008807c2d8281495bd88794320db0c0114e89d57d8c8238f9311b9f37c12621d910ead87e04157608c92627a45241a12bf190bddb820590e208db0eae82ff43ece2104cdd6c205d3199ebad8b1288ea3575b4c6b78a472eb6102e0bcf0ff3a4eb42e6e80ccc9d6c5b14118a0ac517f78a2c43f9e1737049785b3c166e1ecf04e782e356eca082f0bd6831b5fb0a0a2f0ee1bc6b47de20c6105c482dcc2ee6094b061587c6d8dc9f1ad85aea2ab5835a15730eb99d34d3d59c1ad85ae9d34d3d5a1d7304cdbe3933d5b0b5d0fff827cc3fe61f2b0f5582dac3f6a7bfb0fea879c43bba1e83054c9a3e43e82090d427283244123a1ff4c556c200415920ceb0b75827ac3ae608f30f7985c2c3b161f2b0f4585bcd895a1fb5041a82a043ce21f890bf887f2419221fed0654712b6100216c9062a82a0410121f89053882c745d8260fb236b7c2b62b9e168f0ff3a7cb4148a08176056ea315015b17372b0bb13337e5b0819060c8255b3e5b1d2f05e7824bc166ea8c50fe78205c2e6e15577396c200416ba0b8d0417bd8b4118a0ac517f78273c3d9ed62d5bb2831b5ea5a571b74f2a7b94dc423ef146968550c13861ddd042abb4b63f6a08355ca282a031a5b80e541727d4b6100209530eda8b1943d6a0c03067582bac2dd609eb0eb985dcc11e61ef30b85824ac3d561d1b0fcd87e2c3d161d9b0b798c715d5ca0c251e408560d04a216a505e9aeb945d81f62dab0baebd36c5beb651632758b677e25e1f0f45895c4996dc62d856487b3c3fee09cf049782cdc13d2e6095f2cb60d5285a1d730ab985e2c6ce2e0d953ecbd335faca1e0b0579874ad685a17e57192820944a9251cada16c25942d4af524ca16c2b2412a60c0b0ec5824ac3f36e0d91b3887dcc11e61d9b7fe6825942d4a1ea5412887f2411a60bd30b88829c41951ffcd84a98f2045b39dfcd85ae87c45f4b2bcd91b388550c3ee61ddd0479b7264144a6944d3e6ec5450d1a1f1166ccb2e657061dbcdcd668555dd79b09e95b6682f3c2d1ae5cd1d6094b3c2f761d5b046d8749c3cce75f1614887d9cb116b2cd2835b9bd4185e0a2f0f67876b42ae2caccf2e6f1334721af9cd7d66b76c3f39b082f40ec9a62c3ab6588b0bc38799cebe2c2910e8ea92d5d9220c2f05178273c3b5a0a0914ea9f42db6c2088b0eb9823cc2c1652b746ac6db36111a1d8d04aeb1334179ec6cdf3d8820bdf59bf1590fa1af36562a19acd8bc6aab33d59ba4cd0ffb6ab3618324a8ae566c5a3569998acd8bf89da93e59b1d275c666cb36162a3ac161489d7c42f762e7933d560b36a59e544afe66c2b158522e6f53af86733610020ac90538879c5384a1fc8fa66e53342e15b4cdedb087925299b1d736f7a79336162a9fd8d266c5b14ecadc4cdc45a8224c3a5e98ccdc66f0a44fe1675f0cc66c5a3c179ea8cdc3c6821e418f20a790af28759411ca16e50be78573d019b16c961a68a2c43d1e16cf049787f9c166e0acf7ea6820bc3f220b8d6320b31043ab6755f044e87fdc557a39d10ff28549419621ecf04e8add942c5217ad7ec2b4904145dc34d8f7ab7535fa9b28b10f47ba703ba9b1f350f46824bc51621fe70f4785b3c166e0acf74a687fddb22a4c6b0aadb3b043ab6e1455fd498debd29b15894726b81342ebae8910ead85b1c3a4e1e676726bf615e1e2b76505fe87b3c2ca61e530afe8fe539c9bba4d0aa9639365162e04d74488756c168e16c70f338554c3d1ee24d5d26f2935e1e217ad0517a57e5fdc9ca4d85fea0ad43ca617ad0f31add943d9d))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d1f298f82a0325fb09ed040ba8bf77efa80fd7aee60bf719faa6257c7eb990599fa172f04f687f3b99fb0b45447e633f769fa94fd0b976d3f613da77e71812653f7b3cafe657b24857b5bd026d8efc7ee989591fa0aed04f68575d21fa1636e47eddf9c3dad88fdeea487e4c76066571177d643f6168add48f07ec54bd4cfaaf7d055f603f63efe08ff533e6fdf63ffe0c5f0f2f8757d2af9af7d8597b3df772fa15cf0e97824bc3ffe937d0ef2b6df41a2e0b1705dba55f418bddb7da75485cdc2d1e1fe705e782cdc102ef5dcd9bee4f655d121e36c9bec7ffd5afa16e50f178205c3b9e173705e785a3c3fcec2dcd6bec205d1af9cd7d8449a28f31afb1fe72754ad5f62e6ec57d4abec56dc109e0a9f533e715f62d1e0bcf059bb52f372fb17370fffb25f414f274ab0f17725f62b9e0b5d04a987ffdfcfa09dd0aee82d4c10ae8e7d0f7f7f9f62d1e08170ff382f3c125e0b37533e93aa31cfb0b370e9787f9d4cf9d67d84a98234c3b4630bad33ec58bd8cfb1dcf433efd775a97a088d0fe785e343b1ab07d0522be1f42e5e0b450ea282515f8fa74ab041787d0d7479fc7def4082065116a36010eb385d9c3ece165b0ead8236c1176155b0bdd9b62c906e49d904f77e1f611260973783e856241032c4cd3a55babb4baedf07dd25e87fdb60fbefbd0449825cd80fa15897bde701f63fee08190b62b13342aaeeaed04177bef62e5eb7bd040c87fddef7b1f436c1e6def7737a81bd0ffb8254c2aae082f429a85e857bb231fb067582bac2dd61eeb0eb985dcc11e60af30ae5824ac3f360c2b0f458766c139629f90fa1ae8f42d9efe350fa283314139e1ecf23e7acd2532aa08d32fbb8238de8a1b9bd8b8a879cc14e636010eb385d9c3ece165b0ead8236c1176155b0bddbfaf5037b81350aab7faf7bd7aef450ffb77af663f61557067582bac2dd61eeb04f5820bc3fee1d730bb9823cc15e61ef3429aa0725e2a2483706648232509e20a4b0ae5824ac11361f9b061587a2c3b3609cb0b79830bc94b21ecf051782a8df73209cf0fe2acd25f949d4bde25e856243f9ea4bd8fa1bc8f3897b6d77745e87f3d486a1ff76662820bbd17bfa3d044987f3c18021ff7549e829141a2a17150fa283314139e1ecf459e8555ca79e33811723af7643ab60bfd0aad82cec3e760abb0bc38311c19ea08f54ea485d24cbaa1dc115c7b32842be18b3d85648254c131a1f43431eaf76463f60ceb057585bac13d61d730bb9823cc3de60c0b049587e6c12960c2b0f458766c2de629f959a49e65c790217e50469820957731a93dc71e82635627a17a15b9a6c4f7a1a2a63d05fe87d0c2d9eba3d6f1a8d8043ace165b045d87e1c1992f4990464638f62aae53cf6de29585c670238516338698f7de8a1f657e1c618f62f428534fd1ecbfbd9479ba3dd8a882e0c3e22868d794cac963947b172f451ec25cd71d9f23dec1e829142dca1ee504f2855143c8a0b450be7874bc2c5e092f0ee785cbc12e6b8ed044687635707a878d1e6aac544105ef1596fe6a9893707bf3251d60760f62f9e983d8e978773db9ba092f0b17b0b75ebba9bdd047482254162a0c191d60876ec2f761d5b046d8749c3ece155763ee85cbd06dafccd61489d7c4fe16a55ce3eec224d346ab03504178223510499bdddaeeaf7642fa209e951ee8224d346ab035041782235d849a3dd8b97825cd4ca23a250417bc565bf9ab151544682314158ac62cfaeec21cda839b5dd9e6a8555c2d9e74ab26f88dded30721d5b1b008556c2f0e0c47626687fb50be20c2f676e8224c10e6843905368ca9c63f617950675875cc18d6d45d17e88da8b9dbbd41d0b97a3a257bb2588b046282b1537b20cf504e787b3c145e17950504855c5063a3bf10b4587a2c3ae608f3063585bacf1f60acce16ec29e43bcaa8c50ee1af763b9bb17a14bae85f441832178d396b8f354125e16cf0b178556cc46e300325358756c105e0a2f1b00ba244df9e1dad0ff6bebd5e1e2365518fd85cbd7eba0c790af2823954641bf5d846282b14139e1ecf0504855c5063a774b1df88e2942e15975dcdae87ee43e2a0d151e6a827a42c5e092f49ae66d76125e28b10aab858bc13d29d5d044a82c5526bbdd5d0449821cd346a082f0ec6b8cd59849dd5df5e685cbb3abbfc5d0b97b507412e6a8cd046282b14139e1ecf7caea9576111a1d8d6316820bbf2bbd95d04c6b18b3b2bb082f2d7b9a62c3ab6588b062387474185e15710b46820041802175d7a66b2b34a3961dad0ef8820242fe20a2f319b8210415820a811e06892843aea15730fb9820943c6a1d730479854f418160a4b0ae5824ac3d161d3d0f18858c42fcaa5d90f02a4d93f8bb08734d1a820bc3b1ac5c518fd833ac3ae6168d519a6d1776692ae1cea2ec2b25953a1ead0b978c7ec2ffa08030fd687a4c2d260ceb057585bac3dd609eb0eb985dcc11e60af30f7987fcc1816170b0fa58572c12561f9b04a5830ac3d160b4b0ecd8272c2de63bf1554e833657d3a9d9d040485fc47bea1fc95ecea09442a5e1557060c82cbc2f9e0a2f1738820bce956a0396ef86f67612ca08251ec6676761002959d04b282a143d0a78ab0aac828843f11959d840082b2412a682510bf287a942d4a08d30fe4ac67414e22fbb0fc495fedbd61b19d840082b242af262710aac828843f120b29518e6fa7615929a351b38aea74a396fa9d0bf2a7cd42d4a9ccd0fe4855e42a52627142ec820c3f53b0965754e6ea76100208090bf8af6c3d53b67cf28e56aa76167265d4e54ec20041592172f18fd8200c19d60aeb0b7587bac13d61d730bb9823cc15e61ef30b858762c12560c6b0e8d8226c3f360c2b0f458766c1396086b0b798efc5ae3a0809050485fc415020a4d0fe4831c481de1e414f8e85f955c3a1e25045485d3564399f1d84a9825943d4a170510f18234c17a60b92eb8ec2004159209530b248312414820a810510b0c7412ca1ea50b528234c3f920a710594855e4c4e20c93518ec7b0c1865c31dd70e8b353063b080105648254c2ae2) (ReplayFast.packedGroup 6 0x8ed7266a148d9af99ea3859b85f3c3f9e0bcf5bfeb010ce306fcc30b9765a8e102e9b23655187ac42bce1d370f2bbaa8d41460c76f551c7cd557dac042e551c5a3c2eba15530fffa128c147a16d30f6982e5c19ee16ff041bbb28d414608bef651c7cd59f06b4a304f6b6c8c3bfdb4a3faeeb928d95861dfef251c25cc2d1ae6092ebb6128e9d52c0a30f4b875dc2bbe08ff05ebb828c3d5a97030f9abfa0c10e6f222f051e99f54147158d53727028e166ec7230ff3bbc8c2aae158d7f8c7bc8f1c46ce834741828ddae46cac30bff75c8e1126abed53c185b14191dc7238f5687f9d7645fb238439bf30b7647b3836d91c21cd0f859b238be8ba88c176608730bb282b9413ca0be518e28d7d413361d9b05cd85e6c3ae608f3057987bcc3fe6170b0fa58572c3e561f730b7585d2c2b1617377c916148e111ae144fc91f448c2d1ee6410f5693aa42e5e1fe7059b8773c2c5e9fece891d3aa41832168f0ff385d75dc460a3d067b822fd25fa1dfef711ed88d1c46828347416388f45fa0a3f67416d88e2b6e17b70ebb827dc17ee087704f685e35c586acc359bea7a83d4470b370b9b854bc2c5ee222f911c2cfd8586b7fd7e61bfa0bc447c4235011829142d1e4ea90ff3b508d1d06d9e54cc187ab42f9e1dcf0597b28f3a8471f355211b9e0c2e5da4238449a4b0b8847088d0ff385a3c9d52178d05c6b408db3ca99830f56820bc165ef802e811c24fdd3ca571b60016808f0046168f73e16008e10021fff0b808345c3e2e159705cbbaf0c1126d9e57e61b3cd5c5861de6f3e1c2cdd0f86152f7de161f0e1126cac2fde1f570c166e1e8f0ee7baf0e9d5217cf059787f9c179eedc30b47a5c0dda06f5c313caaf70df006082edee1e770c2b12fa3ccee1c7475fb09edc38f9abd70c119e09ed5abe7d70f9d061ead59c17570e10021fff044687f9dd38608810a9b856dc2eee178d63617a70e3d1e1fff5f618213c153e0c5f0eaface0c2f1a0b8d0f5687a7df006159edf61d3aa41832178d0b47a3b0c179eb382c761c7ab4179e172f04b985f3c165ee72d0fe771b0e10020c810bdb827dc17ee8a0304b987ab5e159cac385e7b67942a5e1fcf0b9ba4b0ff986c042f161c57b43dc2af7ce161c23fdf0860b3efe61c2d142c5e092f0b47a330c9d51acc38fb6a80e55ef98cc38ff382cbd9d061ead762185bac11e61e8b1df8b630d518ae0c2ec61c7ab52f06ec4347e2833ac13d63b030eb987bcd48862efaf061c254c2aa61dcf0fe785f3c2aae74ab633e87ab415da1f6d4bc1bb10c185e0a2f0bfe8200da8ba0ceb057585bac3dd6365504e7875cc2ee608f3057985e843fe6170b052587d2c2b96092b06358226c3f36094b056587a2c16961d9b04e5ae90c77e2da431b5187b3da28616cf1e6a833642f4a4a6b1b008de5c2f8a1525059282b3d06ca09d2e8a1c254d0c8608d90ba18234c2e460b934721936ac2ce20a1d0624820b43e998e4384b28789419722ec1066887fc45a6a097106246190fd75aac430bf26e90f268a0800ed21f510c61b6080105648254d68baae1d04b282a943d4a16a512bd8336411a61fc90b2087c8c5f76ffd4f621cc7ed2f05ac4384a9936ac2b4a08d30b91a7e83a887157105519c72d3085a443860585c2c2de6c224fc21c7a5c3aee1f9f7bc16610e19d616eb0f75875cc11e60af305258572c11361d9b04e5bee63808708170b9b82cbc2a5e0bcf275485f3dae8aa67ce7c1c7bd4131ac302fbc1c7ffc16eee3fd0bbf65e0e168ac682f3c1c2cbde705a7838bae85cbc12e609ed79c1878f485be0c8f57be8599c45026d8af9c1c5f3d6ff9b3838fffbc60c3e6ae9836ec187ac43eee872576648795bbb070801056487ffd330609b10ad8856dc3aee1777067b827dd4e8a87256601aed95e1e208190f1b6660f2e064ea8f4c1c20043ffe17017e818565be3071fe7059b87a3d1d060b2f0b9b85f3c2a5e9e82ff41c7ffc2efeb7fd067f67a0e3ffe172f5bfe878bb9d0717cf533e63a0e3ffe173f046f822fc167e0c77055fa8c0b8d0708736cf293aa52e060b2f0be7b19f43eda0aed0ee7828bc185eaa257ae2b3d142aae0c197e4160a0e13da172efe41c21cc168ae4e1232f830bdbd8a3bf150e285e84ac2e09530aa9828bc82be089b0eb985b2c1336b4ed04e7a3c0c6c02d703678187d0c2d9e17a51bcb85f142a4a0b2505678274c3a6608d3227785c8c3b06c744e781c89ec3d9d8f03a39fb4dc5f422082eeb81d8f3c6d459703fe8187f3bce07157105518214c11360c9b0f4d875cc2ee61ef30b658772c151609f90efc8312461b608096fe068c0fda06c67ce181fa794ae36fffcfe81e1c942aae158d0ff3a9b93da070801056487ab55406091704db8297c2b92169f4392b679411ae0b5f053c8563411da16ed0ef6aaa44173e1d9f060787bd44cda3ced04f48258474ca1f2b0455832ac15561d730bb9823cc15e61573053585dac1836160b0645a78150bea09e505a882a0412e24e4149016a80fa4060a7979016280f4e8a0876f901ca2c5cc821fcee901ef00c3f9d9203840082d743f861e310ea095cc5fc49bc03ecf28ce250e4acc030ff3a500b980708010564826c42b629fb534af6500e2e5e1ded0ffb8555c13d2e96cfc01c773c2e5ed41d04b9b800d518a896d052282314158a09cf7a0e87b3bc0071ff70b62b25b3800717cf059bbfff7c3fa5ccf0b9bb1ff42a5e08176bfe823fc167eb7fd84f6a99f3affba7fd5fbe82cbd0cf9a7fd8f56a0bf38ffbcbfd064b822fc157e0b3f0b5fa99f523fafe64e5fec5cbd13faa5fd61fe87dfc11fee3fd8b87857b54cf9c3fdfefe87ab519f9fdfddfbea37f4111ee0fd0bd087b85bb620836c6fee19f55efa0c8f0bd087b85bb620a36d2fec5b2414521797062b82f9c2bdacf7d0bd087b85bb6209e6c4fee47f4102e0b2f0a97a99f323fb1ead667e787f610e60ae504f282f94638a099b0acd875cc2ee6170b0fc5825ac3e36172f0b9b82004159292fd064ba8bf43d5a08ed181285bb43a7ebe590a9f91b3d0782)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc7138517830bd6c5a9702dd89e2c4d0ec60abf0647827b5f64617fec589c7ee410f20c79053c857943bca1d65047285b943f9e09ed057687db45162092f059785cbc159e16cf3a5587fdc145e0c2f060c929ac6c02c2135409b3e045a7a0a3b049d8596c2eb609bb0f43bd84c63f60aeb1d2aa610c2ee61ecf04a5830ac2a4a0c950bd2a404c139df613856485b2482be2e3d044d87a6c3ae61ef30b65820ac1516428b738187b3c2af21525064a8a4f42f4a162904e7878a56025c2138400a904c82be2e3d6eec8d56c19361e9b0bb987bcc2c960a8b214598f3c2c821698d209cc7ec15d63a554c2185dcc6d46094b0615a404b502717a11b2a90a2c63f67e9ed809c7f242dc68accc809c5b8d5839e0138ef6857b57fc61f3f1738a5c0b7fc7d9e50b9777f8e3fce152f0b1787a3c2e6e1fff0f17a9f8c102e0b2f1458a1d8b4fc717d1060c8205c3b9e0bcf0597a1d8c3f720879063c857943aca08e50b7285f3c3a5edde30fe7abdf5c586e5e329e77778fb3cab5e30b9785c54102a16c554f18bfbb6bc7d9e50b97825cd0199e5e385e7ae38c148a0d15058a85c54102a1e8f0b9baa78e102ec1e30a9793aa5c3c6d763053c82f5bc3c70b2f1458a6d8b83c717d10b1793aa42a5e1dcf0be7adb8c3e6a0b2f7db1821e53079b6e38fe7b6794125e172f056282cbdf6c60879063c857943bca1d65047287b3c159e16cf5bb285eb5fb0a0a2f427182a35d9c609bb0b2d8309d975ae3e4f671c5b2519c609d1137c6338e180216c965d6a32942b220b910fc0bd7b42c5184e39801822359759b8e3f7b1821e418f21e8f0a97858bc3ffe1e2f0b9b8205dbec6d9e50b97825cc3b9e28b10597adfb3bec71fcf0597bc8f3dec71e8f0a9782cbc2e6e4ea9040ba1d8baec71fff04cb82ddc2efe08ff43b1c58bdf6c7168f0e9787f9d36c7092f0ee7a7a8c3e6a0b3756b182f3d2d46d9e517f785cbc12e60a8d0ffb820643bdaac450be8a02b35ac7158905e7a358f2d46d9e505fe8b19418061ffd067582bac2dd61eeb04f5875cc2ee608f3057987bcc13e6170b0ec58292c2b96092b0f95831ac3a3615f30fc58252c1856096b0f458766c139616f31df88c7147de217cf0b97825cd5f46a04d6fd187ab42b6a0c6d453185f4598898a638aa9aa314145edba30aabbf614102a08c50562b9cb4139e1ecf4166b6e343ab61d270f33b618c2fcad67d05528574c2d9e09d36cec85e7497d208e6ec31c2b2412a6155304b282094184a1fc9046985fc43a661f8904e9823e410c60a8505b18314bbf4776b7460e991adb745afa38522855942a8a1e456dd185eb537460c2f0b76b35f4111aac450be8b02b3b747fea3051766e8e151a08010564b768cee96a5a304b8859c412b20a810fe4828d42f6a17210aa68f853bb4708010ec483025534633a5054087a642caa1f410bda87f34e3ada5a3840082b24ee9609710b3882a043f920cd116436a68e10021d8906048ce9415021655044885ed52aa21fcd05d182333fd47) (ReplayFast.packedGroup 1 0x2d1e0b370ae7b7f8c3d5a1e8f040b85cdc2c5e17cf0a97874bc3ffe1e2f05e787f9c3b9ee0135d8987cd57fc608ed0b7687fdc125ec713059785b951ac5))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 79, 90, 111, 113, 168, 193, 206, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 221).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h79, h90, h111, h113, h168, h193, h206, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b55 b56 b84 b96 b103 b110
