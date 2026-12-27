import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 40134925950983) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109776551452418818180))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 24740957888517)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114908697059465))) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004465157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 30238650327047) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 118208171548823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866717090412655427718) (leaf 101715094462613)))))) (.fork (.fork (.fork (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 1812094987) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 26940786663461) (.fork (leaf 22542605918217) (leaf 26940786663433)))) (.fork (.fork (leaf 57727649128487) (.fork (leaf 26940786647049) (leaf 57727649128485))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))))) (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128105521160329) (.fork (leaf 128154696961127348041973896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 130303739125901) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61026184060943) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (leaf 61026049810471) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131403384971407) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 132504104607919) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 64325255864341))))) (.fork (.fork (.fork (leaf 64325524299813) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 131781917195878797998850196) (leaf 1499191))) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 65425170161715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (leaf 35738356211759)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943860034904130))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))))) (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57730333745223))) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 48933703852041) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 128107132035269) (.fork (leaf 128106595131529) (leaf 128107668971721)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 59929625468997)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306960629901))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 117112149942421))) (.fork (leaf 134704470319253) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106488855) (.fork (leaf 65426915254295) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 66526963769417) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 70925010280529))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 141303419363561)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028053) (leaf 136905641205973))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 136905775440087) (.fork (leaf 140204310323415) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775456441) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8255332459)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358904001))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4292877) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276503) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4260159))) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4325721))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4227429))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4211047))) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4473257) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4522425) (.fork (leaf 4424133) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493))) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (leaf 1531915)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 117659824472116)) (.fork (leaf 12080341044) (leaf 14698315828))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 37984780302)))))) (.fork (.fork (.fork (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38924746820))) (.fork (leaf 39058980934) (.fork (leaf 39327498320) (leaf 39461732434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 39730249820) (leaf 39864483934))) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 40401535092))))) (.fork (.fork (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046837))) (.fork (leaf 5046879) (.fork (leaf 5128759) (leaf 5128809)))) (.fork (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599))) (.fork (leaf 44162933309) (.fork (leaf 5456529) (leaf 44834103871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5472915) (.fork (leaf 5538459) (leaf 5554845))) (.fork (leaf 5620389) (.fork (leaf 5636775) (leaf 5702319)))) (.fork (.fork (leaf 5718705) (.fork (leaf 46981849669) (leaf 5784249))) (.fork (leaf 47653020231) (.fork (leaf 5817021) (leaf 47787254343))))) (.fork (.fork (.fork (leaf 5866179) (.fork (leaf 5898951) (leaf 5915337))) (.fork (leaf 48861127243) (.fork (leaf 5980881) (leaf 5997267)))) (.fork (.fork (leaf 49666531917) (.fork (leaf 6062811) (leaf 6079197))) (.fork (leaf 6144741) (.fork (leaf 50471936591) (leaf 6161127)))))) (.fork (.fork (.fork (.fork (leaf 6226671) (.fork (leaf 51143107153) (leaf 6243057))) (.fork (leaf 51277341265) (.fork (leaf 6308601) (leaf 51814277715)))) (.fork (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373))) (.fork (leaf 6267475) (.fork (leaf 6390531) (leaf 6406917))))) (.fork (.fork (.fork (leaf 6423303) (.fork (leaf 53156618839) (leaf 6488847))) (.fork (leaf 53290852951) (.fork (leaf 6505233) (leaf 6431319)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6587163) (leaf 6513241))) (.fork (.fork (leaf 6669093) (leaf 6595163)) (.fork (leaf 6677085) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff96ed9c938856e325a9962109e40700071d01d181e5c0f32479b63c3850723ffcb76ce49c42b702b6cc956652f07cb03e5c1c36070e0395039580ea40f3307a783e0c1f1c0f8f128023d890f78e54e4a0da28391ffe5bb6462d1927112a604ea32a7a284c142e050e084a2162019048c8343212321d87ea863006318319818d604ec064d83458197c0d2a067e01a401e2ec7674debd05992e0654987ff96ed918b4649c68c88f6e850723ffcb76c8604062d17e4cc938856c056d992d40a280512027703c0dca6e08771456960a61e4c3ffcb76c8604062d17e4cc938856e21f30f03b27e994a0ca528deb070301c43278d947f292c1c701e3e0f37c9e3651c328c21be01c54074803aa64d282f501cb01ea7939a1c2e072807a583e4b26956ed9bf26649c42b7192d4ca0a650d3273238fc1cd6dec10f3d5bb66fc9992710adc64b5072d01cf1bd823d8eb76cdf93324e215b8c96a045a071337b0472156ed9bf26649c42b7192d4172c070c072901d401e5e07c82f8e8f5faddb392710adc64e6470d03829b76c8604324e215b00aad1d92b76ce49c42b7192d4c9ba8dff074703cac0f39861ab76cdf93324e215b8c96a64d246f501be01c2e0e1f2f8e8704b25a9932d0e2c0e9b075103aa8c0cb92bec96a64c5326123e1c1cf4e065c23f64b5039318197259d92d4c97e6065c9715bb66fc9992710adc64b507bf97c743d7592d4c23e0e76c95f0fff2e1307c287ff81c981cace09f1c4f5bb6724e215b8c27d7eea1ffe5bb66fc9992710adc092306f9038ac1d160e9a074f83a8d1d4e0e5f6f608e92820022c791ffe646844098248c092409260493812501bde0df2038a038ac1d140e8b03a603a681d3c0e9f0751a3a981d4e059230d483a49139c0a0e6ddb34b7c0e7c8b7f0553191ac1cbe84d22ddb2181018b45f93323828b78a2d8842eaf4b5bb6462d17e4c0e948aabb3f3050e084a253c04af41001141c8b1e47ff96ed9bf2664344517814601c060e06038f038fc0e90078e078f81e881e8c0f4a07a583d3d1ea40f53020201018c352079e722303ad913460aa62979a78d928104246b76c84ea05bf82a98b76c8c5a0535a19a119a6866a4318031980c680c82068d833dc1a341094a49704724507218311ffe5bb6462d18f0508f004f204f30279c13d40dfe0380038dc1c740746079501e581e5c0f3243cd03cd811d60c1e31e1a29889f748953027502dfc0e688922026918f410a1c0aa631f0b8fed51728c5f4635218c018d60d16067f030491826e40145f1813b877b42839163cdbb64597a17f009d81e120800dbb6462d07318c7d863f204b1274a43922724ab76c8c5a0328266a918d60cd6314d0b1e6ddb231683044866a466b218d018d60d1a032806f44609d7e4c0f248aab0f3096d51c3e80ecb5779a319818ec0caa034318f49111c885f37ff0b1e47ffa8d0addb23168bf26615a2c8a363040f24842e0b192798437ce9be970dcdecdafc997c7479143ffcb76ce3a707cb0386c0e1c072a079983e0c0f840f8e073bb8ebd143404ea07613864cc2a43d8ac3de90944a0ea28391ffe5bb6462d110266f442839163c860c6ddb2181018b45f932e1318dd916540b9605cb8173017340b9b0611838580e180e4f072901d401e5e07c8059101838a3c861a907b5a3d7d0e7484d2291b02aac12441d53075fa7984a40e04ea05bf96d51c3e80ed771bc218c019041094a4e55bb6462d520d858f21831c67c85ea0308038780e200e57072d01d501e6e0f92059182c98c3520f63439e22839b76c8c5a04e70631d33540d16468ba34690c600c63031a0317c19040666033504250c2b40f6f426902839b76cdf9331a02254c16fe28b9049102aac3cc20aa62daa229c9c3e80a42476da1338e48d7e4ca46c3b0e08e4860c718822bac0aec07080709839280e4c0e9b079583dfc1f0e61a903d7239c9139c0a0e426902839b76c8c5a2fc993c0512a6631330ad016310f68867a467ba2aac0c600c6604910798418be0cfa064f01a30b6a8a8b930fa5d2caddb231680a1d687ac5dc63030735039e81c4e0e76037b038980e605fba70329856821078552c5e48dff038e038ec1d1c079803ce02738141cdbb6462d187bd212884d2241997e4cbb123c8ec5d48e1f03961819709f4239911f60e2206f722738c3de848c048d0246c14260a17028718b790df00df307156065b16d18acd08b40deac0cb04726fc9810f81bd60e1a1421023c9190e8c6b034818aec1c1ee2bf45558798450a89eee03532353d1bec8d2f034d0bc711b640d96043b8405e4dcd6ed90c080c5a24db0706addb23168886044620997838290aac447eacb50400423922839bf2662253032a21f810fe044004410385c0804080a30d4813480e08e2293126b8a780df4d236c4bf5f9304a9989e9085c1632469721a611a668d2f069901a680de006c206bd01bb8200c625f460d36ed918b45f93055596d51c3720df744b5189701bf49ecb061ba311c345c1a4944b1269151284c57eb76c8604062d17e4cc4be8a83055596290a7f89e612cf502c080a5062276d0495cbd19c48ce34609a18c018c60ccb033c019e82122868e0f818a428705a2a9cc4278962b76c8c5a2922b61556f256ed918b4622746712338d0c600c6306910339819f6068e88d30a0e458f36ed918b4146a037d213b809d80dfa46fe2797c3ca08d16468ba18c018c60c7e032f033e818f60cba046901180c458e23104af2272d126c78c6163cdbb644ab0129048d41372163c9579175e0962addb22dfef0d42c080a502a7a080084724507222d8116e045c0394186a409a40e4244ef96ed91c5c8b7f310a22aac3cc38806c4101c8ab76c8c5a033a233a90c600c63068b0348819f6068e22350c12850736ed918b404ee0276038cd880038da141cdbb6462d17e4cb6a8e1f4038c213b809d80e33471b21260a7c94f9eb76c86042fc995c35c37258ca08008472450722c791ffe5bb6430203168bf265df430d3a10f810fe088206f501be01bfe0e12070b8386d1c3e04020475186a40e08e15a0705a1348a46c587c455581be9085c0b7f2c2a037dd1766089630d62266c0df89e796cf502edc0bc00bc229f6a7a480c601e610671033e8394ad9fb153f5bb6430217e4c1a5c8d33469781a680d9c0dbf06e38366c0ddc1006b2715bb6462d02a9aeebd7e4c14c57b321ffe614530cfa37cc1d1c074e03a9384f8398428391ffe6190038703ccc0f84619307b12289cb76c8c5a2f68a500853116ed918b5603e1834dc2630c5218681c34613e1ced617c70621860cc30ae14c1e47613e0713dfba847337e4c11f60e0a70a396ed918b5854211cc8a0e6ddb23168bf26616630b52268cc2e288fb30a88e0aafc9985b51c765cae1e475f93309f0389efdc57e4c0eb88df603ad614db0ad185880eb461461d7508e6450736ed90c080c5a04d19855d11f76876b76c8c5a0541d8c2b0a9984f8c29e60a41cdf0aa6b3eb28b4bda15bbb28bf8706addb2316afb6438bef6642839bf260e3b03cc0134ae774a10adddc420f052430691ffe06180619038881f2e8e7a440122c7dc23e892a0495812580e2c0ea2075502839b76ce1280749a15b8c25a89a318e30e7eaaf02254cb76c8c5a0998587c850736ed918b40a620269021dcb09ac74542753155860d3827cc1fa8c2f308022a0c507e5bb6430203168bf26611103d9215bacf242b980aa80a43050736ed918b45f930491021dc515a13e92c26a29e91e0c8adb04e995b207bdd6ed918b45bc90f710b1f460d36ed918b460e142e702e78508a60f32de487b6addb22a0cc1ca07b042b71839c0ec08aab2ddb2181018b45f93acb95bb6462d56e482aa02839bf260877b14b0a0e70651834c144e60db0a3560d0addb2181018b45f9302b7163081d74d65db09b5bb644a990fd8b76c8c5a306594e30ace43d6abf277c76bf260a8330632298af8ec283909a5830ab76c8c5ac1795bb6462d182a112a604ea305da15bab71c91e8141cdbb6430203168bf265a1442b602b6cbc2c89220ea9878603cc25b54426701da10a2404eebbff5f93305201d71b34954eeb76c8604062d015b815576852100488e6450736ed90c080c5a2fc9822e811760e53072d9820c1c5e89a330468390d0adc565db2295bb6462d17e4c14c40ae602e4021e82966d4fa28c8d914addb2254c09d40a0e6ddb2181018b45f93026902488c0e60e4342b7159c8b10059641c8d5bb6462d17e4c10ee055605731645129408adb06ab321011a5e54fa46d91017840122399141cdf9302460284c142e0a1a02870425119048c83432123219190e86300631831980c680c6b03250326c0cd00d16065f0338c1a540632067e033680d2060274208022e811760e53072d8205c08f40e274269050d9b7640e43443b8155815cc14a046ab2355d0d58b1d30697834c80d340db206ed0351c1a9e0dca0803066cd41dc2839163e8c1a6ddb37e4cc0088b3702e702e780ba00b32073b2a114c00c89532dd901ec115cc087702ab1802d15b60f7745150144809dc05e86c5247bc850736ed918b4440902770f0285072277c3b042839163e8c1a6fec2167017b605ee05ef039e9507e42c96ddb37e4cb76407b24573021dc0aac5fdd456d816280b100f7b62c9a1a681a9e08b2444d17f8515060a4314568150014f48a4f153d5bb6430203168a31e1ee2141cdbb6462d1102409dc3c1a141cdbb6462d17eddb7641bd72fdd37f19bf9c440950790588050736ed918b404ee027603a19b8c01d12141cdbb6462d17e4cbd985fbc42c4013b032aadc601e1d5bb6462d2f4fafc981cc0bd8a39bab76c8604062d17e4c51685faa073121cc0a46c0e6f69d51252188ed1162141cdfa744ef8e7eafc997e9114c5765ebf3c5bb6462d14e3028d448231d755bb66fc982a0cbf32856eb3455bb6462d17e500eb88aa687cb5236440122c7d1ffe0a2e028d028d8146e0b3a03810381c1c7c0720074783c780f200f4703d201e981e9c07a843d503d580818059a2fbcb7cec39b4283909a45bb6430203168bedc0f3e42b71679d15060aa7a26d5f6a2fb587368541d17f85735f69a88bdbb6850736ed918b405560491021dcb13e8a7a456d8364d0d948d9647a1a34bc1a64069a2481b59a41ab60d6f06bf0353c16ec0eb7445924fa4293c0efa449f814480f0cdf464c5b17d11099c3b3eb76cd18a0f4108e64c5b0444c1d9e88fd424c013e008a442ad1dcd0a0e45098285c1434050e177aa3209190686424643a18c018c60c6606358326c1a2c0cbe0695033f00d2013e9077d2921db76c8c5a2204a6f5c0b10149e2e3007868239228390c18dbb6462d17b3108f009e6027a027a81c6e0e8a03c701e580f3409ce2f6f212300a1c07344573013480aac087709f483bd928d40eb36f6fa2b6cbde0901746d92bb5009d80d2f0765a1e110d4c0bfa0459abee9110c0c6606552de4858f36ed918b41f3353b5822181d96849816f22329d195486300633033e819762fba52a41a21aecf8f27850736ed9bdac856c056d81cd11e4e84d2bb410a0e6ddb231680e6884d2043bd914addb2316808796452099c3b2e163cdec12f62a16581c2c0e4f0841dd97872f81bd81c4c1083bb130ae6084182c79bd748596070b0393eecbc100108e4dbb66f21212301234091b05098285c1434050e2f2597a0d101c080f043f021fc08800882070f010081014087702ab0798427d259e806fd251a80df4de8e480babb501bee849816f22329d0ca886300631833e818e4064e043114e38d70952504ed60bd24707237dd176e0b0216f221541207c329e08008472458f379cd09240494038a0201c11e48c8249f4818c00e848c7a032e011804d9c100108e48a0e6ecba2048116c08b7022e0395c10ee055628fc0798427d207224719b798413be38ba12a65e5e2ece0e47addb22b6cbca21ae10f9829dac17a68886038c22e88bb70903369fa9bd7850736ed918b40b762200013b071b411c90c188aeb02bb02bb815de074c03d103e1ae86411c90c18de3a457581c200e9807a207c35d2aaf1aa100108100812072bdda6820036ed918b45e1b44a997898bb1288130753021dc0aac589f68fc02b6cbb383a5e0800dbb6462d0203c1c3c087702ab1627da3f00adb2ece0e0eaf0ca51a837d57625b4308aa3b3f10a0e6ddb2181018b45df8038203d6da718c40d05558754c3c3009220f3096d5116ec0512027706555bbfe076861c1a10bac9f42c7db76c860405d995c35316ca018b6e305560841974d9a3f0382e08008472450723ffc08b4045c023b037ac1c54071c071f0392c0e50072a43960201808e85db0071721348b76cddb12ed91204c1c84872245bf82a98bbaa389a3a281fe3b0a10a0e6ddb2181018b40aab049107984b6a8ddc64217058c9b0a80d2e4699b655438c56ed90c080c5a2b868527827d20718471b238cd093004f80f282c63917c54f9ab76c8c5a2922a12601a2e94f9a7cf0a62bb4d5dacb76d0a0e6ddb2268cbb54856e2ed30e42addb23168aa58d236bb310e26457316ed9bb368adb0723a51a8bb388554142651f5843bd04aaddb23168a3f367ea0aa41c8a163c860c6ddb23168bb128b2b05cb8173017340b9b061183cbca3c851f91ed70400458f374d9145e0a32078f81e881ea404040203174dcba9c0e6b6ddb2181018b40ae62eb8a2a0c0aa859c0542602b6ca3ea3d0a1e7e89ce050736ed918b4055604910798427d2077c42a90de25aa760b76080ba3ad91b6486da46dbabb501a5e069a069d03b3909d806a606af01a70099c0f0b52f1a21895e468adb21708f42850d014383c6c8e6b4641215580c6051f80f3084fa40c700c9b066d83cfd0aa40862123422dd80b901017475b2bb5027be258e10ee39ae08e4860c6e7722bac0aec0aee057783cac1f0c5d0cba55076a4267202e873922b98a3f207b444e7021dc141cdbb6430203168ba32055604910b9d827d25565456ddcef8507217200ebc85140277013b01e24dbb6462d173bd15b61bb445fd2f39858f36ed918b4048c050d039c915cc0556043b84fa4a3f00efe43da21548b9de8adb058b219e919ec8cf743180318c18cc0674067d019b80d1818662a088b2fa1708f73858f21831b76c8c5a2e5722f5817ae0bda079b82c8c164c51f907b7b734512360a17050d042510e788c82431804fa418f4065c0a07a1e09136c84da424d046084e701558b76cdcbd02a9154ec0e788ae62e6222b6c1ef4887709f4b8f9823936ed918b418c7468b21a310c608bbab76c8c5a05bb01720202e8c0f4761a345d18c60cba039e24fa40f04a989176a0edbae2fa290c0aa85c8e2e53a2b981cd547e2b94ac731a3f108e6460d250a4a3f089eb04f701d6908780a7f4dd887c381b2686ca4366234bc1a640d3a0697036c81ade0d7e06bb14c3acd0d47e11cd48802450722b98124408772e358405c46469bb10f8707ccd1b2688b244430225811240d2f044d01d991a5c04ce0411a4fa411460ef74771a28a809d80bd245e9a3c29176e0ba2714d080246d9236dd1a5e0d3a03530364c0d3808b344592760c53d541663b3c1558b8925c522e2c039bdb76c8c5aa2ff5bb6462d021dcb178d31042a90f26addb231680ad80adb28c894ea91e4c146a043bd680addb2316809180a1a084a2321d18d606902e1c215b015b6519129d523c981ece887709f4c2e1addb23168b860c4302204926e01cde93e91df95bb6462d170ac1cdec47e91e15bb6462d051a81d74c47e937108e6460d36ed918b40aea02bc02bcc0af40c36070901c281c960e4e074d01d381e540f4603d201f001f0407c407c5030a8b7dc8a17050d042511ce68c824641a1909190e863006318319818d60d07068b0348819d40ce7067e01a40155c5bf2453116fac1ed4c9b868c8911a888611116b76c8c5a07af215ba41ac28391ce684d2b7cd5bb6430202b9814860554b7af5bb6430203168b7908a62057316f6d154605542981346407b556ed90c085bcc452196f451a5e0d2e06d9044d8202f4c06b76c8604036701b480dcc8c92b76c8c5a07b5346468bfd6ed90c080c5a07af215b8b77cd53b455182a9cb4283daab76c8c5a2b720ebeaddb2181018b40a8302aa5999adda2a2ec711c3ffcb7613faa5dee858ab6250a0e6d8522988b64c0f3a07cd81f181f160f9a039703e4c0f940f57079d81eb01cbc0756038903aac1cf68a2a0999a283912a604d2049116e151234091b050d014382128da0d4641219090b140630063301928193606680319033f2d8942839163e89ce05118144809d804ee141d23c6db6de84ce076f36dc115561d530f0c16d51ae3298b64437016a049fd3ecc7b9411c90c18afa421fa16ca118cc065206550199019e60cf7068f0a1200f7c85702da9823c913e45b48028824ab4140404b4061336d501ee499f4b43f0aaba455060c42800144151aa09f3076f23099b65205840ea602a9858d4183113e405104956828081de684b4061321870b66884b6147ba67d05bc8842e07b92221815561dcd21ac08b3858fa3b79b6520f7245558225817661d530f3ca25f90b50b1fa15073c3a0c640c9e87dd0a0e4eef8bb151434050e147286e28370a49c04aa781cf01cd60e5f0739042511904864243180319887e0930e08008b1e545c8bbcc37a42ef104b1293344b1c283960341ac72d2803ce81f360f8b07cd01cb81f2607ca07ab83cec0f580e5e07b321c481d560e7b457301001141c84d204910155810ee5a1228fc0798427d20f724783b6a4db5968a17050d0143821288c824321218c018cc0c9b0653819d80c640ade67ae03b79b59a8b76145c212603406895e42760211c1e36840a44a1820989f4451a8b4ae3b1a141cd9f76a9d8274809d80f1b6d59896d04ed61ae10f8702f4d17a48ede45d1013383e880ef34822a53550ddc8d2f034d034ccd58c2dd8202e8db246d9a1b691b6eaed40697834c80d340d3a076f234ec0d4c0d5606b70364c0da406aa06af01a70099c04f8024c022c9855a0ef35e220228c08a414a058ff88de8507369ccb3eed80144e9014280a180a1e088726e5d1a368d1f45bb0405d0c60063406d921b695da80ca70653034bc0d340ede427601a981abc0498078da7bf5855a088627790a0e450b828680a1c10944641218c019360ca70999a13b01e36da5745bb0405d1b6486da576a034bc0d340ede43530357809301efd44af2221812864fa24ed61f334d7083b79110c0bd3424c1e0a8507231785d8a848c048d0246c1434050e0f0b1684cb486857205738e6e8507275c452ae954f039a011c9141c8b8e0d768553c1c4e0e26039b039c809a4055604792a29513b424c34d70832091cce8bd343180326c194e1b16421706e852abe1f2203992398d1286049845bf4ef71dbd0aa65e330df2070301c400e0c8aabb3dd0df2071583a3ca6161cfa150767763eea3ceeb4145a0c128a2806d171cb96a5e3611caa3f029571ecd28ba1cbd0b1e458fa34591a2e863006318338819f4065429fc817a1176e05b40823a7facc4fd45fc391567483a5547e16f7526f0a6223b1a1ffe0e02071d83a380f2007982aaf8f3384012207c1c3459a50e0d0aa60382347e179941e400f408aabb3bb580142171677c0ec4a849880b09532b2ec407820022c79b38088130249024981be40e2b074783a68139c51f8074935ec9085c5236039f22dfc09608c9b464f2327d0c600c66031a0346c19ee0d1a0553524b820022c79b3588a2e0517814601c0c0e3f07a3166cda5dcd1f80553079e84e7147e00f3c8aa61231029ad16ed5556b34a8e0703d21669cb2d83cfab22888770e6d09ceb3330aa60721d236a91b075c850721450145409db0459222cd3d468892482d08e6460d365d10af00af302bd01c281c9c0c2a2cc0a290cb304598b443b8e73aaa2a405d1b648d2f036701b480dcc05484a670e7385730e73850723d79b2ea0ebe4739a2488b2ac5977076b2133ab27c22583de09222154d54eeb2c859682cb5965b5a46c8e436b2ed8bc83ae3597ec5e565a41c5f47e2087962f21becd65b546d210f2b2d4254cb24c8b762cacb5b8c1c14901746d9234bc0d4c28541bdd59322ca7b62f1085ca1261a5e069a0367036fc1b8e0d9bb2710e432c5e210b81cdc96324f30834b91a668d2f034d01b381b7e0dc706cd964e00ed084ce0f7a231980c840652065503479255c2c7d1766520942f4229280b68172a202ea50506d9236dd337c0d2f069d01a980d3825a86c5e221dc713c519cb234591e2b718390caf648e6e68fb16328705355e5085c0aa645f1591746f7221dea7d4b81d48b88877b1070472430623ffcb17889e604f3813d01c740e8a03a303c781e5c0f32479b145f90c0858c12c7a22a0ca46c53fc68fc03acd1e4484ea055302839321484ce0765a1cd112455c66141c8b1e43c922738b1840f225c51163690b9050440793a2c081636867a467ba18c018cc0672033a033e80d180aae0c3302cbd88828bfa460d0eb3439a22839163c892209f493a601dec8ecb42670126051aa9bee066321991631c8630063302f8c19f40c9e17dd22cbd0b64257a154f410215460556055583c89a0801e4a163e8c1a47ff9627d166c0b3702e702e781ca60e9f07c7adcbdb1588aa30555944d83db42839b14c07b664bb344d992aa79d6141c9e7546e3a372d1a5e0d3a035457168401223991ffe587c420802088117408bb06f5038ac1cac8e5b2c40162050c0858826b12b6215154c0e43480ba36c91a5e0d560713a2b98a504519c51b6a3231c4f517f1c8d2ec51cbd0aa302ab02aacaacc390e0800847247ff96135101c087e022001be00e040e1b470f8bde50c08586c455182aae9ea561a8a2fe382e141cd23629fe347e00df48b76027501bd912441e612b86837dd099c04ee0276037e91bf88498027c0794112de91821a2f04ce055307f8c3de41cfc0e902421e925c3ffcb0020f97075181d480f50580243021603d14c458112c09a290c515a5839076127a784a260a7f457325008275028391ffe0e77449102b9827d20a7f453d23c0d16ec0a4f2c1381ef187928512044b10c3c459c1831a48a8d164318032cc0ce40674067d0344c1a360aae29832306c13e60be2058106198ad9c056244d3b19387ff945fc7b742a8c15554e6e1ffe0f62450723ffcb00884ea05bf839dd09d843f561c30f17850723ffe4d9c3ffe7f542c7daf6451772bfd95fe516753fae163e859c636309ce2bdb8bb14af680ec66be183d990aac51f807b929450458022de090fa19e919ec867c43180318c18d60ca2068d8195019740cca073da283912441e61057304fa41e0e84ec078db5f384ed61f334d8c02f4d1dbc888605d101338819c100116ec1017576a03b79099c28f7554a21260104e440112bd0a0e45311204c1ee48aab29fe239ed12441e612b8683b7952cca3de141c87564278566faa9db48d928a41001163c86042bc1a248c092409260493812501d1e0ea702c902738141cd78f074922a98aa5855f4439f2397d124404ee027615e611556f02a141c84ee027601d0978148a832b8c839fd099d49620aac51f803a52154845bc552c2afa21cf916ec101744af2bb5117ed59f0af00d130acdf0802458fb5ce50a340a36051b83d58a22e0a0e6bae83d0d0e6c892202b80921daede56e31e7d08e66481a29e916ec0d9346cb234bc0d340d5b036a0353c1164c91b03d02444c11fa8913048b0ad2ab9da2a980aa40f3e43d022399141c8736449102b9814f48d9346cb234bc0d340d5b06a7822cd1164911309f48225811fa8efa4767a114809f00ee644ef813b013340eb743c32c792b85556e516ed5a12141cd72e6b98145fc0f70553b455303d690b91559ea23b48daad98304a141cd6be454195b88adcc564e69fe22a9816ec075c427501450ae320768473735c503cc213e9077db0db4ae143d6e1766570d45e3a48b86970356cde0c28391cdc9e611234b5c340ed0d70a32a508962b83a63d4459c13380930433bae030b1f45d995bb90bd08a4a02da189f858f21338093004f818e5030491a2c8d1743180318c19660672033a033e8197409a70557061984a902cbe112c08b34353235391a5e0d3206cd0367a904c1d890f6484ea05535444a8fc2a2b40ec484ea052187c80adb48ae61cf50a0e48a7a29e916ec0a4f073d24fa41e0cd6c807bda2c084e2a9e5045fd034590c600672033a1bef855f90cb514b60bb3044b022cd0d4c8d2f06cd02a0ab1bd59fd14c4517f03dc03ae909d40e6f4507224883cc20ae62b4022c08886013e9077e35a8116ec1bd74d7089dac3e668bd36a492b7a419f4b8a4444302e880c61125a08008472450722c79acd004ec0787a794117f40d16468ba18c018c60672033a033e819740aae0c3301589158e8b2f44258233c126c0be3020527564479491d4a4940c126afe0c13a8250f67ab3903d6952ce3aea154605560555944d8ab740f5a43dc01e80aa7628f61d750a83289b22a9e83ac2009163e892a0495812581d5557820b91240e18be86324635218c018cc0c6b068b0347819fd116e085c0aa6a6110aa6a7ed0aa629fb564e8401223991ffe081e040f823ec11f80e1a038723888ac9237da09d50e76ac7c8e1a1421037b9ac909e6151a50df6427515510ab72a8544353234bc1b641017145e0e0a858fa3069ac4a85ce05cf0394cac5c39da10048d2e06ad896f110468d4e4449034c81b3c2a4a141c8a270515017a11b8e8dcb4697834e80d507616139c0802447335819117408bb022f020681c4e8a0e458fa1348ab728b76123a9492818268c1245f9157f00e4885700a50235591a5e0d8f036a036c80ad4901705b58a5f850721348ab72d53b05bb147e0454055fb29250bd3c73742c0a7f2c283951784385073130b7109dc1e500eb10802458fb5014ab7289230495024ac092c092e06f9838a80e2c0e8e03a403a6c0e9c081b2add357811557577e604a39fa1834896646b9a1ae91a5e069a03520356c1b160dda06a783728200c0bd345e92bc84176605d803a0230dd188e0bc2062983a0d133418ae045924130114e84e6048581d11236809ff0288267804628331aa26c3a5a10048b1f6abfa28b80a340a36051b8381c1c7c0720074781e401e8e07a40207156a0a26c1e8218348a8305559561114f68d9346cb234bc0d340d5b036a037681a9e0dca080302f4d17a4af2102ec02edc186e8bc20629062b81164904c044d02b5c1e868b02058da19e90c600cd70671015002a843cf9a4ce07364a350a2f075bc2399aaec88fb047e037aca7068aab0f9da7984de5c2399aaca845a023e023e81c560e3f03931446daa88556a289b0e46aab40a2f0721d53e8713c277d703d4100723555550e380e8b078f83cacaabc53110eb50e6a450724fa4a4942475077ba6f5c3ca004ec1e1508e6460d354e915d405780579815e81c960e9a07a3030a8aa760ebe6a9e22988a604d3031ce70c5f4319231a90c600c660635819e81a2d5246a8883d7a12a74c2ea96055262a95954c90f3cd53344a9d407aa498eb68507354b0aa5a874242770e5fa9fe544884a9d40c83a601e880f5cd3fc282007b485073548112a654072a062276c77f411c90c18d4d62a81a2bac0aec0aef03a601d793806867a467b233dd5e72863006318319819c4066e0f9aa39c9163cd5040cc622d0c168e54fa02a207b4aa180b1e8200353fd081053fca8110a0e6a7b953e1a9f404ee1df905540a33a32382ab2e07820022839163c8a83289b261a445bc049204930249c100e080b02ca145801d2e8adf090fa33d918c6065402ab06b844b5e1f0e08030145048180bd34f98239fd70800ba204430972820022c79145e05180519028cc0e3c07a2059394ff01e7e8556090fa19e919ec867c43180318c18d60ce206870346c0cdc0cca2a5e152c47a1418311ffe5306458104269183624fe054f22ef9130c52e90a21549c141d0400458f226a8a85c54432a49228bc1464071e075b3524c0f3cd3fc079fa487d19ec8c63033701558a92a39ae15be1ae10f870145014540bd252e20bd38f30a468855fb8dba9fe3c15a9fe548e868f033f837af492ea8c28a622a4015020a26c0eba4737a2839124424750deb949201ece8ae683530400450722c7909240926049381c50100e080b02ca01d2930d222de28b003a5d15be121f467b2318c0ca8055612d786b843e1c100605e9a90300a280ba2073fae100a7c41001163cd4484249024980e2808070405816500e7c874a4749261a445bc0b7f28b0025791d2e8a12050b0133813360e5f42b807985e11d5020a26c0f5a475d3499d45e411c9163c860c42bb02bbc0e9807a203af2700d5e72867a467ba18c018cc0ce2067d07cd517c60b2f45b1816c02a7411c9163c860c44a99501ca8188aeb057702bbc0e981c03433d233d919ee86300631831980ce80cfa033701a30a7f807b4682001eb9a8220b2f6822061987b9c2c7917c60c1342d002cf82a241001a5ec840829fa144d839141c780f454c2e0800880f021f037a80df00dff038103848a7a88a0e4555828a9c8042e8817661a5d1bef042ea7c51873194f0fff022d01c701c960728039521cb291b418310cf0067a068b01639213a304e13a64f761a2ea30a0d190cba518e1e508507218311ffe53d542f50184018440e1e0388039681f240f9644d1d311825953d08200211c9101c08efa73b0a0e47ff94df0a70653b229e3238e81e648f3604d1d3aca9dfa37a81c560e3f039303948a61e391a10ec53aa11520a2d0a74c87c807ff8387c1d4e0f8707cba1ee1885144aa09e40dff074583c7c1e560f2fa621087629d322b6c1cd60e6f439d5185a9d2210f29c94100108e4a2a429ce2203811de0e16289b0e0b821e539687ff83a8c1f060f8e28978f6e87ff88ae41cec530b1cef0dfe074501e380f2c079267f48f2282b702b6c0f3c07ae038203c881ebe0e9226f48f5a821f037c80e000e06070981c30a61e1c1a141c8a83298694d7d0adc536044d194d88a6e0536e46f7221e87054389d10f4390e163e8c1a69b4217380f6099611ced08e6460d34d850af00af20579d2fea2038e7aa94952d8a232a500850723ffca6ac843e06f5038481c2e0e1b470fd23787ff94d301d460f3207a783e0c1f1c0fff073bb4c22232c283913465320299a88a90a6628aea070981c980e980f7e07c38700da524067a467ba1eb90c600c66062f833e819a61ec648f10700071d03ca81e6d48da4548532c4386039480f914c46a6508df2021e14c2070554c951c560ea7a623043c299094c45a610390ea6101eca172c0e1a072983a7c1e5c0f4b07bf94c491a5c8d2f06e3861890aa853080f6116341ced530da6170f2668c8d13685d998df85072277c73554bd9141c89df1ce724750f63525b8306230990bf4417615cd4c06a2543daa0aa8114f4521a32982b6015b815b60e7347af251080f74887a8bcd52e745072277c735c1e7918b4056e2976948d879fc10b888342a0c21228630293c231382a72130054f54b410ad851922970851a830ff49720b9052de4a350e5fa968a181018b40adb02b714b5c859661fe0878146a128b251b10e7805548cd3146aa4b95285294814b1518ac0c5a02850143014360a1e17c8a172144fd270108008b1e6959a1248124c0e9e04038202c0b280e924884148d80e94a2de0c3494580a0883a5e163c860c695522e5c0b980b9a05cd94790a46c3daea5508a83a255523607ad217200aac043c145f891d4163c8aae282103d9d46228c66067581a3030cc0b2f44e70283988828bfa04eb8f0f8885a558541cd395118b4517d46330190819ee0b1b42c734a18a46c3dbe380811ca163c860c4531148d8a4f48b2e060f939511ede8604062d4fe3a939051aa93b4bc8c086145cea4b88c5a072f944d8737c2c790c18859605cb8173017340b9b271323168a3c852431ed70c5f4319231a90c600c660635819e81a2c0d1e067f07b1a925cbb1473dc91d44540246248f10fff027c0a31d0c60245d467b2318c0ca80cba0685853e109b48be20ba92f3018270d164e79068c9188a31980d180c1257d58c13850722c790c18859605cb8173017364e2647afa1810a46a0ebf44d188bf9185c283912a604ea05bf813481556073a4ea987984a40e52280df4858c9c8042839163e85120276013b80f148780690e8a2e49dba52133c610b1f462fa31890c600c630653832bc394c1c8c076ba1dd9176608960c5b279e50bc0924e194e0688068b07298d0d42ecc112c658e141c8b1f42670266c1dae8776545ea2ecc112c1e7942f00627d0b50051212fd0554122e2941619b47984df4c2839145405120cdf147b85bc69be9226d10174cf1036c91b6e8d2f069d035581ac40d93034e25d1850722a0c139c0a27028a028a80aa40a0e68de83d7d0adc51cc42870bc510e748c8243212277c0c600c66075fa326c0cd00632a32d0a0e68e403afd13be1cea141c8953039d22dfc09dc519343c021338394c9dfe578b0ca7839d211c9141c84ec02770277c0f148780475fb4688a32684ce0e532329d0ca8865643180318c18d60c820663819c051aa85000479215f01116151a0a1c2f1446412320d0c600c630653832bc394c1c8c076bb385c3bb42dfc51721c9139374fb31daf146a0e750604056dc7db82f50387c0e580ea7079b47db8381038f81d1e0f1e03d54de987390397c0dec0e26039a01cf26f4c154a89b43ffe7f742c790c188bd605eb82c8c164c44d61ffe09230751abb14755c33dd18cc0cd31466141011cbe946a0e7d0a0e4257212c145be099b05bb02dfc1cfe8922074123a493cc2b7aa305ac47d14c3a19e918cc063003200339c19d60ce2068702ab81cbe89ce05072420c3078d14445bb02dfc1d248a0e44910155810ee086213b588b7c73fc11c91ffe0c124258225790bf40bfa04cd82189177c0b02029402b1921b22a8aa080512f437c038a8a0f80e7e4a35073087ff944a81c36072a283e49a3a891a10f81bd6507c06fb2283913be37ba141cd08d44a98268c9fcc511c4a350e7aa88d250d8713d446128d439da9217445213a6073649f48efa847323069a1bc8578057902bcc1c240f5e4c34860789370c439223e8a61d18cc0ce7067582738155c0fa74739ab8a010f40ae602ab01f390fa88fa647d921f691f6e87dc47dd23eed1f7c8fc243f123f1d1f9687e843f521fb11fbc8b1e430622c0830cc0fab4597a1fd8888287f202fd042b47d5542ed1bfe0f234c34860789370982d621c8a61d0b900cf646330318c19ce0ceb033702ab8139c0b1e4306239a910f405560f99a221830cc0b2f6220a17e84a420c264609a2bdc174605a0151d50b90a350e6ea85b137a5a08e383a5ec6183b04e71426c305ac43914c3a33d918cc0c630673833ac1a460aae050722c790c1889d704ed86198165ec4416235217e817f40c2644f9877a8200211c910fc087f044101008163c860c458102c6d0cf4863006710346d2a0541d5a0f6d07e2841941f108b4071c071f0392c0e5141d21bd40dff0381038481c2f41521c3e072c223bc9b8871781d801d7c076203ad03ade83a5204c3ae54150a0bcaf6304e7141b4a0be44771cc50a0e682f860b588ee04ee033d30b710eb0863005fd10a890c10c44105f1252697978e2e8507337a51c8e8adf0269505882fe316b85072389912440877a0910a0e437d213a809a42f2f070722b7ca09688770ded06f645072248827d306a6141c89a302e4010f00aac0adf1220a439823922988a06e88ee047783878902606fa4a3506f68239218319fdecffb27fe213a816fe502544f3813d01c6e079a050721cd109d804ee03c22e47077b41001163c860c67ffa2f5817b40e57059182c98318e99aa068b2345d0d188d1a43180318c18cc0634062f831ec192c0cba067b819a85172058e4539214e10af80a3b020521180084c1cde425822858099c6fe65f048e4a27dc1c03a7f9cff883a303a6c0ea8bdae1ffe0f96039503cc81f06bdf69e004e54176283cea409d3fa64e041d181e64aec51e752ec50f5937311cef060427f1a38b928d4389a4a42935216374fc0455f93d409f9e0b1e4581014a01636867a467ba18c018cc0672033a033e819a61ec60535a28e8155c94aa08008472430622bac15de1c035158a19e919ec863006318317c0cdc1fe75713a8c8a7dea3b0d28d41cf29f7449b867808e728759a51a839a419e90c600c5f067d0a2e4c2642c790c188fff278713cb09f428b9602e602e681f1c87c807bb3389918b40adb02a913a6045d63d7e141ccf7f462b0315c0c580c5a27c02bb149ca831b11b9781ef9221ccf5c128a0346d1a3c86300633019a00cf40ce727c18be459c2e04ec0999a3bcd1e36be9d37690b02029402ab94c343ffe6f043ffc9eec0f9603de2dcc51ffe09ce0a3502b6e4d3c2839163e8c1a67b1a1738173c05d007c902cc81eeeb72f4a3502b6c145405120277125d949e48556336b4f5a272a0c6c45d8a07be67ae13d6c999c2b6a74cd3a62409c18109ea685ea07bda51a815b64f2d0ec54f3e27a813a6240942c790c188bd605eb817b016460b2607bd2154815b60b02058da19e919ee86300633019d039a844d608e489532797a3de915b62322468b21a310c600c660641033dc0aa40b1b52a2858ea4dc22b6c0aa511de08e48b1e430623ffc15d60576057783df81f068f8607b9b3c0115b60c5a02c6233d919ee8c630633019b828d4075e42750bce53e6a8bf70cc622d0c168e05520a890472430623ffc157e4ef74575815d81efe0f8347c393c0118b44eff0a35075e97628f8b830213a600f5c8aa702b702c694562af160cf50b1e430623ffc9cc24ed945cb0173017360f8e43e401dd99c4c946a075fa266c09d44ee5274c0f5f850722dfc09d8078a4e4633b75195e9cd3517309430e462258930d432ba141c8fff276a03e589bd2a06a9d8c8c5a050d828785d8a4e5418d881f289c2c4ec90a350ec697d203d990aacc65e163c860c42b813ab50bd40bd607c902c8c164c0778672a251a80c080ec344cd813a89d300f634553815b846448d1643180317c517273ae141ccde924e02bb141de6b1b104a98266c0f9409ce05150288c0a2404ec02770a0e91e3689ff04a193a541ecc8556176a021dd8cb42c790c188a6205539116599ee4e79545ca29a818be8c624319231a926e8863006318319818d609f3064d832bc0ca40d1e067f0257912ce0c26449b1e0c8200211c93b189ff204f9827c811e4ce6a43180326c095c849a02052226c119c48ae08e4860c4651032b80cbc0d1b09142259c5db81312163c8fff2720138950bd40f92059182c981f2cce54462d051a89ca63b0e5d8a3e6a0c0804ea0507228a809d804ee270b81e310f04855207b1a15b816fe1c0d0cd50a2e437068a12050b3bd6850722c790c188fff05cb02e5c17340f8e43e41389918b44e3304ef8ebf8507228a89c2e0f5f42a9015b816fe1c0d145c8100108e4bbdf4e06bbeb97628f93850723ffc9bd2281a57628c6c40f944e12462b0286c143c4e1707b32be90999c155a273410b8265c887712720f6685073270112a609ce05150288c0a2404ec02770a0e91e36857026f3a10b82c6488770471127951a5c86984699b204d154e4cf70697834c80d344c7606b1035a81abc06ee2662011c911ccccc2047ea23f8112608f24b7793ab862d49b882770f0387ff826a89bb28c5a050d828789bbe2ee20f992ec518d881f282666afa421708f66850723ffc937049c044a9827489b1c07ca07cd81f3114540a230289013b01e36a514211e229885d44ccf726d21370498ec4cc499dd0472545ca317d18c486300631819100cf40648264e2239912160b070280023f516348462044982bd8554e090a658c2358d1a5e0d3206c1836c81bb406e49aab0d5b4357235790d608d2f069901a681a7406a606ab01af81b8e06f006b501b081b5406d806f3834cc0db40ddf26c59f4f87ff927855d8a3e3e08e48a0e47ff828a80a2409e203e503e6c0f988f1b611e2a3d90aac4cf726969355498ec4cc4266102c6915ee057c0479214009ada8d1b4b1da18c016f40c9b401b0b1f430623069161c0c26462381618186e8bb20fba217d8167685e005e722dd80b6c0b6b05b508035132e8ad6464da226808cc4f3a163c8b1f4306230695172853205350317d18c486324635218c018c60c660635819e819fe0ce306950347819fc0b1a52ad02bdc165e8c2642cf0311c16768c3742f002ec83ee88bce45ef816d85938899745430226854f4200908e48b1e458fa1600161e0b060583823c913e44d0c545ca317d0c648c6a43180319818d6064406910347819fc41be12a982cbd115c8b5a045182ced10468baf024f0149a55dc18311834cc762681830dd0c3831f0061327ff101142c7d1784112c059da2ebc179c8b7602d40803512fc864e4cb541be8641219090c600c66064d818c819f828b9263b2ef1847322c7d1834ccb2469721a611a66869c4697834c80d340d3a06ab035880da40d6a06b901b081bce0d7a0377036dc998408fd42310224c5dbc14a04485230dd11ae0af605e102c690b00112c0315251fd16768ace05a782d382af419e926bcbaaa1834890b046b01148122e907b02c0030dd0c3831f009c3880895d540b7a058d215f0ad0c11c9993220224de922de819f48cfb467e233f92c76063006318319818d606440663019e80c90064206351320d121608f242be027ca642c11c91936864e464f218c018c60c66062f83208191e0d1b06450199019ee4c8344858c7c111e48af704f982c690b012a3a0800880242392239911fa88fe047922c1c669e0b1a42052d0650824a62e08e488e645090285813360ef3650c22dd895044ab645e58179097688af6057b815f0161e4c414347234790d208c630633031ac0c9006320643823c912164c51047ead06508c40893023302429792e122210048d5b4357235791a5e0d32034d01a981aac06c206998b3c072ba08235b8b0112258c42009163e860c460d22c38184c8c47260a2356d0d5c8d5e4358234bc1a64069a069d035580d7c06f00361036a80db00d33036d0377c186e8c4645ef82d38167685b61dc602dac16d4099742c302268115408a3056b225f91046846604978104a5eac2399163e8c1a65fe234b90d308d33434e234bc1a64069a069d035880de006c20377036dc186eaede0623223f5169c04520f290b3b84732306997984bd1469783768186ecbee04573044c1a9c88fd46990358d76f4200911cc889a1e2201148114608fd4411abb7908240d6346b32359d1a640d37069d0355c0d8006f20a50225f9456a8466049782f7c26f08630063d01970855c23990d4c0d6204573277d17cc200908e488e6458f2224c089008aa047ea208d121608d60a55023c9313e8c824641a19090b3c06300631831980cf40d2a067e29ce847322c7d0c188c1a65c792dc51b648db3436d236dd1a5e0d32034d034e80d4c0d56035f035a80d840de706af01bb80d384b43058d21600160c0c26430e030dd2258189f42d40edc012fc88fd445544038200211c91a368d1e4348218c018cc0c6b03220326c0cf40632064382c690b000b07047932a394eb00d5b46af210291a5e069a04a3835580d7c0d330258306f8ee74200908e48b1f43062306996708d5b4357235790d608d2f069901a681a7406a606ab01af80d840de706998377c96860b1a42c002c18160e4ade0613223c90c380c374f0a244b017e40b3b42d402d3c12fccabb0455106f91046899746452210c1284dd061004867a467ba18c018cc0c5f064f0b3c00960b95d0497a15c8200211c911cccb00058d219e919ec8cf743180318c18cc0c5f06410323c19140c9e2589823c9121608fd42310224c96308d2f06970360c59e004b0424d01029108608ce786106a606ab022b92940889a26d3040044012239911fc4a8e53ac023f50914040a42290210c82268886022401209104688be069724158a504200908e488e6458f21600160e4ade0479223f8951c88fd43222323911ac04520318031ac122ec113462f833e81a4e06b446b5211204aa60d2f069902cbd0d4c0d56034c0129072ba208e08008802458f22c7d1904864243180319819360d220319033f04aa60b2f45ad01290167684b042d402d3c0934040a442192aec10468d2e434c234bc1a6406be06b901b0812fcc404045509978463011201084897e4cb28d3e82392407d0d340d33036d07d3d0d4c8d4e4354234bc1a640d3a06ad837681bcc0d6306f10372c95344a48251e233e919f886300633019100cf4064295230472468da1a410c600c6b0322019e8190e4a8b058d2160022bc88e6447f107f047ec11c911cc8af702be02c3c11e4890b047eabb79f4e411c911cc963242380238810cc0d2e434c234cd0d388d2f069901a681a740d6206e381bc01ae406c20364036a81ba40de706af01bb81b6e44042313129611a3686904318031ac0cf40c87252d02c690af816ef547888f2823932934473411c911ccca48251e233e919f886300633019e80c840b1a42c002c1c8c3a08f252448997858fa183118348af6057b83099188e0c3745d9031190bd08b4e2041060c460d328cc186e861c2511a30990c600b062a670b1e458fa1831188e0bc20613217a117440baf059da2d6822588b2f42c005efd26ae2c6a163c8b1f43062187017640c2642f422c18176e05e015b7996f858f218311834bbc34b19211c011c4086e0433034b90d308d334f91234bc1a64069a022b035b80d7c0d8e03690371c0d900daa06e901bb88c60097e45e7320c4127eaec905db82f080bc0108502cf02af9180e0c37457b02b590c380580058d219e90c600cfa068d865bd723a2cbe1ecc8556176a0405d3b8ca2e83eeb276e1004889304852b484457428391ffe09ce051381450145409e2073babb150a1c10945261a39e80e708dee039b032090c84863006330326c0c640cfc1778839b9171c0ae250d70a0e545283b1913be39ee141caec504d18ec6856f91d2830211f6c8fe6499c04e749b2a4d00ec2850723ffc93529094473bb268809dc0ec262048f0387ff926881d848a0e47ff8154a4cfc3b09141c8fff04ef8e779a0703c0d09dc39de141c8b1f460d2134892908b36059b81738173c05d00619818681ca60b3207bba273892ea497642ab02b7c92dc8a5b02a9126000ec0b40e0781213b873b42009087805c80c312371d1b948d2f034d034b81b2c41f692c0283a141c9094473b2277c09dc076062048f028507325a892c0c94e1ced49624217110a00f60913a453b034b92136618a141cc95d240981d8113be39da141c8adf24aba17201cec89228fb1186249b68a7e86e3a372d1a5e0d3a06970356c0d50ba6a141c88770571828a814f4936d0bd10802458fb23d90a340a36051b81e400f480f5607a1b248d14341094439b232090c848c8743180319818d60d16067e01a40141c85702496a6f5d243c30491826c90945f90be100da487864697811b00da815aa9226491045bb124590b900eb7427501cd927d2149e077d21e190aa50a8a141cc81324850eb785518155890601cda92160eb76409a1cd910ef240e141c89df0e6d0c124609a946017be0efa4463855e8531029ed15be0d934365236591a5e0d32034d037681b4c0dca08034680a411a29880aac488e245401cc091dc843c1cc514292464a39e81ce60e6247139232910048db246d9a1b691b6e8d2f069901a681a7406a606c98371c0d900d5e034e123510f288a5b056f907d840122c7d3cc218ae05e9296d111648b6f056f8215c298439aa457439cc1c4e0e7a0731239a8915c88024507236c91b6eaed40697834e80a280a2a04ed81a981adc0d7306c98371c0d380bd34459222cd14f6883e482d0738456f896bc48729b180f30901482751226c91488552681d0e6642a90487d303c1f2f433d2bce50c600d1b9121109443212321d88120c6606358399919f81f3557dd21a405f0822ff1ccf0802450722c7d1244087704e7028a8144609df0277013b090f2892a0495812581d1c074e075503a191cfcc40a603b4840243a23c690ec4c86b1e0d4870075da1e2190d63bf615c64866475f23bfd1e26c409084a01548303c1bd785454859642c242510c848c874633031ac19f81f3557dd21a40463c2f840ef5075a8e6b41a944732306913dc08f6047b830ac185c0ef74785315a41dc6899b04a1913d03e6c87666421a2dd837aec4fc5bfb1e5f0f5fa13604af4200911cc88ba045d811f011f40e5b040b811e80e488ae38dd344270a4f0f13a213852787854735458fc2839139c09df0277013b0904e075c477db10297bfd11641d64c8126213909485073202890264812073723989154e43850c0f08b383d8c09ce04ed830491826a5181ccd09535f430a0e44e70277c09dc42dc43ae21d61154f0b7e143410944641219090c600c66068b033f08ff80a0e47372277c5e9e9bd70eb90aa7222c9109c3d8c1eda216e028391cce89d61ccd080247ff82078103e0e1a0387238881c1ec7e0070522a9c1bdc93e90a4f037ed1bfa89d322138425216fc15581bdc887705719170942a415b00adc05528fad0a2a028947bd850722c7d18348fff23d422cd8166e05ce05cf017401866061a070d0394c1f1e8b32073b23ddd0f6088770513814501454051204ef813b80aac05e846e3a1b911b948dcb4697834c80d340d3a06970356c0d3c0d4706b78369849e406ac06cb01aa20cb428398d8e848c05098285c1434050e084a2162016240c824641a1909190e863006318319818d60c9b06538332c19b60d160691032bc197c0ccf0671834a80c640cfc034811df98f08c78323ba1443a3ba1803850731dd009d8195563ba8f0e850723ffc1cee89df0277013b01d848f03478babe363b3c283909a4055623b211d711ce693e90a4f03bfd1e26af8d23b38277c75f42c790c18c6f461510802440f0207c1c440dee48f42a15110ef170a8ea6887707350389c0e6c073008eb239e821f891168e5e474a07350389c0e6c073008eb239e828529116141cc73123a28921c85951d1228d439fa100488e6639aa22e811760e2f4392252810b900d5646ad234bc1a6e0db206cb91d285072277c09dc42e11d770a0e44ef875a84732306937ae4717427b027b81c760e8e03c801e7011ec08f70615830b81cd4879449f4852788ad20ef7478523b8d5f1a0943275d0802447331bf41c4e07360398047591cf42445480ba36c90db48db7576a034bc0d340d3a0731a1a981abc069c0459a22c9110c11c912fd0732858f218318de493e90a4f03be90f0caf8d0607a2f8c17c4dd16100488e66370a1040117408bb072d8205c08f414a046aba1ab163a60d32034d0351c1a9ea0ee141cc6db0277013b01dfac6c90f110a0e6367013b809d842e1430623c191e34af8d0607a2f8c17c4374431750a0e4277013b01d0c874457c690fb4607c2009141c8b1f47ff91acd1254092b024b037cc0e2c0e8e03a701d491d5407304749a51a81cfc84ea02693155840122c7d1ffe467e428d028d8146e0e07039001e400f4807a847ab01cd91e7c8f434507213481244087702ab0798414f48d934365236591a5e0d32034d0356c1b4c0d4f06e504fa4293c09ce04ef83be90f0c8eb7634022dd88d060ee644ff8266c89e809438a27313c0767a133a2724965929922f4e141c8fff233483e5c0e1c0e56079981f081ec487bc473ba2738144e051404ef813b81d848f0361f3021dc85430af689c4c6044217021dc141c8e0a072183c8c1ebc0f5b43d910b2d12a604ea05138145014540a230289011c009dc04ec0caaa23881e1c886e0433058c91a5c86984699a1a711a5e0d32034d034e81b1c0dbf06e381bc01ad40d72036101b201b5406d806e90379c1abc06ee06db918bc452a8a1204cd83b9d7b448ba22c710b76220209aa5142404ce04cd81da11dcec62542f217be858fa30698c32461d02f4216981764248c0b950b1f45e1042140b6900de11cc8c1a4587016008c1805e845db82f08186e8586430e024587dfaf3b2163e8c1a45d10169817640a4e061ba311cae4c420c100488e6460d317390af00af2057981c281c9c0f8a030b03d790f74c5e642e10405d1b648db346dba34bc1a640d3a0369036a81ba4069c08f70208d14b665d6141c85140515015584b680802458fa6c6023a48bd345e92364d0d948d2f0699034b80da80da608f707d7410468b3b452d82db82b4451a8100488e662dd916b11106044207110382923d085560457a1a991a9e8d2f034d036c81b2c101723a508024473222e811760e5b0721a1c9129408d5646ad234bc1a6e0db206cb8405dba3c2839163e8c1a62c422f6c0bdc0bde061903ded0f64876242750145009dc04ec078323c6987928556025b1164d0d34101f07792266e2c5420091a660da706d59162c10468a5b046b856a829231e084ff8250e284c28398afe0f2307ada1d713cc204ea028a013ba11e42399141c8c1a6289213d813dc08f6047b830ac185c075a43ca213a80aac092209f483bdd293c0f0a62b483b8d133714d610048b0e22a8a2e28202e8db246d9a36dd1a5e0d32069d01a980dac06c206d501b601ba4069c0459a2bfc293a08234292020eca7042009141c8b1f4587096d03e609f0e0d8c0474911648d9343652228c1a5e0d320697036981b5c0dc30411a7d3015fe0a2a0292020ec17a68abe45a90bb6840122839163e8b0e04ff8250c89e80766628a096d03e609f0e0d8c04749089008b246c9a22681a5e0d2e036a036bc0dd042834915a208d0b0c046605150296c15ac8bd245b70c0785bb1053525f42839139c05140515013b809d844f102ab106a627dd0a0d5ba80b07044f82c6924508af71f4ea18c00bbc4155481da6f5d3ea032be0f108ebb477523bf5133644f418cb8ed3827c01260644f0ab683520788475da3bf5630244e60769a133809f004981913c2ae976a0405d6f5413e009310aba100488e64739839a81bdc0e270c01a47591cf4108302ab0911528528b8a02e10405d4a0a10fc0275036c91b6686da46dbabb501a5e0d32034d034e81cc68d46035301b480dac0dc206e3835281b5406d806e3037481abc069c0267062b8116688b24443022684bf40802460d22c380e64c4950c60a67e1174406220613818701884120e0411a113114b608a20215023f80b0c0ad652968301d2350a2ff031803999194e40ce10048c1a458702edc17868c47061383148189e12170411a229d0a48088f041d8242c15fe11b40a7028bfc1cce903b5ba112ad850d4458831c231cd0c600c66064104251188c13aa21dc285c143410944641219090c600c66068b0348819f8446a0f630c12a2238b1e855702c7930cc444639a90fff07b1221e8761432090c84863006330345819f81ec6060929484609d100975142c79142e109446412320d0c8486300631831981a0e0d160691033a819ce0cfc05571111517ee4440165f0fff06093110430cc2e0a4a742c7a0c1885fa1290830991746536a8860109488650d1b4348218c018d6067a064384250c16c734837aebcfe0c848c874633031ac19f81f3557dd21a41290c2a9e20dc32090c848c8743180319818d60d16067e01a403d8c0c1357c20c12a20b8425048e6981e3d8d0b1e4641219090c600c660334018c819f818220f6322d4850723ffc09a43d8a212886424f24231e83d9221e83b1421dc3d94be3858fc235883dc1439784c211c205479411a2c8d1743180318c0cbc0cfa068d8348c5f1a13920adca59e1fff0f9e1904864243180319819360632067e2ef1858f2183118140be305f108b18597c4fa4781c2a8db89c1001163c891b050d04251190486424643a18c018cc0c6b0665819a00cf0067a068b018c819f806900f63030491826a4784f8182cbd16c60a6b44150a42850723ffc135442e4219690e601edc8eda427c051a81d8484ce024c10e9d0adc0f6245550290c515a0a7f453d22dd814b60512027610c3c1e2e88b24459a444c855a08920777a1148f84c28391ffe439d07b122aa8515a04ec078bb0ced16ecbb2e5de6af080633033dc1a3ca11a141cc33a21c7a2a8c15560f5a42b70a3d813be3aea3cc243830a3501d711d74856e1c8022dd885b89e50468b291803464254c86da856e05bf90dec1da49dcd21bcb900827c0133a178c283914460512027610dcd86bc629285e2a849427c0a2e51d949eb118bf0a0e43b423d6909f004ce024c0773414460512027603c3972008b76215683b9d86b008b24459a444c08a408a3862108024353235391a9e8d2f069901a681a5c0d5b06bb8360c0da80db20374037681ac606ac0a54825a8104698b4446b8228c2954105005e102649313e885a279b4305463f0a6202ab0798485c2a4584cdf0405d1b648db74697834e80d4c069c4b510fff07cba1db90f7084f80555851a80ec484ce024c10bc40f64a8ad05072444114860b76053d2296c0a2404ec078d30ab41de4c30f0459222cd2226045204491f098353235391a9e8d2f069901a681a5c0d5b06b181ab12e8410013ca09e5f068b2345d0d18895e43180318c18cc0847062f8328819660d1b032a032e80cc8040a4413aec882b702dfc5092a8b9462fa31890c600c63068b0696418269e5018dd8c1285418154885910b66141c89df8353056e0e3387b1a1514283913be04ec1d6542ca216922988283ac1a942ab0172121cd0b2c38ce18690a2227b181826afad1825056e28890a0e44ef876285072254c857a876e4267013e009302715591390a890add0aba1ffe42b81c7f03d893cc308f214c441a907ff83b69099c04f8024c0c78d644e42a2590442aa84a1827fc268a257a0c18a6a960d9ac95d160e0c1b057b8fe5c58d461a4f28412d85da80802458fa3ffc293c0f17613ca242c11ac42830777a407d08a4069a0459234cc1a8406ac06cb01b803e1c94a044630208d14b6085b453d216d8148e2e4e08e4899b04a1827fc84f69bee4deba27c8cc04b7508280486a1ffe3733212a03bbd1336094304ff909991a5e06a606c9822c923a4889a05bb048a10c60067a20aa921f847322c7d1a5c0d5b06bb823f54b7e896b0449835393e1c8d3206b1835f81b862ede025f216982ed4200911cc8b1f480fa1a681a660d3e0356036583e9891294353234bc1ab608fd42310224c294088d70411a149010848a7a42d411308200211c911cc8a0e4306306a41df68f6657bfb064513fc0a0f0509052781e1c89ff0280028081dcebf97085b82c690b0041b7610222dd837ae8c0b067d233f1607805120318031980c880d2203210347811e48c26447f09d60298c840a45d10210c83f808fd46ada1ab91abc8d2f069901a681aac0d33839b047259dc103bc4d5288f2447f09d6083e288d602290245d0d688d6a4697834c80d4c0d56034c106f84574200911cc8b1f460d2dccc11fa8d5b4357235790d608d2f069901a681a7406a606ab01af81a6606da06ef87d31837c08ae44518f110104694a0423310728839a8baf05d9040e416768c3746031e149b9b217801784e63e10048b1f45e58179012fc85a802100627d66108b6a1953a1870f0a42009110c044802412208d117c08d729410768424c0c89c6410040042392c830607833b8207789aa512bc88f24423b69f9c6da1558202e8db2436d236dd5da80d2f034d034e81a760d460353035581adc0d930369035780d3808b358ff8528108c408c608990400477da3d995efebf6245bb105bc0ed084ce027c0126051aa934509ba0258d198c8cc744af218c018c608470651032280ca80d2302052a15d458e082713ac012d1098424c045f19351825b0dccc08008a0e609b83b9d133604ec07872250c497cc15543180317c19040ca20657019781a36122844b3810886e28840a43322126927dc326c198c0d1604af2144113e604d819538c0f820029da85ba8414044af22c1c4b44849a058d2211815ee040a5953b03c82392cee05ba808f242be027c8163492ad49afadd9840122839163e897f0a4f03c39823a85e402da017881784101f4c4fa1a681a6606ac0fa62e63d7ab28a23040b0235c1146090b2089a221a082428397f1440e3448582358141404522089a221808910412163e88ae4353235391a9e8d2f069901a681a5c0db206bf01ab07718097e42d40b3b82002200908e4b3b80479215f013e440ef024129d60117c14a046ab234bc1a5c06b40411a245d108605800cbe840a832223229191c86300631831ac19f40d1b034a033d81a2e0d274c2104724507230697fbe8d5b4357235790d608d2f069901a681a740a230353035581ac406be06c981b480dcc06f00361036a80db00dd206f3834cc0db40ddf0fa62cee0808e8c4706138fe5c81348886045501120112609974f84a250811ae14a0445f102a513e60af705f102c690b000b070315223c917e404824955b0a88306230991a36868e468f218c018c60c6603220326c19b60d0a065f018c819f9023210048b1f4457225f911463c4402d40208d2940989f42fc0108016d424fa0abd04004401211c9163c8b1f460d23ffc110c08aa02240224c132e89964f84a16d812ec0843042d02ced0814859e05a7812684eb00b2f45d5012c10fa088f25296817f00fac882a04e5a3fdc1f468a8b424301fe01f3e8fb643ee23ee90fbc87e047e1a3f191f948fce47e923f591fb487ee43f823f99684e0fee47d5a3fc90c5007d847ff03ff01ff407fc03fd03eb91fde0a9768550802458fa3069161c0c3742c3018705dbc4036445501120132e9f0942db0235c10b40c0715ad0802423922c79163e860c460d23ffc115c84be44bf2226811463c4404c7016a0104694a04c4fa108008cc0b5a05b502dac6b0c372e1ff0023c90af809f2058d22c18184cb60e468da1a3962ba8c6603180318c11fe0632067e0336c1a140d0f07cf2951159e00b2f45df03ecd152c0fa247d723edd0fa48ffb03ee23fd81f7487f807dda3fac1f7eb61807e1a3f7c1f8c8fdb03f223f5c0fcc8fd307e923f3c1fac8fca07ed23e8d0fdc85a203f821f591fcc87fa1b100fee9fd8060c84732283911fa88fe02310224c14460472458f21831677008f245838fea87f880b1a433d233dd7f2e863006330306c17ec0cfa0cb7ac2a10bb891aa0c188c1a457b02bdc683296ef55538119811ae0d6246b1a34bc1a640dda06a7030dd115c8c46444d02f7c2452b5cb432422fd818c6068e184d0c1a46238309c7f2e0b1a457b02bdc2ddebe9c46b1235991a640d2f069b8355c1bce0d2e03600edc1f93418310cf48cf6467ba18c018c60c66067d0346c1a460c2657c682f8985442399141c8b1f460d22e88175e0bcb05d90627d203e8b5a02db02da80d340d33035607d310d4c8d4e4511834bc1a643b8c06ad8360c1bb40de612a62358c11faaee1061ba18a911343c4402c0052817d38846604f9baa38473228397c1889ef050b013e013e609f203b4294b47db6949e0818a288c1e1cbf0d1f468fc51175e0bb21f4e234c81a9c0d5703610379c7e7808fd42310224c7e4c94a0445722bd808cc089a058d24160f04c183118348d5e435821a681a740d3306ef830dd188e0c26468da34790c600c66068b018c819f82cf00deb8ca9c62de303e163e8c1a42310224c2940890a46b121ac91a5e069a06d9037681b4e0dcf059da30dd0bf03aa4225908e65b9b234c80d5c3e9c447ea2bf9f75c11c9176e0bc602f002f087dfa0b1a5f7b2242c11e490b743212cee117ec0c66030330a8833d233d90c600c63067d0346c6d7e65be16348af61f75a356d1abc8d2f034d035581a66398f4451bd508473223f508c408930485235891ac68d674697834c81a7406b406d9037680dc806f27b450a0e460d23b9d7d088bb21f5e22edc178c1f22027603c3912862dd4058d2fa75188e0bf6061ba65c9189c8dda46efa18c01a548d2b4697834e8198c0c63063303559f50c28391834be8d1f4e234c81aae04ec07872250c5ba80b1a5f4ea311c0bbc0bf6061ba9d7c32e48c4e46efa18c01a548d2b469d0331818c60c6603580320c0c803951552f37400c1908e64306230690d5c0d6306ed823f5186e8462044982429188e0af6061324d4858d411c9141c890b04792190918cc0cfc0deb8cee103bc11c91834be251f3402f396e6cbe1246e3a34c8121608d6069781af01afc0ddb06f1023c90d68096b06412321d20f62e710318031ac186e867a03481f74847323069176e3e4e469901ab81ade06bc06bf0376c1bc4096b025f2a6295ce2089302cf023f54980890b0318019e816348af6085ba31188f2c28391a9c0d6a06d5037180dc808ae42240224c144604ec07872250c5ba80b1a5e8902399183488fd4f84a356d1abe86b0446b834bc1a6e0d3a06b701af81af60ddf04b58a6293ff6059e061ba311c273a90b745278227c90c4283911343e1746990dcd9176e04ec07872250c2076922856ea032bd6f2432ca0d3006ae035e035f84b3a62aa11cc8bce5b9b277e91a64089348ad04005ef681da1099c049819060a35526e81bee04af2258d198c8cc7433223329108e063006318319818d6040a4659833e81a360694065d0348c0d18067c041389840c38c2839096c3dd90773a266c3d8605104df703319198e8cca43180318c18d60cfa068d81a501a46067c13082077847322839163c8b1f43062306912fe149e0818a288c0a240f0e5ec6235591aae86ac4697834c80d340d2e06ad81ad01b060db206ed037981ac60de206a7837287b448baf05d902f185dc20b3b461ba22b916b40c4708962114878880580047ea242915ec0b1a433d233d90c600c63067d0346c1a46472e11cc8b1f460d22f39176e05e005e102ced186e859e030e017d822ba08fd446b01148122ebcec42c0019e90c601efc32df08e6458fa306979268630033d0f2d47aa088a30229022a878883d671e5e0f5b4167685e005e72dcd91b8e8d32069781ab81ac60ddb06dd8379811fabb6a048522bf861bc36c91b668d2f069901af86be2dcda10048b1f42cc0f571093c08234697250d11a5e04c8035f04be84bf263651784e61211cc86a646a7234bc1a640d2e06ad835f876e023f611cc8b1f5e71a16607a7686a646a721aa11a5e0d32069d034b81ab606b406bf0372c76e008fd45e722358176ef3b2100488e6460d222b9089008931e91234bc1a5c0d5b035a03768104688fd446b841ec122ebcec461ba1600176e05f6058d2dcd915ec460611cc86be036e0371c0de00bce45db82f087a2286984699a34c80d340d6a06af023f511acf3b211cc8c1a5cc7a235c2940bcfd469901ab81bb608fd461baf3b11ad686b6434d034dc1b240dab06e98361ddc3c239918348b0e06b5036a80db00dd206038f3b011fa8586035822b4d1a74055a05590377c9ac411c91216091742c002c69216e857c05fb094a44794200911cc8b1f5e258f2f0115c844804498208d11ae14aa059da36c91b6686da4697834c80d340d6e035f036380da406a006b501b086e6c8d5e14c522938131e08fd442da242c122e856402c002c69216e8bf65d770b1f435321aa11a5e0d3a06d90372ca2c42399163e8ba205d782ec8178c3a9f5d7b234bc1a5c0d5b06c1836c81bcc2ee1059da2d687718112c447ea160011fc0462058d2528115ec046605658242976028d63444d034c81a9c22ba163c8b1f43062317c18ee0c82032f0338819f40d1b0deb8f1dc165e859e1e3022e8817640bc61d4fa311c75ec8c264697834b81b640b3b5dc603019b92411c9094805fc04e5a11982940b537445f01188118c3c44057b82f8861508c660645833dc490c8b1a469782c1c0d4c2ed511e50802458faf108294088c61e220f12c104694aa059da36c91b668d2f069901a981adc06be1b9b22edc58fc861c728f0b1f434c21a711a640d3a1b9b236dc8104228c08a4dc5a11cc8466046b82358786008fd4f84a356d0d5c84480697834c80d4c0d6e035f0dcd9115c84c8531504004401211c911fc0893047924de11134044e0457210290d4c841228410a0e44910ef58782a3c1a1dfd0f0651dae90310eed149e78153bfa1de181dd120623b4a08008b1e4517814600f440f4a07aba3cfd16fe056e0c158a6b830621d301d3c074a43a123a1d1d568b7f02b7061a4243e8c134609219e917c40bf6211b0400423922c790c18bbd945cb82e6818460f9347b5a2dfc0adc1c0d145c8ef7d1476040a4529814e10cd08cd343180319819040ce2067b8624482fc29c90cd08cd343180319819048c16778628f642b70f72858f2183117ac0bd705ed03e690f048b7f0607a52781a2c8d1743c6218c018c6065e065d0271d0954136a77743bbd481883bac1dbeb8fe1de70ede43b5015b97b8c2399141c8b1f460d2a3d90adc0f8b0779a3c1d1dbc949e078da288c0a243b5946e3a1b911b948dcb4697834c80d340d3a06970356c0d680d8306c781b501b640dbb0374037681bcc0d6306bf036e81bc406ac03540ed7476ee0c375dc382ced5dbe8802446b01148294094aa21790802447322c7d0b303b7009e6a17d811fa8a5f442d0311911ac0452115c25281749e22ba11cc8bc21db52edc011fa88d602291079840121188112614a044bf2235ccb242399163e8b3b52792301822588b0a047ea1188112614a0445722b3cc79c2e88175e0bb20a6abb2a847322c79163e8c1a5d3b02f3917440baf05d90eca91aac8d574356234bc1a64069a06970356c1b060db206ed037981ac60d4f177082ced186e88ae45ad044b11146045202c00dc5811fa890a457b02c690cf48cf743180319818be0cfa064f0a2e459e0798211cc8b1f5d4fa311c75ec8d2f06970356c1b060db206dd837985dc20b3b45ad03018225885800585023f511fc04620a5021198159e0acb02dd225087602889a0457235391a640d63048522bd81634867a4318019781a268c5a3c12baa3431801ac90cf4069a058d2369c1b9e0af602fc0abb840122399163e8d3b0353035881b1c06d2036b01b980bf03aca0a1a02ced1b6686da469901a681ae406c206af0bb84115c889a045181148104684a81b8b023f50824315f4a50223f812148977023302bd810849378428e018c00c740cdb2ba30802458702d68180c3ab105270eae4115c8893025e02bfc132c94e043612237c1a6414aa3357089a04518114811541f095b8b0ea8d08cc528211cc8b0e046301120294088ae42330235811343aa3047ea2bfc3c288acb15770472458f223f874fc242a08e488e6458f22c7d1834a75f061ba37691bb686ee46efa34bc1a64069a069d01a981ac406c2036d01ac05dc20b3b445722d68113408a302290dc5811fa94a04485223f808cc0af609bc218c00cf41532058d22cbd160e660210048b1f460d22edc178c05e005e10e9391a5c86984699a1a711a5e0d32034d034e80d4c0d56036e01bc00d8406c806d5037481abc06ee06db830dd167685f609e6a311914be8857042d0235c115c89924a50225d89ae4100174528a6a0de92299812b60cfa467e233f90c600c660635818d80cf40d1e06350e8c8731e8843046b8228c081494a0445f011880834b9a1044308ae858fa30691aac8d574697834c81b640dda06f1251b847322c7d1834b9764318019700cf43a0e46ab2355d1a5e0d3206ad81ad01b640dda06f102ced186e85f608ae8311911fa8af6046b011482978245e10048472447322c79163eb98f440b0235c114614a0445f01188734239d5059dab1f91b648db3436d234bc1a64069a06b701af81b1c06d2037801a801ad406c206d501b601ba40d5e049f82938180e08fd4a1f0242c122e946242c0015901634aebb457b042dd0af80bfb0623223c917be0642426e23198126c7b3208e488e6460d2167873668d2f036e01bc073700c3746eda377d1a640d3a06b501ac011fa890b048ba160016348af702be04d5511e484aa04ad0190932d6e5760c3805f6062324d55156e915208e488e6460d2356c0d680dda047ea30dd12160917430e0160026aa8b1a4255025680af8100972bb08e6458fa30690d4c8d4e4697834c81ab606b406d9037681bc408fd459da30dd122e85f602c02bb6840122c7d104684481cc2025f9097c849e026402ced378622ba163e86be4360234bc1a6e0d5b06c781b501b6406e806ed0378c210a13cd16770802458f2317c18ee0ce2067d0346c517239274697834ec0d4c0d5606b701af8728e861c163f21678165e84a41cae8208d118c052663cb040044218235c1146040a4a50222b909340a3b045f022183c1012c2100488e642330528108c408c6047ea208d1216084311a50802447322c79163e860c516ba3099160c0bfb0597a16781676a98a46d9a1b690990098f069901a68115c86a006af0112011260823447ea210c11ae090b02280216d149e2a8a163c8b1f4306230691b640dda059da30dd0b3c061c51610bfb184d0b1e5c87a18c018be065e067d0a2e448f0866a431a034681826a54748d50b1e43340345818248c1342fe02f8c165e8cfe4635831a851720a72429c228ed187c6fa449d86f3218b40b7f02b70be3d3db4425210048a0e458fa306914c438db42e702e7829288a830491015586e6c98624289027881a640dca434c01a781ac60da206d3036b81b9c069a03560365814fc948a3ebd1472084e0dd183cc2154f1ba60e100717438cc4551896d0363025af0822815483ba4e0e1143e0a13050b8e1917066380303bb03bac1d0406fc071903b1d27c4109442ab04fa1110c7cce12fe0a0e5c50a2a8c50b69f334f8706c6017a48886045922f4d09d80bb7044d02e887146b8a45c530154875d440ed274040ce0aa43b4a0aa43c3e0aa41e4a08e48a0e43062e0e1143e0a13050b8e191711689ea077b23b2d0aac1ae1024c07ccd17a484ec044302edc0f08b7c512df04724507218310aac1ae11bc487ccd17a69f0e05e9213b0110c0ba2045922edc27d613f2044d0e1c915d60576057781ed10a8c90400aa138695c35addb920668e16178a25020653c37dc70ce3b2a1bf4077a484a240ed32fe320e141c860c437d03ad81d860eba43ac23ab91c5c0eb303af03afc0e7c0ec6484a2155835c20c824641a1909190e8bd24276018c018c60c66063582edc1d648d220695033f00d2022c717c68679c613415584b5e1ae112da0411431480eae44cd0eaf9bff8e011706638325c018eeb9c018ee28507215584b5e1ae112da0411409d8077603bc03b1d0aac25af0d708de243e66a5b405e9a4114110c0ba203ba23a081de68770437e038c81dbe93e20819a316809f032270653a1951195693e803180318c0c680cfa068d81a5019ec0d17069309840e1743abd0aac25af0d70896d0822c283912fe375c1bef83ad81d860eba43ac23ab90ebc0ebf039f03b1909f005560d708316817a484ec05db83ac913fe051046632331d0c600c63067d0346c1a462f8d1163a2d7850722c790c18b7c202ab06b846f121f3345e9a7c3817a484ec044302e8811648bb709f584fc8113437c445cd83b5d0f00878a49d4853e1274072326f62b78a1bef047245072183115d6057607c5a31680aac1ae1058d27c3817a484ec033d222c9176e374e1e250a0e42ab06b843e668bd34f8702f4909d8088605d1022c9176e13eb09f9022686f12378a0769239fc0ec88eca476f227fc1286103b462d0b75024508caf46592487d0c600c63031a034581a440cfb034701a59b994ddb9bc241001163c8a2f028c028c92e6418310e84283a43bd2316813fe0943081da32b9195e865843180318c18cc0cc6032d01a38197e12ad44d3027d82842271e0c1884f80819a329d19568630031a032b8199c0ce2068d81a501a4c103b088703c6d1e1e9223643b0a0e479d23acd18b405560d70845ed3e1c0bd242760331911648bb703c2218c0113447326e92075844e98ec6827502748783c15588e9415593b5c2cbd184c93b1189d1b7e198d0c635d4910b746132227c0d1c8d1f4631818d0195e0ca604b39018850721b9014542f3a0a24283a37ae9842141c8fff50352ec50f95067a467b233dd0c600c630633033e81a360d2317c6b0a88239223990c3809f3057b8b1f8225c8d234631833d8163485800583878512e941188118c7c26133692ca10048a0e458fa3ffc0e1c07c207c78d0450ad82500456d8d0290f7884cc050902858099c099b076d23bbd12440877055503db9293c0f175b6aa2dd818161bd74303012b012b60cfa467da18c018c6065c065f01371139688be0233052811aac8d5746ad234bc1a640d370697034fc1b64069e06cb8c7b40a7c8a47029202ced1046894f641b0a0e59dc0d7c117e40c0a02fe02fd86d1836b244858282808a410b71b5f216001634867a467b218c018c60cfa068d8348d7c6c245d0d688d6a46b5a34bc1a64069a069d81a601b660dab18f68ad68200211c90c18b69e46330322c19ee0d1e03490d839184caf8d442182bdc19fc8b1a463582c1c18d4aaba4eb0102a080088e6458f218f8193c0cbb067e02cbd126c2548426e22708117c04b04a502209c1aaca2fb08c10400423922399141c8b1e458fa1831183488d7046b0d83918cc0632031f0327819760cfc0597a1678126c2548426e22708117c04b044138102908c08424047f015f011fe1f09447ea149008900d5b4357235790d608f9e4697834c80d340d3a05150288c1f668d3b06c981b480dac06c206f3834cc0db40ddf07dba2109214ab1ed199ba2ced0fb887d2527d016d80b680fba461ba3e8913268fbb430e03efd12ee0c2647e1a1a391f8c8c6303f22343c0fcc984407e923eb91fac8ffb07ed23fd80fdc87f803f823fac1fcc8fee5b0c03f7c1fb60fd707e983f3c1f940fa342d101f590ff40ff247f781ff10fe80ffd07f103ebd18863eaa18348fe343f901fd11f548fef462183fcd1f5e8ffd0ff904724473228390c188cf7068f01a48184c94da430e02bdc17440b1a42c002c1c11e488fe0f84a23f508900d5b4697828a814460512035301af83c2888ae426404be9abf2119811ae08d61af322f886a368c0f44ab8658868b411c9163cb5b81296823c96b968be31aed23198197e0cfc175e09cb820022009163c8c92067b834781a56122952ad02268089c0b2f467f231ac18d4d6fe0800880258542303d18cc0d164649018c024528c5f044d01138081484120411a7c251a5c88930697a8d4847322839163e860c460d223f80af81f09447ea1490118c044806ada1ab91abc86b04697834c80d340d3a05150288c1a760d93036901b580de006c206f3834cc0db40ddf042124295666e849e056702ced16b424fa02db016d0186e899344bb8d61861508c66067b8347914bc2c7917be0be30597a33e919f88630063325a78200211c9163c860c47ff8d3a46a36353743180191019360ccb066d819e81a140d160607a2f8c17543556047929d600af80520058d21511160c0a96054d030990d1c8d1e4631831980d040632067e01029165e894716cf0400448582c1c1634b41946ada1ab91abc8d2f069901a681a760d560350034cc0db414a058f681188118c1f0944218228c10b68942025821268135c040a44e3abea4631411c9163c860c467d0346c45ae8c26458301770165e893605f18c2a1181e8c66068ba33dc0d240c63058d25050197408f2426e2242c117c3419485d94a08200211c911cc8b1e45f102bdc61508c0f4633034591a348c8b067b81a480c600634058d244b818be065e067d0340c193e0b070597a23c916b404a4047f09d60096089c74205224bc09ac0843052b8120916ce888605db8d3ad08a408fd4f84a356d0a4808c6661508ae4c3c2ec282002255c12b434d745f102bdc61508c0f46330345919ee0630058d231f80cbc0b0704e5a211846941001163c860c5a61a18c018be065e067d0346c45ae89cb461321770108c0b2f420522f8c104e0c0f518e84dc823922399141c8fff066d819e81a140d160607a2f7c17c60baa1a52234b90d308d334697834c80d340a2306ab035a81abc14a04231023f51216045204792245d0af852f208e48b1f430622c3869040c26462382c181634857c04792242c28a2341946ada1ab91abc8d2f069901a681a760d5606d501b601ba406da18f6852810b0c0ad2456b22acc180e8b6a0a7d04004401211c9141c8b1e458fa1a391a3c8c630633031fc197c0632067e0272d165e884605ad0102911a484120413020a812160b0702430208d151c9451052d8228c15ec0f9f47db21f711f74b41946ada1ab91abc8d2f069901a680a2406be036901a800db4085b459da291c0a7c8fa342ae216a00b4c07d044bd21f590fbc898f07fb81f810ff00fc347e323f291f9c8fd247eb23f690fdc87f047f323fb91fe4b42707d5a2b280fb08ffe07fe03fe80ff807fa07d723fbc16c407f403e923f8d426c2c791fd40fe747f183fbd1fbe07fa47ed83fec1fae0fae47e982d881f9e1f4a11cc8a0e447ea1188112609fb0a5024790b77c3ffc15540f6e4c0f061a437ae2faf18250fff02b602b6c0f788877023922399141c8fff18f1a289c0a280a23028902aa8671a8f6e469721a611a668d2f069901a680d4c0d5606b1035a81abc33d14deba33e919f886300633033180cf40642068f0cf6837dc92ad02800b7881dde88f2458d223f80b00ce3e08e488e647ff827cc09f009f2076d294b45db423ca08e488e647ff89aa5674633aa4507827cc09f009f2076d294b4677008f24485823f508c408930a5025bbc115c8466058d22268279c19ea19048c8343212321d0c600c630633031ac0cf40d160691034a819f806904c210472447323ffc64ae8be2057b8ce6d854411c911cc8fff02fe0ca9d13e60af718b5a31980c840664067b81441255a0b1a428003bbd0b0008f2447f023f511ac61fa08008802423922399163e860c47ff82aa81edcb23f425b0ccbd16ec0c0b0deba1818607830a8467da319818c606420645832480ca406580332033dc1a3c0d2b065f0259c49640eef59a706fb913e609f20613223c933ce890b05db8cd3c081484120411a296c11ae08a309fca5144129e053e452382ced1b6486da469781a680d4c0d5e51a7044e283504004401211c911cc850016f1023c9163488fe13ac01600081488430411a1490118c3337047ea235808a414a0448ba6fe86ab4356d1abc8d2f034d034ec1b2606da18f6853e8401211c911cca6a95973a119811ae08d6046f8208d0824052402240cc21181405fc18b50ca9d13e6316b4633019080cc8069202882be350a0009c3067d223c90c6008fe064d823f512bc8d5b4497834bc1a76210a0800847244732c0f00814894702110cbb064ae8be20607ac2a11a348c66031a0190819240664068f0327c2834095e4479224bc11fc0842447ea42e869dc283c13e4316f09bc260a8607c100110048b1e430623ffc65448a0f04f98ca9c607832c44318033e81a3622d7461322edc0bbc05dc0777a2cbd126c0be30607a34690c680c9f04af22508108e040a42090208d14b608a327f30400440122c790c188fff064d833181a2c0c0f45f18c5e06090b1800777a250809480847061322cbd08148cfb42090318c10468d2a052d8228c33ce8bb727f3060c460502fd80bf8316a184d04004401211c964fa8c0a02fe0c5ad62d40c6603210322c0cc8069202882be350a0009c304df833e919fc88f24318031ac4eb00c9b032e031a80814895e44db2210c125e08be0411a52810a48044864b104004401211c9163cb03c192ba2f8815ee30a84607a31981a2c8d1a43210322c0cc806920318018d00a20912e067d0327c0a000b2f4479212904eb0095e4205224bc10860823429202318089014a058ea0842858f2183163be32474318033e81a360c2645010144145ae866442ee03198165e8be36151060c4663034580a208c0f450102f8c6300309a0800880247ff83b6909f0049819060c89c4d52b20804af2c0f012840943042383bbd081484120411a235c1146321c43502626c6a14183137ae9bee467d233f1140406300633034881a3c22c7184d0400440123ffc4d52b20804af2c0f012840943042383bbd081484120411a296c1146216e0c9cb1df46318348d163c183118140bf602fe0c5ad62d40c66061321a49163c200911cc8b1f446b82358104688fd429202318111e0842449f22d580b50135d0abd0472464da4e298efc2009163e8a5b052d029cc10468b3b446301120ec6c27fcdf7428391ffe04ec1e2f08c60abd060c464da3279268a86300633032081a360cf706132b78914b4487034f435590d588d2f034d036c81bb40dca080b8401880a4c7115f5605fa0507b1b08507215b98de4183115b62fab02fd07cd518cc0664068f135b826930258631218c918d48c630633031ac0d140d1e067f094605ff4bb147cdc11c918269f35468b2345d1a348c6603180318c0c6806620659833e81a260c7b065d0327c134e319344db21369632a049a0503a239c2304bb50202e9dae18be0ca263190b1e4597a1801126c0adb026d28c74609c2c790b6405b002002924912bc8498024d0259c081484223c0705561eb70b1e468da34790c600c660663018c819f8c25a13fe094318b781441268a0cc644af218c0135cc4ee135604d804e3a75784af4c37c58f42c791a368d1e4318031980c700c9b032e018c819f830ea62370a0e450599ea858f2346d1a3c863006330197019f814c409b90a0e428a028a8144605120277013b01d0c8744589d21338133607404741a21dc0aac2eee189e21a991a9c8d2f0699096951afc0bb212f5101c11cd065e138f0472587e0c40c6078311b4633019080ca40caa033201a486230861c05f1027cc0a2092ad028003a0d11e4a5a5457d044a91a5e0ba2035f025e80e809f06074b215517fa4327819f81bd73707060c460d219901a3c0d2b06132311c140419e7546a82edc0bbc07404741a264d1b0686c24697834c80d7c0ddb4553060c460582fd80bf80c0a18720ba8101142c790c18842e185fa302c17ec05fc06050c390184c8d1b468f218c018cc0638064d8197019f80b2f449b02579128e09c20a060862858f2187013e630d846330327819760cfc0597a24d84a9089c212bd0472458f219080ca40664034901441255a050004df83a0d096808f252d2a2be822548d2f05d101af812f407404f8301748093013bf518f303c02ab0c2950c380be204f98c2a118cc06520655019900d242ff4095683a591d06a2c70a6d296950e808ba2069781af84bd433f00d181bd7181f0b1e43062c168612a0c26468da34790c600c66064d833181a2c0cfc0607a2f8c5d78c122163c8b0605010c1c8181e8be3184323198193c0cbf067e02cbd0948095e44d709c78239223990c84066406958144151aa19e744f901d01176e05de047923a0d121609935777023f51b0688933b0504724473234590d18863006330320832de866405db817780a20a8d50741a27c80e80899344792bbb81b06890b0697823f50d4c93fe0c188b760deba33ed19f88c630633034a81a3c0c2645010679d176e05de05e923a0d1b8e941e13270400430622579082809ae026c010290a2088460501027293ebe309a163c860c462fa31890c648c6a43180318c18cc0c6b068b034a81a3c0cfe0deb8303d17c40be309c3a3099165e8b070280186798100c07515462f0002ab0e938507231683bbe1d5a603684ea603530191777875685072145014462fe2430e0c0090e6084ee074322f885f5e1f35474b231980c84065206550199019ee0d1e17fa070b9154c3a4e5e722fb917dd231980c840652065501990385c8552055303a591d2687304507213b809d80877074321d113dfc2fb304f981d01255a04980741a12d04b4a896f469782218ec0c28390c18afca179c8bee45f748c26463302c180cc80b1b42a902a981d2c8e934398213b809d80877074321d113dfc2fb305012f1a8398228390c1884ee027603a190e888bf606132346d1a3c863006330345819f81bd73ca10cfc5e690d1b468f218c018cc0d16067e2f338507213380e8089223dfd05520f97a487d20b08b3617c60be25f510c63197d0b1e430622fdc0bf4679a0a14050c177824e497c7a315818b42f9b4749a2a9d7b5c3ffc5ef22f9145538ba891c7c0e4b039401ca952c61cba1ffe2f471ec505525f0505b609510b1e4306294600bf80bf60597a309915ee09f34a9b0b1e57a0860c97bd8bdfd5ee2bdf61ffe2f571ec52f6b17bcaea287ff8bddc39543ffc5e62386e5eaeaf6b17b88bb145e62072e5d4504ea05bf8bdb05d44af601c4d2f690ded06f807152ea285072bd8109dc04ec06fd2bd686fe418311a2c98340d190a0e5751213b809d80e33471b279411a2ca2a80d190e93038203908303c186907372bd1d09d4bd2a141c84ee027603bed3ca03c3a243e867a43182f4697628f66850727cbd37ae0c125166995282fe02fd928ec61a43e5e982d4609219e9211894860cf48cf743180319819f4068c0deb8c1282a90e0b97628e2392840c128581060ec16369bd7033d233dd0c600c66068d81a303e6aa5211825063851658c73860d237280ddc0bd24dd10bd397888e0a978408f2946a8740858b219e939728630062fa8b983062308c0c244252087c0deb06f901c001c0c0e13038601c4021288c824321218c018cc0c9b0334018c819f8bbde5dfa2e9b05558e96850d042515df086424cb5a8b982871e40945c82a98e5fc3c781e8e42520c6428b93ba328b93e97137451731ddf141d0c1a46ada1ab90d608d2f0699034e80d7c06c206ef825e933d450ee5d8a6e4e4b3a04bc132d08fd444982bf8f78c3099090c807612160b1a447ea2bd811267bc6553e22ba1b6486da46dba34bc0d340d3a0353035780d3896fe465a900122d11ba0163f2a94027c01260c38c283918bc2e9f5d3b08e645072356c0d700d830aa888fd82520b2f823922399141c8af602be02ae908c408fd448582828216e88f244cba320d176e0c63069519e7833d233dd0c600c66067d03278ff9c31fc197c42b2458028b951db108d19370a0e44f107368507275cd74c4a391476c96f00aa41eda141cadc845c706b18163e8c1a573da2f6c0bdc0c3207110396c1666061402ab0ba1c0ae4305e0dd48dd646eba34bc1a64069a06970356c1b860d4f06e50a0fd2ddcb80051ca28bb173a2553c739491700aa41ed237142e5e173728a5858fa93c916ac25ea3eea0a0e5453013480aac154f06f70389c5be49ae1028a07c884b68113a0d58a41f880a410b85cb08aa30fba815482a9eb81e35f62e254fba8b8a516041b8505072a29809a405560aa7837b81c4e05141452a7c3836302e33445922f49194e8654444d02edc0c600c630641033881a360cf605512443839988b1a42b0015f05bc47826141c84d202ab0553c1bdc0e27028a0930d36302ddd362d154f0e7122990801040044132dfe8473228390aac2e054701038ec11ec0f2642690553c0ae40a430d7087c38229e8bd346c9a1b290a2809de0697834c8116686d006a98369811240a8f05578232c55d437b81c4ea17221060a0e42b90b78c13c439be15c41f755be9082a15151f0e0d70896d011648bd2481202268176e103b1dc70a0e42692ded87358397c0e78073a555905520e950a0e428a027896efc15596f2c266c099c0774476927c88dd9412604b7c6fa88a7c11c90c18857c29db0dee0713a86b84cd813380e6490311cc70ca20657048a112ce0a9b39190472433d219f10c600c6b063f0320824508cca154ba1218113c234a141ca98842b60420c51ca1afe0507227380a280a230289013c013b409e204ef01cf01cd606f6154f22afc514a8e73073d039a80800860c4737239c80e740e5f039a037b849868e67554e0aab1096c0aa6146b0b6200e64899b04a1827fc402aa76a101127fc8095c89f204f986f4916f40a63024d094b419f6963b02052318c184c889e06718177855142c7d0c188c1a44bf8aaac1cdeab3e164d22e8817640baf15540b1f859702d4e433d233d919ee863006318319818be0c82067d0346c0d000d23064f0334c37a41ff3450b0b56416768db2436d234bc0d3406a606b101ba80ddc2d35060ba30dd17be0c47307b0b1e45ad02cbd14742c9c4b4f229b917be094205278549460bc2c7d0c18acd814e68aaa916768d2f05ad01a981ac406ea060ba2f7c5a3e9bd2467d233f10c600c660691019085a6a0b1a4583053146134200908e488e643062306915ee057c0613223c9188e090b061ba9d7c1bbe8d3a0358023f5112608ae4b77a228c08c8208e080084725674a33e919f68cfc467f218c018c60c660635819101936065c03340336c1a44064806718190818d4200d45090285859f2849a13ac028ec096084da426e223c914dc84e0041582c1c0910854c151704004239210292dd08a530583029b91634989120bd0400440122508128e099742052228cdcf42c79165e8a3a0b722b2711284068046812318c18cc0cd2066f029b92b188a4f06eda915483142c79163e8d1b4347234790d20863006318319818d60c9b0334033fc19c60632067e0321c37a42cb40597a5a7914742c9c44a1029b917be0a4f060ba1ba91a5e0db206dd9063858fa30690c040c0329730400423922399163e8c1a45ad0129014a40b3b4258229b91b6686da4419034c80d34040a46f3835780ddc1891061ba23c929fe42ba126c0a3a1697080255c98b01058ea8beb163e21a4118d60c87163f02f391b8e86e44697834c81ab6259812afa358c1ade0d7e047f0224c4a5a097e458d224fd107e5bbe163e94bb18350b1f54e68aaa916768d2f02f00371c5e742c79163e8c1a560582f39176e0bc202f0030dd1bb48ddb43772377d1a5e0d32034d034e80da406d6036e01ba81ad40d33036d01ac0182e8b3b45f90167858242c534318033e81a06ae6e08008802423922399161c0644064d819a058368cfb467e233f918c60c660635832f81a54064206350b0b914040500085b823c9163488fe13ac0160015fe08fd420521148122e884305670208d0a4c15720800847244732183133ce0c26457b82c690b000b070479223f84eb008fd420521148122e8947023309cb858f26f48165e84a40529012c114dc892f028e05ac858f21a391a3c8c63063301a0819f8ae6e18348dc746e5234bc0d340dda06eb974f8401223990c380bea15cba18c00c880c9b03340aed50d1c8d1e4631831980d040632067e06f4857b00bce46e3a1b911b948d2f069901a681ab606b4035c0360c1bc40dd7062328ad4182e8af6047ea18081634845202c00265d122e842c09510b1e458fa2edc0bc02bc20597a129014a42b994258229b917e4092f028e0305d0dd48dd64697834c81b640dba02d60b3b820022c7d0b3c169e459da251c1b64840a469789d600de0252d08e68c46858f22c7d0c18a9cd0fba230991bc48a020583034c80dc80dd605e72305d176e05e005f902ced189c859e0695234ad18c60c66067d8341837a40b2f4252029485b3c33e81a36069414e6aa08858f22c7d0c18867a467b233dd0c600c6306330317c19f40d03068d8348c193c1bd20ff9a2848142c2b574697836c81bb40de615b3a187017d40c2655b6a375d0d340dca05e722edc0bc022d7459da2fecffa42c79163eab42460ba17700c048c06163c860c460d230dd4abe8c4705e1053fc11260c264c6ca24bc096084a40597a2e8cbdfc2c79163e8c1a46e381ba8179c8bb705e10178056840c37437721a680db40b3b42cf02fac165e8c17425202948c5bc187017d422d745f90c1785bb02e0c0b88200e4305030581b648db3436d236dd1a5e0d32034d034e80d4c0d6e035f01b480de00d6a06b901b081b5406d806f3835780ddc069c0200223991834aaec0fa62179017962b05061ba3119456a0af6047ea1148132e894202542210c11b4091742c002c690cf48cf743180319818be0c9e0c39040a82002200911cc94ff0315223f50b00089304bf26234127e8412041f81080157c8af6058d219e919ee863006330317c193c040a44a384b082002200908e488e6460d2ab21176405e2061ba4ed429fe062a4411a12a011fa8580020905de5132e88fe057b022681634867a467ba18c018cc0c5f06410323c193c040a4dc1a23c9119c0a12091104004401211c918348b0e0c512210c085013b5442982f0815ac8c3742c001619188c890b057b02c690cf48cf643180318c18be0c820645010294eb023ca51ee398e1556a4620c18aa9918350ba2300308e6437821bc91a5e0d3a06ad8359c527c23f6110c120a1cdc8ada0e71042e07350aa28737437684b30a16208e492ad52d127638306213e051aa8498095681371140404b40613230e8e5343ffc0a680a6a02990299c0dec0e6b073901ce81cbe28a55261a39cc1cce885f042f0a2e518be8c624319231a90c600c630633031ac18f40c9b032e0331819b6067a067f834880c780c7f065f0338c0d040d0f0695019080cd80d1e067f04438537a29fa15270398d09f028d5424c0a63c255a0a020280025790a80045002521bdd830623069546e8db2436d236dd1a5e069a069d01a980de00d5e037701a70537c2315061ba39bd188e29cd061321cc913e64ab6546a28bd1cdf0b1e458faa88d17be0bea05f58a84916768d2f05ad0371c165e893604af22d2d12860ba20a2b8732858f22c7d54102a1246978371c0dd40c1745f9018081676859e05d782cbd179c84a405db8b678306230691bb40de6061ba311c184c89f312b484ab439942c79163e860c430e0a6f9184c8de24583034c84ab40dd60597a305d0b3c41860c188c1a450902858133604ce04ad0255c0e648e634818a2aac1cdea9cd14eb8a788182e86ea46eb234bc1a640dda12cc037894e0c2c79163e8bdf05f5813711676846045ad015f0165ea55316350b1e458fa2fc80c0409cb459da23490b3c0b0712ad0b2f8306230691b648db3436d234bc1a64069a03780379c0ddc256906132311c186e8bea4039060c460d21710401c8c1606d9236cd0db48db74697834c80d340d3a0353035b80d7c06f006f3835781af406ee034e08c541cdea99b44cd813380e648e63480fa95a417960c264fba11e594c78398d532e8bcb4b3f060c460d27dc053148c3744b5a311c4ad2309a0c18a8d54fb9028086134235c411c7fe025f427493abca5c9452c3479466c11c9163c8c5708872346d0d1c86300631819e819c60cea034506ed139a88ac6485ba233c090c0bfd42d722d384a986e14371429644575038481c960e9a07a301f101ebca849545ca2a99150473b451b2295946ff81c701e3e0f2b079b83c8d5092a2a0517328ba14ab0553c7374420c51ea29464dc806bec51ca28bb145ca317d0c6486300633019e80c840d1e0e019c2e94728a505087c0e06038828498507275c835f4a4f611265bbe0800847245072a3e1101e087e043f81100110408ef020102028139c051404ef037e9523c9f8d4fca87f791a368d1e4ff1a18c018cc0a1e0334033f00b1c9bd205438a728705aa439099c099b06fba1bf1491c889605d982e0c401c98c146d922f081a5e1e9245e71fe314850923845d237de16ec0b831007275c01b648db3436d234bc1a64069a035301b381ad40de706af0366c0ddc0a823fbb1b90509304ce514528e4509328e914728283935f4a3c2121640662a9e06f60735a8498f83a719c143c1bd248e71b900d7d8a3945176a3922a9e389a51728c5f4319218c018cc067a03210347838067cde154c390e154c382a141c8aa604f10e6e850f24e484e91dcf835308ae880c88ae8f9da7bb8383425cd12de8b460ba9110e46230400458f228bc0a3014da0844102a0c188fff0653819701a1414f8426d230e82ea419c9453c339e1556923a517271222a9e1bda2a9e389e3e0810021ffe133d0763217203e6428391ffe04d204d10ec28597a309917f68b5e1b268d96469781a681a5c0d5b06a7a5bc82ba276085072278809e0398a50aa0e6a144f0e7b82ab1b9785072273813b40e73144c0a1dc737411c90c18a4e40ee8a930d1cce8c66027c01260269406420329032a80cc80d1e13f7212d00a20896f450101400184c88f2461d023fc09b8865c465d218c018c60c5f067d01938fa5c3ffc14c40e7743980389c1bdc0736073d039d849868e6745c72862858fa15584b681ae112c4296bc17a68bd242eb25c2827c012604672285913ca0155848b839be48b805521df904984f9b1e15186f09320445096f941c283a840122399141c888302210a108124411622a3a3f3e141c85160cdf106885531c48856d02a98e6642a98e17428391ffe04d21f1f0a0e47ff81348387428391ffe04d21f2f04ee1d0d044c11671336141d055437d30a0e47ff826a813a404f8024c09ff116ec1a0344b1a31981936864e432824d150ca40caa0679833dc1a3c06300631831ac0a140cfa065d019981a240cd6140c827883e64a0154fdc8aa6058f2183150121dde058d21898184c8c3a02e901371165e987005290a6e93ed02e9c174c0be626cd280243ab22e38749c8091171c07ac03e301c481e769d56141ca7f944f107c693fba553c79dc3ffc4fe8154f0f99276213f809fa52a9e1d5a141c89e20f591ca64819a12d112fe1f453b950a0e53eb2553c4faea4e40ee8a31980ca40caa0332034781556051047b929e550c18934a0501278882ab0f6693ea2553c7cdc9f492a9e397a4fa0954f0e2527bb453109e790a14110e49a28346d1a3c8d1f4c4b0258d0c600c66031a06609194e065c065b0329829ce9b9d134f0a0e48418808d141c860c52720774518cc06520655019901a3c05104f308553c09d80f1b49a50280809680c264e5328b0817440f7245e9a6fa41b8e963240352771427c0126046720a0e4aa7891701ee4a79402760f1b830624d284f0c8c9b432724d150c600c630501032881a360654025a08b0861341001163ca022425726258128e1982420522cf8111404ba4653a19511954863006318319819660cc7065d853ac288428392106154f076f221dc124427563e670472464da4d150c6009f2064104144914427c84794283913c41f2a0ae439ee18348d2e4699a34bc0d340dc70377143c845f9894827c10f582241f1b85bb02e28171c273942b6029dc4e9a8ae60e790ae60713839e81cec1017456f836c90db48db7439c234bc0d340d3a0353035780d38268012df88c453b1e398e141c8b1f460d29ba50bd40bdb05ef0396c0c280f9b473d29bbc0aac04d20401228394e280922138c03ded09d80f1a535481ee114862510452d8208d118c089202af222cd30ec369a141c8adb118f813b078d42399141c8b0e0697234cd1a5e069a035301b480dac0d5e0834013b01e34a022464da19390c600c630651019504df2853a02aa015710abc890715ff08b3444309bc80edc84f8024c04d289de412d8203e24be1de51136453b034b91a5e06d20471055e8401223991834a6d8445d022ec08bc0e530713a405d1b648d2f06ab01b480dcc14a0453b1439858fa30694d5085ce05cf02e7c1f2407ca473b29b240aac0877050729b094d7a34ba141c860c4268026780ed88eee4d2aa68785072155809a426bb46ada34bc1b8e79d61004949e078b29aa8463e87b6456d86f054a208a4307bba353914b60d320411a367811242a4a1e2c85524c410b1e43062405d1b6486da46dba34bc0d340d3a0353035581ac40d9306af01a704d168bd605eb81cf11f348c0f4a4f034591a34878c4318018d018be0c9f3707266d073da99f915469a0209f0049809a506831400a85020c359366933801548737c28390c18a6710737a6e840aac04d20c57096fc11668e63444309881315c1550141c9ba102691bc18507241a0226c0a270289013b04c02263d132ca9988462a98020aac262003c4296fc15b60eca516f060780930538e08e4860c478da1558378225bf0459a80891ee48ede44430326d0c9c84f8024c07ff9269406300631828080a0013e806510346c0ca80c264479212d0cfa42afc4ba22633078da3dc940448c9f516f218d019de2b7a0c18a60242ab098804b7e08b347652221809f004980d01a258d26cc8c6609a2a2f880ca40caa068f1dd4901128c7d1936864e464f2327d0c600c630633018d019f40d1b034a0348c19ee0d1a058f218314c0e0b2f45f18954c181e8b1a45fb10ad8306295690bf80b060c358c0f82ab25f88551a5fd8787a3d9d15b68c7e3782251442a925f882290228cde1418311e1ea5bf0459a80891da48886064da1939193e9ffe43180318c0c680a02067d0346c0ca80d1a0613267f8819c11c911cc85560459296fc11668ece49ef8221809f0134a04b1a4fa00ee493454229014003b1c23f60aa808024521852a43ebc29ea10ee0556122e06b843e1c0bd345e923cfd17440bb720ab0b3b4301257385138a0e85072267c2274968222746f0617a698ae089d08c54116488b352ce8bb686d9236dd1a5e0d3a034e1a6e86ed21bb91a5e069a06c9834cc0db495ae21f86f060cf40d1e3ee90c1a46c183768fffc250c113e48ae315c08b344592200911cc844804498410c411c37681bcc95a610048b1f428d028d8146e0f3e42ab014f11b268d96469781a6845ee0dca17a505560d7082f494af4257d46ed21bb91a5e069a06c9834cd2b5c3069186e8c034ae70db246dba34bc1a7406a606c981a7121d44e90182e86ea4376234bc1a6e0d2e06cb815582274474a141c8c1a430e02bdc186e8b1a460182f08141605800c5508e6460d2356c1bb40de63fed060c458d22bdc184c85dc05fd8280862741831161e0b060613227cc0be40ba30c410c1a46c1837682782265e17c6136a0bf81bd01825057c208d0b1e47ff81519225e2a2a153c8550529c22d880c480b2f430422cfc60941831184c9f96457b833d918c6066603370151915148ba30a410472430622c1c892c6198597c320d189c8c631a550b1e467d08ba80ce40aae20bb0b1e4306217e817ee0c2642f80b2f861ba2ced0bec7dd2163c9ecd0c1911d5122991d682a90f72858fa2e1c0b8c2cee14860a7a46c9a36591a5e069a06ad8353cde0c18310b1c90a316370b8a02f302f1c179405c232fd0fff1cef08931167060c461f830f82a244d644af42c7d1ffe0acb02b3044b00c548f6242da053e8401235bc1afc04be44bd2107849fc356d1abc86b0469781a681a740dc7036d19b6820022c790a14050c088724d1426e80d1b468f2347d0c600c66031a019280cd00cfc0ee887d2c37a4096344b1277a9162624c94419024dc397429ba08008b1e4205224e9084c0b4a14dd0a0e44ef02788733461043df865ca40448c9b464f218c018cc0c820651032b80cbc0d1b03320259c08e489ff080c2250c0a2089f20c6d14258239228390c1884ee027603bed1e1c84f8024c04d283ffc99f3425a014001404064e4a7c225bd11e48c264631830e811fe0cba09b905a8313f0b1e44b1a2589126c78ae1766089645e5112c186f08960f3c9eab822910ae85d998e184ef8eb782002200908e488e646970356c104688fd44218242c0814989411e5055405558f5a8c37014e114a68c6e19f4a29e19f90b1e4e3388b0038fe058e458da61390c60066838f10be3165f05701eb71f33457306c60110c0bd345d10a8b83342334d0c600c66067b82a99189c283909a40a0e451506fa446606f360d5c23f61a641b7a125e16b2141c856c072f839c81cd606f60713839cc1cd424454266028ac134624121cc524400731a7c8822741f0e481904b60507290e41cc484ce05152412889d240d821e06c603e1c240d46c9a34bc1bb41ea6480302f4910048a0e458fa90351b2686ca4366234bc1a640d3a06970356c0d7014d506b7835d8315c09d704ed822cd1164a416440b0107845f4259a10048b1f4411a4db8f584254c29a6233e0737a902873dc41f11e9420093e448e5e141c8c5a0713039a80e74073c073981cd009a4055211f8a425119048c834321218c018c60c660653832bc46ac842e089d27bd03e44398e47360e6351c9a10b836301f0e05e9a2f4917440802458fa2c38479c8a47029208f491b268d2f06970356c0da80daf06d90208d315c0b3b445922efc16dc08a202c3121788e927c7c0db49a6411650a0e4306229fd1b2686ca46cba34bc1a640d3706ad81b1029aa0d4706c5036981b8606c60c5701cc9116488b3428902268110c23a404f1a3999137604f8024c040cd194e8caa431803198195c0cce06710346c0d281f5a4911986b847322839456609d6026a065a0089888ca02420abe840127c8837421f0e0f9607c80104684481167060c4731a7bd118cc064206550196019bc0cf7068f01a481a562356489d234b90d308d334cd9234bc1a64069a05d1055380d4c0d9306e3835281b8c0d5e039922f49315c0bb70fac040cc1ccca361029e2296817868c47061322bdc13ec0b1a4f83246c10c0c0666499f1a0c8507218310a381f720fb1a3099161e11aa062722fd813ac399e10049b180f8702f4d17a48bb711a5029fd23a48a7e42920522c6dbc28391b268d2f06ad85354315c07324d8b022c91ccc889a04eb115f8841839a81ce61bea0df49a46862fa319d26e88630031a0326c0cb81969465b94eb85072134837d244ea10048a7e453fa296c89041b291a640d9e06d303738299c152215cc453e1d868f9a427518c78f2fa0228deb9eda865d2318c68bc1001163c840a4597a7b18e15c2ff04e5c2aacde0c18c019040d1b385d0642067b9ccd820022c7930dc0a5333d71e613fd30c630633033c819ee638a13ae1e1208e48cde067b870142a242cbd0b3c2cee13ac283a15568bf2099c39fe3d3c7ab611fc697a0b70254a08a423f6389037da183486d406ed04f0861bc1a9822c42f4d394a9e9444519e7486410319819ee701a0a50426a16bc2cbe09f0049804b7a329d0ca886300631833e80c9c1bd212c704ce095d0c9b464f218c018cc0c82068d833dce3541831184c8b0632df18a6165f0b1e42d80294814d68542153f18c81a370be305f11efc8318031981a360cf73ef10af745890c2642ee19e785d382f8831042e9c13ec12e218be86324318031980cf40642068f1c6a83d122b1850722828114c264a141c89fd22bb0bef05f70bb6872501d301efc0f8607c5a700d0f5c98750f69143b12f5063006330346c19ee7e5a08008b1e428c01e888834317d0c6486300633019e80c840d1e385d043244018863861322c1858d439b945248c5a4049204a42b60553c1ecc8adb07ada873d1936864e464f2327d0c600c630633018d018be0c6f0641032cc199c0ce2067d0346c18f60c8a064b032e819840cf203400342c1a240d230332033dc1a341bd711140896432aaa26345f1027cc181e84da49b3226fc9a2c11c90c188c26458302c693a980afb44d3827c8090026ce32aa8472458f2183144920b1a4583823c9160c09f20613244b817c40b2f4607a17f09b34100108e48b1e430622c3c0af80af7047923099140c22324401888ad163c860c42c802f8c147c052c0607a2d2d0c480a860a9d0460111622f8c181e89b745fb09a7858f22cbd3df805dc32df0472458f2183143f0a210449b02cbd4430857c057b823c9184c9efc05030303d09b01442141c860c458d22c18184c8be20607a17f103bc11c90c18a203058d22c1c11e48b060613227dc225c215504618809c49d411c90c18857c057b823c9184c8a060288213f112661efc43bf0400423922c790c188f5a50ec2824808148843107408778404a89330597a878115f40c3f061d823c9268a8c0f44870243c16c6213a3a8e05f4181f049803b422ecc155608960f3a0bd382392183116348b07047922c18184c9955424d21a38200211c90c18a13010cd06f5c29c689625036883a008148c5f4631218c90c600c630633031e80c88064a06630332c19b6067a06850348819860642068f054f416348b07047922c18184c89f710d08868c434e8933404b0b1e4597a24e9094868d2126c0be242730b1e4fb9044b8165e893a425202518ce5c10011004847245072183118348cfa467da33f119fc863006318319818d60c7a032201928194e0cc606658336c0cf40d0a0691032bc1986064203290347818d40b1a4583823c9160c0c26430e027dc186e851050a9285542a7a040a4fb90210c0ed0896710ab812b929a4892f0a6322e8842b60bce46e3a1b911a5e0d320289034b81afc102512fd0bb705e103b9d113c262a128e04a2140f04440241222fccaac10011ffe214402572258d41d005be0303010290c408bab4443825bd130412d20800a1411036840a82002200c41d0047244b1216f80c0c115e430623ffc160c0c2644fb818811756896e024c1ef88200211c90c188fff0587881b041cc880310740258937ae85bc02df0181819f48cfb467e233f50c600c630633018d00c940ca7032e033180cf00d0a03240338c1a1e0652033603478196e20f302a0083f909000903048102be80a208c2642ea01408140404b404d3825cce6fc11c90c188fff047922bed18360c3f028827660121e0bbe0aa104724507218310af80af7047923099140c044e02442233903bc251c293c3c3a080088024239223990c188c1a5046233e919f68cfc467f218c018c60c660635818d818f40ca703300331819960678064d034a80ca40d1e0635010290824209202572258d277a05be0605882990af80af71051223c9184c890b0eab8311c0a208c4e461ba13e0176e076845d902f391b8e8dca469781a681a5c0d5b03560208d11fa88d70231058c8a50411c90c188a3f0eab1d5d8239218310af80af7047922308184c8a0602882313909f8888a020d22a1c12e484c209690472430621268126407684a7b995e820022839163c9bd70a71a258940da040a462fa31890c6486300631831980cc00cc6064d0347840ec0b2f4252013b078742c790c1885900499824d80ed0995e42be02bdce90c1268caac100119048c834321218c018c60c66066d81a201a2c0ce30687818c819f81ef40deb8538d0ed08962502a01029082c049a0a03995e820022c7910940426025102528165e85a40607a61105514283940828c824321218c018cc0c9b068b033f1017c80d90c600c9b033d034582a9e0f664e172347918cc0cfc405d0a0e467d0346c39dc8c66064f01a3040468b1e4deb8538d3e6a8c1244b121690f154222c09f4120a32bc1da22a9e3d9a13c43d9a163c896344b126e0d126c80260c48272e17647dd20aa43d6a1a5e0db23dbd0802420e020d84bf427fc3b18894309a28443912c49d911a3d10df163f0b1e4dc1a25892af20c6a4252031ac19fc2cbe0800937409a28258d12c4849a378919ea186f04f809a299f385bd163b85d904814244c897a4224093f847ea53fc61bc1678597c2748fa5c317d18d4863006358326c19fc1bd212c5059e05290b2f855587a78f7342c080a500b1b481f8a9e868da34790c600c66067e1d098fca9f968401218311834910e0fdba2edc0bc805e20fe20163916368af602c002c181526854846132292c0c380823461ba314c315c197b422a1bc1858f219e919ee9cfc4318031980b20064c06570327819a61d074fcd0a728fd8233d939f88c63032a07e7815566306141c860c460d2163916368b02058303839184c9142430e030fc186e8a0b028201bf11bf884e83b190ba205d9837dd126625ca1694050802740674c4afc4438fbc419e919ee86300633033e819a61bd20c619c2a8fc0844383ef0867a467b233dd0c600c630633033e80cdc0cd33ef50d1b468f218c018cc0668066d833f015168a3a3855060c42c72615458dc553c735428393eca183215ee0ba73ec70472430621870184c8b06058d22bd80af80c464479227bca794187013f8515a08e48a8e458d2222c8af447ac65f4296c411c2c7d16a40b5326fb0cb6065d93608401211c9110c088b022c223c9109e090b114f0c6319f70a0e4491058c82050200a08008b1e4de9055e412c699c812c5088b3b3d08b3445922218113410334653a18c01a36110e2659080244732220c088422be154670ba0aa47cbe19f8068c3e5b0a0e449102b983e1c22ce30d2181e0deb8c13856f87c8011cc9f0e0d58a22cd11648d2f044982288f28c34cd2ac0617a0a28283a10048a7e48e92215c8014200915cc1f0e045927c4910ae042a04510514453f42009141c88234515185e83532353d1a5e069a06971acc8401241b047342a9ce55c27d8174e188210bc63de0c1885f0057d8309918942c5a17667bde315c22ce163c860c467d0346cf644230c2414225812f6987711670cfc0deb9a0382df1dcb8231090a8459a61d86cf41a990d508d2f069d036c81bb40dcb0f5691158ddd060803dbc8d2f03530371c37829453222b0d5b06ed06f0531ea4456163c860c464121909190e86300633031ac1a2c0cfc03480304918268be23d930cfc165f0a0e42ec1deb85f18309917e62cbe163c8b7b05bb8b2f834627ae518cc091b226f09ff0f282791c0d189094063311378239234590d1886300633032080cc8109420dd182a3ca10802442b0213c4b342c7d170c7a7e200c9e7b46ef225ad1a6e35ee1b640dda080302c7d0bd08bd342da02e2c59dc36c90db48db7469781a681a7406a606af01a7030406f063bf488a23ce90b1f460d2132011461e740f3d82f4d3d0e097b4913016a0a5cc1af91afc8d824697834c81a740d2e06ad836681a9c0d9f0c791bc1850722898c6f428393cc888a30f3a028a82f4420091b8e86e446e5a34bc1a640d3a06970356c1b340d9e03540208d37828a82041d0a928f30817a134c477ba1454283a2d3c2cbe0c188c9b464fa18c00c680d1b068d0304d18248bf602fe030990be066aa0b6c265e1ab623f6163c860c4609a304917c60be205fb017f0cf34319867e42c79190486424318031981a2c0cfc3c690400458f2248c0df00e2a03a301d201d36075003aa1e2983c701e8884a4304d18248be302fe0b2f858f21831172e0b9b0eff0ed784a30b2f82d90b2f884a232090c848c864318031980c680c9b0334018c819f81bd204b1a25893bc80b2f4eb3199b86b7275446b7c75d03e54311c613430690d5c86b04699034e81bce0ddf03150c378597a2ee826242e8825d478182394106926f2193a19040c8f024408f282002317c195c040a4251098a83c024ea4394c99bf12c708e645072371d0dc88d2f06990356c1aee0d7e047ea25ac13f612fa176608960c7b05e884fd18db858f2680c3bc41de40597a759849d41001338c2c7a0800963b424d199b84f1073083062776015f69d9e030f012d0e53411c90c188afa04810309912de850209690cfc0de91a03827c05108497897e8378275446f147504d23c11c90c188fff024c013e026941d9e4473876d516fc1bd2467d233f50c600634032e034283b488cb702ea230e89b0411c90c189a034d06275f518cc0c9b432724d99195406300631830e809748cb3065d023fcc38c326c194e0cc60257272991304144208e49d980de90680d34188c663aff0472467d233f10c600c660663019088374319819f86f4a18cc680e11fc23ca093c210a13fe0943028824d1412c48cc64c399bd286970356ce764215cec0434bc0d4c22ce1124208e0c84106d268b047243062680d34aa0c660613219080cc8050233b30a0e44f10e7685072278873d42c7d1a5c869c4697834e81b8e0db7059da1710175c2f4e08008b1e464f819a812c4896345b3020c8537c6e7c64dc23c915f69d57061f8510845f827c826e41400cec411c909000902083506be46bf234bc1a640d2e06ad83538e7641831184c8afb4501027c8288411c90c188c26457da312c1206144208e4860c464da1939193c8c9f43180318c18cc0634068d833c80cc80cf7068d0304d182485f00613231281896058c42882240c57dc2c790cd0866a4318018d019f40d1a0cc68b2f8ce90c26858f229c90a708a424665a19990c600c63067d01938165e8b6612c50b1e4e83a319819ee058e4e820304d1a348634064f819a8decc326c0cd072fe163c8c9e06699bd9858f21831168e0c3b053922bed19a48c6319e5067a467b233dd0c600c630633033e80ccc0cd30de91c9c83180319819040d1b067b9c2e8aa78e5f8b191bc18e6f0100116fe0c134cd5034591a348630031a0317c0cd41c91081509b629a5040045bf8304d33540962468d210980c68066a0a710b57149d052830c70c6318c50cfa467e218c018cc067a068f0163916368472430622c0c0b0443b218be8c6a4318031ac19360668067f02c7937a41bdc04b1214e116cc2cbe0800867a467ba18c018cc0c5f067d0327819a61bd205392728412c6883208151c8b4dfc0700d0cf4987338ff049829f10bb3044b0641431ec2f4e08008c9e066982589084c14e2148429ca08008c824321218c018cc0c9b0334018c812c499c30a710400427502dfc14e4883212c709ff34bf1c670de9071fc390a8c824e411c588e35271d51a368a3b0318019a053942c790cf48cf743180319818be0cd30c53029c914742cbe08009c6a468da34790c600c66064d8332c0cd006320e32040a823921831221c605619f8981e463313b7820022c7914e4853842950109812c4895f450d82d28165e981e14850400458f232090c84863006330326c0cd00632067e0102937a40a72429c214a8084c6fc608009c1d0e01870d838801c2e4641270f4321410011a368d1e4318031980cd00632067e0102937a4670a38501c2e468da34790c600c660334033f0e16c443887946f483854851e14e50b1e4de91bd3858f232090c8486300633019a019f81bd20539261b80a3c2cbe08008b1e433d233dd0c600c66062f833e819a61bd20539214e130dc0a530597a1478205411c918be86324318031980cf4064202c722c6d0af8457a08e4860c4575815d858bc1001082c082e04b1a61b4539434bc35a426d849d411c90c188aeb02bb03df8162e998337a50b2f45a5095f85570562862d06f5d0a20935f19f514a21b27069c48051bba862d01441198c866443180319819f40c9e034606f58a71c2ef8823c2c791936066804b1a2d285394487458f42c79333485a41827186e165f1bcf163d05a412c71b8c163d0b7e05bd0b2f8cdf06f050d4c86a84697834e81b640dda06e591158251040a8c3c0db288578823840122399315c11130459a22c9338223f61a5c8d33469781a681b8e06ee222b055205810b17889d1031840122c7d1b8e8dca469781a681a5c0db206cb029fd14fc8522052302ced0a5c208e0bb041821c4e44ea16ac24fe0c60197a0824208e163c849809a5065a509680b3e29f10a0e47ff86e3837221f32141c8fff04f10e77850722788735c6e2137143cea0b5c0b5f138f0a0e44f10734850726df537083e4e141c89e20e75040044b12258d128e049a08150630195d1b01421706cb40e240f3b03e3039781f34110e468da1a390c600c630653832bc36d88ae61cf70a0e4d8c02f4917a68bb705d10145036a60ec6473da13b81e0e9b570d58a34bc1b640dda0d32a40501b2c9b051dbd0d2e4c2f034bc361e3b7a36888d2e4699a1a7130bc0d2f034d034e81dbc86a606b981bb81b6e1b35081c8ef38da1234bcd58c36c81bb41a65480a040e41b2c86cc476f23bcd0d340d3a06a7835d8116688b2444302268097484c64497825084b3415c836549ac6141d0a0e4d93a2788735428390a2809e20278027780e78110e468da18c0194e0e270733239891bdc1b1646e3a52d4d6842f4d17441b0d4697261781a5e0e63435306c08819c6ac51a5e0db206ed0699520280d964731a1a6820668d4f044308b3850726bf51cbc89e21c4f1af947cd2283913c41cf2221c8d1b43472347d0c600c63031a0329c195e0ca60d75a1c49141c89e21bdd0400423926b2910fe044006ff838481c4685720d6ea371d1a5e0d2e089d1ad0860d22f4917a68bb705d10262c34ba06fc46fba2f0817640baf0ab48c3786e3a37291a5e069a06d903658d32c28390a281ac543e322788739c283935380f3b0755839ed09dc04ec057304ccd1e0e8f1b4d51044d835628d2f06d906995355c0d96490d8bd3840121a981b2669aa34ca8d9346cb234bc0d340dda06e502f4920281039076f24d28779c66c930bc0ba2076f2126026945386141c8b1f460d227880ae40e6a0d43234b90d308d33434e266c91a5e0d32034d034e81b8e06ea06e301bb81b6e1a7517a50b1f460d269c022741a6546c9a36591b2e8d2f034d034dc0dc40dda06e501bb017a48bd349d2040e4182e8c4f05b70bc386d9234bc0d4c0d93089d0200914fe8a7e42920208d10ae22ca2232200a0d340d5e315d0dc746978356cc574250c262442e847ec100108e4887e0220097383062331c1a2e19e10a210b1e468da34790c600c66064d833f03406896244b1a1bf1128c45be34409a2e04998963889d114f8200211c9163c860c443f011000df89a1904b12258d128c09330597a33e90c600ca7068b1a0e8d01a683018cc0662033203478cebc2c790c188c9b464fa18c00c680cfa068d83468184c8c134609217c017ee2cbe0c188c26468da18c00d100d1602fa0c1383062326d0c9c8c9f43180318c0c680d1b032a03468184c8973461d0c1384b1a24cc08008b1e44b1a258912640946025119eb83190327819f80963449999e9858f218310ba40c3a0597a17f0607c2c7d17a485e842d30bb6844593f4820022c7912c689624499024cc094809470cd08b2f85e10993858f26688597c2c1862742cbd184c8cfc46330d1e843590dd86258c128239219e90cf886300635832081994118311e50a03129d060c46132281c13ec14421316253a163c8b2f449b013f00a2085020501094e830623099140e4d6a0934199b165f0b4a049b829bd084c102a14a614e2112408a2104711820c9d0d5b484d835790d60869a069d01b681bbe66ce1bbe44561a6406e40bd11017222b0d2e434e234bc1a740dc706db8405c5e9c1a60411c2c7919368c9f4318018d019f40d1a0c638b2f8ccf0400867f2102918d631aa12c6896244990252820542c790f2c079a08bda33190cc886300633033e8193c068c0597a25890b64304a08e48b1e430622bac0aec0f7e07c301631165e98730cf50b1e47ff94fd8caf88f286318caf8c610b1f862fa416058d4200911cc8458445921128085053ba32e60c070ad108db15a504724641041b40c188d1b034a03138613431983194318c64543ffca8cc20091076041e1375069a1aff049e10470a821525063023d914c30573149488038cfc85072145014540a2302890655c32286546141c8bb3329d0a0e42b7039b909dc3bee322e0a0e4ca603bf109dc39be3292192c038d19478507264ac7434200932580efa078303bfc1e040896055582f4d30bc0dc743722372d1a5e0d32069d035dc1b060d7e0354062d9097c84584459a107012d684c82af10a0e42770276c10048896055582f4d0dc88dca46e5a34c80d340d3a06bf01a880d5018b6422c222cd1276084f10f70a0e46fda13b86f742399183489eb04f703c99176608960555812f931922f4e08e4860c423c023ac183c63a611cc8c1a444b02aac17a68dc74372234bc1a640d5b06cf062b90af0057a1527085f0815045846e5a34e8354426382dd4200911cc8c1a4b19062a51074054a4549215e0541445ed198e8cca4631831ac19e4067c057d858e855582258549c225825f412f9200c907e0d7d0afc2357048611e50a0e4c69234bc0d7c0dc704bf228985e742399141c8d5b06ed023f5200c09fb05e7225f922621b920c606046163c860c45eb02f5c304428e853942ced1b6486da469781a681b8e06ee080305e8858f217a80f902cbe17e42d9e112c0bb312fd08024697035dc1b06082344b5136c847322839123c049011fb096b097d08024411a43d043dc1001154e609a133604ce1d8f080246a18625cc3ec2c7d0b948b3b49d90dbf869901a680d780d862781083610f704ce024c13bd84f9015f00888120a160e044e058d2150854f42399141c8c1a4497812601cc6897e4511027ec13f808fd461ba300c161418aa0adc39ba08a4245e10048d43035f021ed083825fa1a5e1a9a1afc8d321a9d067a4c26218c067d412682584269c4d9c10010830290a154c61520ca08c6b19ad0be2184d063019370d164c29868c82ee0c4e85fb82c0814ac158a1604158a163e8c1a42e702e785e7c34b91a66869c469781a681a740dc70377036dc80a42bdc847c294829c418c018cc0cf702c722c6d0af80af730830400458f219e919ee863006330317c19a660a60c188fff03120bbe82392183119040d1b212d0620184d09df0e7d060c467d233f10c600c66033d03478c18418c018cc0d1b067b8163916368af720b3058e485c8b1b8c08060c83180d168c1102cbd16ee05384539214a81476102a14740b7b14e50802443397c082392183119f48cfc4318031980cf40642068f016391636857c057b9096833d121f83342334d0cd486300633018d01a360cf7068d0163916368c12457b90a28737215b873dc200911cc8a0e458fa3069161c0c5e0be0a34b90d308d33469b21a711a5e0d32034d034dc1a740d4306b101b480dac0dc7037501aa81ae406c206d501b601bce0d5e06bd01bb81b460db7081c84ed817a49546028a0288c0a2409da0a3fa21ed106e083a041b022ac132e899645b982dc812d48c1745d90476d186e954a4479824291616846e02ac056a8bde8e6e84378823857b952684558997850722c79163e8ada039c21bd81ce40e5f039a01cf00e740e6f473583898154e177645db82f08178c178646ed255a51a5e059e05a902ebc0dd40e63460ba273809e009de04ed02fc81cc48e664733a1338093004f80bc682cbd19f48cfc431803198194e065229c30b7a052904ef509480c9b45b3a18c0681c200918349039461ba36c90c440c42069781b482ef2082344290213cabbc2009106e083a157d0802450722c7d1834973846c1a1b091b0e8d2f0699034dc0da406ea06d98376c0de809ce0511813c013bc09da0731239991cce9753059da1808182e8c420baa8208d082417232e9d0802442994d9858fa306916a405d608320c17840122c7d18348412041b820e820ee0c3746238300c0c548c1742c002f7c16a40b3b45ad05909143c0a160b4e218c0b6042009141c89ce028a0288c0a2404f004ef02768276a0e6247332399d10468412041b820e8106c17230b6ea514cb8a41001163c850e084a232090c84863006330326c0c640cfc0abc81029165e89472af50472458f25b751bb48ddb4697834c81ac40dc70375035c817a488ab04cba250809508b5a03010305d17be16e40597a33e919f886300633019e81a440642068f044382dde0b1a458382c1811e489f22dd10472447322bd80af8090a04792242c47ec18312d808c264587862085bf028e8126c169e45a5a193918c61a02163c8b1f4306230692d161670450f02858099c0e6345d782ec816768c3745ad01808188e16b14697837980c5485800b60218c019f40d1b0b4e22cbd0be4309a08008b1e43062326c0cf40b1a457b830991a3c8c660319033f008148b2f44a3969e858f218311b8e06ea05e92305d11560bdf04cba25082d388630064d834882d3c0b2f467e231981a3c536e16fc093609610400458f2183118be0cfa068d81029165e8c26452982df814740af70310229b91a468c6319a508e6458fa30691b648db34697834c81ac406d206e381ba80d540d7206d5041dc17a48c374a91a22ac180608f304852265d182e846e02ac0423825442c7d18349664061ba175818841077459da36990c040d3206eb0c17858f22c7d0c188c470601859291a5e06ea060ba2f7c16a40b3b45ad058ec2c84910e061322c3c13e6062046912348d0c600c63067d01938ac6c2c7d0d700d7706f3018a90b00164245ad15548306258ec221c0c26457b82c6920b05742163c8d1b4ac88d1e8b1821bb90d340d332c650802443914b484012219883942009141c8b1e458fa1831183490060433021d810dc0823469721a611a668d36434e234bc1a64069a069b834e81b1c06d2036b0371c1ae406c206f3835781af40da306db840e42a9e0bd24551822ac139c0a230276013b811c4099644cba12a112d4894205ad0166016e404b605d902938186e8c470315216002b7015c9076323d991f160f7247ab83aac1c460f3a07cd03e4c1e0e94e04aa522bd811fc15da450f028581634867a467b218c018c60cfa068d8348c2a4e2cbe2ba08630031d0326c19b604ae44b12126814cc0446151d0b1e467d0346c165e910e0abca4e9458d4183118b4056e07b183d7c1e4407ae077da538115ec0b1a433d233d90c600c63068d8348cad1418311234091b050f81438162415a142b703d8c1ebe0f220382039080f5c0efb484a23209190e86300635834880d2014c6184d0472458f23b191ecc8f8b039703d5c1d560e23079d03e681f260f074479232090c84863006330326c19f81579165f0b1e458fa183118348baf05d902ced186e8b5a062382cbd184c8b7e051d02bdc14dc8544454b0b1a85bd096285bf14ef89da882385072306917841039461ba36cd0db48bb2069901a680d840d7a04b50288c4c942c7d1bb486ee469781a681b8e06da08100bd28699a4e788034155822748d2e4699a1a711a5e069a069d0371c0ddc0db720890b3b425402ebca3ec12a01414265e13c4283a2a788dc74697834b889d4239911fa90a54a1d0aaf84012283918348852042784ed509948a0b0a1d896a8a788b1e82ab044e91a66869c434d034e80ddc0db708031044833d0b1a8239218310cf40d22058d22c18160e08f24643a31ac0d200c2642f90620883125468375420091b6495154697820dc1aa4232e1fbe0fd347ed8fd786978dbb864d8341c277a05c012c708e64507230691b648db3436d236d91a5e0d32034d034dc0da406d606f3835780ddc0da30852a23f5186e8aaf450502c28178444ee165e85c0467d218c0683c318c65d413e025c415f015ee08f24613213f0140c144229ba14822810326e126c258e122e23f615ee13aa11e509360a73a12b9137c269e163c8936026d22cfc4b1c2c7927f4258e096812e20da406e602fc0abe85a5016804b1c309915ee188210048c1a4429051789dac36c81bb440e609d439ee163c8962425722d0849d42c7d0ab88aba45a90231c2fc430690c440c420ab90be204f98620849b0b2f858fa3069173c07b042aa044d9296c2f3e0b002c6a178405e0061ba2ced26681bba1b8e8d2f1a5d086a104708024473222e811760e464713a390d2940903d229f0a5e289108e644630528111ac08fd444b82bf4485434bc1b64447e141c851411c704ec141d0a0e45870296c11ae136c42f00161815ac84ec180f0b1f460d21738173c07b648a7a15501b2c921b179f0a5b21b505240463014f914fe88e34a3e042a90acc055e455d22bf82fc450d00950096a132708e6458fa231811c685660852a157915748b560242136885072453d1b268d2f0515036c88ea439bd1cf451a613be283a0aa8114f46c9a34bc1b640dda0803111f85870216d15ac88a60b0d06c246c3234c80d340ddb06df1446859da17805e743099188c8b06239b0ddf469d06b084732364d1b2e8d2f069b8356c1ab408fd423108e384a7817809fcc16e9180c30de141c89df0eb90fff03e123af90b903d7a179c898f12f50bce45d90c378585112c82af22ae9188617e2141c89df1c5f0b1f4697234cd0d388d2f034d034e81b8e06ee06db840188f543ffc1cc48e6e42e40e7783062283c13e609cb45fb0c268697834b8411c34bc6c1c28391ffe09df1d85060c4280023380a20848844f990958306215f013e40b1a4897108f87ff8341c1a2c502608008414041389b785c10c0f83180c82820022c790c188937041902cbd0b78096242d90303d0be88c3a057b8a8e89de93f5842da265d1a84869a1b0d05be165f0ba704fb09738200211c9116e0e2e438c238cd09304f721d8693e027a304ee141d0c824643218c00c680ca7065313bc8763a126076fc4e9c76dc1df109303b3a09f026ce08008472445b011701c6487184719a38d9244a84f809c609b383bc24e6912861e320c604de211cc8c1a461ba301c0bec0c46457f023f511ac08e34559056a89dc8c1a85e10c3784b509928318033e8597c4eec58f412d04b7c258d16be12ba189e0c520ad10d1e221d04f0141d08024427821484cbc34bc6d942c7909480b5b04e3a303d135c257a160e2c6a140c309a1d7e84980f010ec3424c078288410c9e858fa306917d60bea201d0cae43180ca7834d06ee860d23148189e2b5a163c860c45eb02f5c17b4077843c621e091db689ff04e7813e0138e84da432f218c032e418c013e40c8211e504724306218c918cc0642068f023c9184c89f2050113748473230690af00af30ab90c6318dd047246410323c245223ca18be8632431803198198c0d1e267f05aa094111161b95080244cb221584c9c1198914c2109156c242a1936864e43180318c19660cba04d384da83180cc683180c5f82b3053e855b85ac8613227cc2884319864f4311861bc33d918c6348e0cb8068805f304dc8846067a826e219711974863006318346c198e4cfe128609ff027c01260095c8c9b464f218c018cc0d1b0332044382884318c32743ffc26720ec245c7075c87ff82e3c17243d8a13c404ee1e0f069a0db50a0e44f10277c763421d873f421d86fb43b1910ec39ee08008472458f2183118be0c6f063f03208191e064c06570338819f40d0306898346c0d2812d2467b219f118c60c6b0645019500cdc0d1206918332825c212f40479213e8090492fb061322c180a0405de062721441154484c645b18109809bc0b2f425321029174c4aaa163c8ba7025d22a390c4089b205a50be7820022c790c188b070501848a525c80c2644fb02e9c09748a8e441902d280814884b24310b1e42ef04b54627411c9163c860c457b815f0235410f00613223c90bbc0c4e4914a2a89098c8ac3245b047243062487d25888b02058d22bdc0af811aa0613223c90bbc0c4e456112298200211c90c18929f48a6a2c1c160c10f004792309923680ba70955010290944128c442f0294c2486884e46318234d198e04e804ff851086330c8b8200224c809748cab432b218d018d6064603380120908302a3a08e4860c49382280c141e09ff0281046a811e48bfe061322c69174e1281054721519152c0a9a09448490d15bc8c6319dd0400458f2299814740a3b0597a102912962d9e08008b1e466f2337d0ce08c66031a031ac192e064606930195809048620425d216901364493a08008472458f21831247008f242be013e816348b06061322e9c24868c630663833b80a208ade4926a337919be86704633018d018d60c970323034980cac04824310212e90b4809af0417849c820022c79151c8546451d028ec15340b2f42052252c263431ec1914065403370348c090484ba454721881106609b211870b1e430622c1c24528b1a457b830990bbc0c4e426322a8909c40b6617ff0b07050191e9858384888651032b88ee448845074250c13fe271a160c0502238b0bb204fe04be858da2c1c90d416f88dac34c86abc1a686e541639217a2c6e24061832100488e6452d82b5911b4042a047ea22c9120c479a100488e6429202af9107604640457a22cd122423f6163e8598240311f6085691fe860d2309c0bac473a163c91f6088702c690cf486300671033e88f7c2c790d1c8d1e46318319819c60cfc08a70aa282920231855d419784e5c318c3474415c5e7447882444383d15b61c4a0aac22be188e30de1aae8d321ac706484649a318c0c680ca306590259c4c3c3069179c8bb2061ba300831541ce115b639ee0aa8111f22d30b1f453fa29f9148e44c217862f3a15ec2c6a195c40ee184c912e165f060c48df8471422dc309a0bbc0c4e426322a8917e604a20a590400458f222780814893204b7a12e913060ba604af216f0597c11c90c1884fa04fb10b383062309922ee8ba7049904ba85f70c4685018140885bc11c90c188c7e06410323c195c0ce2068d845fd19ec867c4631831ac18f60c8a032a033282320051045018140811e490b708b20c268200211c90c188a0f027d027d811e48c264244217781544903b0425846a827d051086318654869903788623431f8191e0cae068d915c82392183113cc09e70a21060c458782c18184c89f605d3844b80a402a3a12662cbe174e04ba489702a39126414820aa80b1f453fa29f90a4444c209048ba7025d240cc1264230e2076399e160e23ca15fc311a08e4860c458d22bdc0af80c264479214080bbc04c64244240ec094411aa0aa8443e17762cbe163c860c458d22bdc184c85de02810131920760c4e42d90bff8306230690b000b06061321870186e8c030c550802421c010d0411c1990288441d040143ffc0d08068c05c10c0e86990d7e852d0b3b82d10baa85d1817c031043018177e18aa13ee188215be0a7f440122b7c88c423c9190e8b06063581a4061342918411c364d1b2c8d2f034d037681b94445614fe90a102920823834d0d9685e9a41405e9428390920044a11670adf05218a7f83062315c0c58309a1004843a021b0823839f2172074941001163c8a2f070181c781e940f5202020101821d439ae1004901746dba34e808700434034e0823824c04da8697234bc6a1c163916368472430622c1c160c08f2457d0c2685072439421b08c5a04f10f57884a2320910ee063003cf219a029b4171017062cee10049017443990028800082382430468850721831139c04ee04ef827880ef88eb647aba21dc0f3c85364845a2dfc21228cd3433522f880c600c66031a0346c19ee0d1a061322c6d1894304a160c42de118c208e1aac8d2f1ab705820581811c90c18857c057b823c9184c8c8746358690844788fd847f08fd857b8c26846909cb823004dc82aa014900a7c90a542b30aaf860d22c38838c30ec1894309a163e8a7e453fa14b883c430ec57dc2488507434bc6e3c2c08212e903f16370b020a9d08f242c20c26823922468123623ca0c70066821030b06184d0b730ad50c2643180d1b827502dfc14d68c134335218d068d42c7d16de297e09a4283a18cc33de0a6c8a6b45bf843086978dda8411a149053fc28390a0c0b0a122f0a4716770c1a45f50188855f421ac10e6208e10dc208e1574855e46218aff82882280c479423f510468d5e434d0d33847322839091c091f11fb0c03186f0b3b430105ba83010b3b86278c3782c7215f0479418310ce80d1b02b122c0c613418c033d42ebc59dc34bc6ab422c91166889a04431042844f88f2858fa3069175c05d8201d08e646a58353c11648913114f0aa6153f058211e50bd3481c8bd2845108fd8545a2a7d207c336e0cf4863019c50d5a469b8d9784ff8250c26342c7d183485e005e102ced0bac30de09f0049809750802480fa1a681a6606da08122372d1a7406a80459222cd1146044810470b1f45e9a2f49175e05e0167708e646a783578116488b342290224c47ec266c80642c7d171405c216770b1f460d22f4d17a48baf05d902ced177e30de13fe0943130f0d3a1b6f08f24319231983214283918348c5b03170c378411a36dd1a741a72

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21910 26005 == pos 8 ||| pos 12 ||| neg 32 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 12 ||| neg 32 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21910 26005 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 23, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scStep1C 1 (by decide))⟩⟩, ⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scStep1C 2 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩, ⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩, ⟨(sz.scIncC 10 2 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 0 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 2 (by decide)), ⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 15 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scPropC 16 2 (by decide)), (sz.scIncC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨⟨(sz.scPropC 20 4 (by decide)), (sz.scCapC 20 (by decide))⟩, ⟨(sz.scCapC 21 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 12 ||| neg 32 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b12 : f 12 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b92 : f 92 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 24, 65, 79, 84, 97, 145, 185, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| pos 12 ||| neg 32 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 185/2=92 by decide, show 185%2=1 by decide] at ek; simp [b92] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b39 b42 b48 b72 b92 b103 b106
