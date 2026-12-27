import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 1187857) (leaf 44531361898509)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104984289447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128104984289445) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 1433647)))) (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987297813) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 55531042054213) (leaf 46734143692805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992909299906) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992414602499211398)) (.fork (leaf 57729259987013) (.fork (leaf 44535120453641) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 113813212455051) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130306960629963) (leaf 130306155323533))))) (.fork (.fork (.fork (leaf 130306960629957) (leaf 130306960629901)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 132506252353741) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327403610181)) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804250415303) (.fork (leaf 135804250415255) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930391)))) (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 142662397308512430324252824) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726917660)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374))))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150))))))) (.fork (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123710025212065) (leaf 123710025179297)))) (.fork (.fork (leaf 123709890961569) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 1941613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419347177) (leaf 132507057856689))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775456473)) (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136905641238713)))) (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833435) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4276485) (leaf 4210951)))) (.fork (.fork (leaf 4276487) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4210995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4211023) (leaf 4292943)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4292973) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4292993)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 131953475846196)))) (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))))) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 131955220676686))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xffc0ffe07ff92a20b060c41203f903f981fce87f403fa81ca81cac0e9703a601da40ed40f5703d603dec0f7c0fce07e7d80a83ff03ff8b04c581e4284039e81d6e07a203d635a7c3d841ff81ffc0749076701ea81eee0fcf6b4f87ec83ff03ff81ffe4a882c0401fc81fcc0fe743fa01fd40e540e56074b81d300ed2076a07ab83dec0f7c0fce03ea2ee603fb414910ffc0fff2b5295b20afbc512d2acb23fd81cbc0e5f03a801d441dbc0f5f03e103e181fae0fee07f783eb9afb4d69142b0917d815f40b0703e723eed1f8ed291049708a45ae564f1204fb814044a6c8f16477fa2e9c138f51fe1ffe07616b48a2beab87414910ffc0fff2896956591fec0ede07af81f081f0c0fd707f703eb9ad228afa058381f391f8e892e2b95950f81dfe8a0f2a4e22d590ffc0ba7062b018a4177c0bba02dd21bd50dec8dee4356835780d600da706db01bc41b5c070d06bd81c285dba575942b103eedaee28cd74336232dc0cba0cdf0339033d81a4e0d3f06a70355819f4577903cea1194af2e441caeef04704238a18c50c6487fe028d15df40904979b448302c9c166c09a7023c231fd0990091f4320017b40bca044d031d23c59099c8c2e029444fb8292218c9166e0a4735030524620e57608292218c914deab33063fa2cd8d7cc14910ffc27281148a1e7513fe0f276bb0a297c14cc097f04c30d39509e084600457846c8292218c9aeb80c7f5599a067829222cd80a426be60a4887fe2b9a09ca04522879d44ff83c9dae7657434687a1a25196e0cbe065b019a408a28450631f83c5909c40a3f69f9040042d521549154c8a8e0547829f814fe6dbe19be8670465b832f8199e0d0f032f44f0866ba19b50cdc8cb7065f01980196c0669034544f0829222d590c6487fe04df0138009c20529078b23bfd45228a0f2a03b4a440c520bbe05dd03eed0b7486f646f7235780d60070d0385017b418fe8b3605231af98200214910b5487fe07ff92a200932049a049b01c400e240735073703ad81d6e075e03b0a1d981d9c0ed703b7220181dcc8566248c83afd1d8c892e02b115b7cadc00eae450782efc09ca36bb429222d591bf686ad037a817a45de08a1f02970b6d484141386b6cc14910a6c092f17eea2d1c2f36834e1ffe050104bbaaffd19de8678433ca13280cba0cbe0330019980cd2066e0228a237d08b421fe10bc56962b55b5a7915f4480721e681ff8abe085662b4c12a20ad684462428401c680f5a0f67578c22efe44a414919510071d03d103df81f1cac1b45df81395fe4c3ffc0faa0e8703b081e941edd11820ffc0ea603b801ec40f880ff76231512dab48a2178ad2c55f443a483b380f540f7788c505e203a703b5c0f5c0f7f88c107fe2b46a3b5ca25a3fbe0a4887fe2544159e509320712073703adc0ebc0ece03b723b99ab6a05661ad88f870a7a420d30318214d1b5dc149116ac863243ff144b4ab2c8ff6072f0397c0ea00751076f03d7c0f6007c207c303f5c0fd80fee2ada9581d0ac245f603e723eedac7e89be02700138414ac0529078b23bfd141e53a245df02ee80b7486f546f721ab40d600db60382835ec0e140c5e42f68bb7418fe8c36064f83f1d14de8afb028a03c9da5227aa60a4885aa43ff096d84d34546a2b17227dc141e0a0e028283bfd1e4e879d52360e391a95b123e0ffc56206b1183f1d0a885613437aa1ab40e0a0630457dc97883ff01878ac161e760a488b5643ff031790e0a86ad037a951b01dfed60902dd22ee809c54e8a16ac87fe057d8c96c57e28eff42e3158242dd427ec125ceaa20a488bbea93935b129e9014910ffc55f744fb8283c141c0505077fa3c9d0f3a892e027081ff89b421f3a16ac86304a960c5e83ff157b80ea0076e07af81f0a23141598ab8e55d32aeb15778abc855e14284039e80f45118a08a40e7b03a044629ad88f870a7a5576e0a700e7f03d0c462a5440c0a8aba0075507b3c462870f838dc1c7d118a0e6c075c075f446282922834c9afc1c9c435801c089afa1ca64272af19a544012640e240e6e075b81d781dccb5b129e90834c94464d7e02f48b71d38b4b115435801c0a6bec1ff81ffc4a882ad4212640e240e6e075b81d780ed2876e47732159a545c3ff8ab2cd59a689681fc80fe8072a072b03a5c0e98076a07ab81eb01ef7561a0ffc0ff603e103fbaac8c1ff81ffc4a8803fe344b43fb41ff81ffc558407f3a1ca81cac0e9703a601da81eae07ac03df03f39dcc42d590ffc512d072f0397c0ea00751076f03d7c0f600f8607eb95209a9588ba703140170818ae55564270829580a520eff45dd016e90dec8dee46f7ad6c51abc06b00358917d81b7c0dd6038501ba41f7687fe0567955641f8e8afba77906326a9b2166525ec2d590c6487fe2a9a83bfd177405ba437b237b91bdeb5b146af01ac00d62056122fb036f81bac070a037483eed4b6c0acf12dc03f1daa6c8599063fa18341e4e892e04ff9fb79efd0401829222d5912ec54cd02dd21718172e05ce02e6954410a60053604978bb751af48d7b4280835780d600d760367036b81bac06e80200a1ff8159e058115f583eed7c4a0fc76a0401e7513ec846a442b04de8292218c90ffc54ee434c21a694d340cb7065f03eed19ae067022fb0739139f41c9c4378a1ac00d5a06e806eb81c20159e3e2507e3a2bec452289fe04fd03c9d0f3a860d22622148463fc16a90b6887fe2a3583eed8bec1ce44e4e21bc50d6006ad03740375c0e100acf1f1283f1d15f654d34677219e5196e0660066f819b839f4050145230524431921ff8a95a0f274306d15b82d522d590c6487fe037aa1bd91bdc8def5ad8a1ab41abc06b00358917d81bec0dd6038501ba41f7685e0534d151a80b8c05cd02da352b41e4e860d0567831fd891c3df61f8f09fe642507fe2a419528d8bec0fbb6a52a1386a36c14910ffd527a0a4887fe29e90d6c4a9360eff45078138aa03c14910ffc04e12a48a27dc141c05050793a1e75125d36860c6487fe062fb51a01f8ec48e07dda73910de286ad03841503c16ac87fea82b54810a4907fe0f9d0535029b01ff8a80e0eff427081f390ffc543e2a2d83f1da8e4063069e9317daa3741ff8a8ca2edd2a1f83eed4d34246c02c0c4788677278f6249d4f486b6253a418bf06bc46bda35f90d5a06b006b301c141bdc0e1729ce8c5f85ab218c90ffc54466a212bb750d788d7b46bf21404a81006ad0358035980f3a870506f70385c18be8c37030ed39983ff018c1a7a4c5f6a88107fe2a1f912387ddd17daa10c10010ffc0afa058383f1d125c05012a0408a4519ae866e5934032dc0cc00cb6033b01a600cf2068a12360e391a84a8a8e0258939902a8c16a90b688966453f1abb85ab21ff8a7a41ce4623b8d6c418be86f147e3a1ab40e10541102dd218740f3a89faa811063243ff018380c180f27463fa27f8186e079d449741a585ab218c90ffc0976294381f39a74435b129e9018c118bed3d307ddb4f783938d3a40e7221ac01f8e86f1436281b2015f606ad0384024b8a7d08b76030601714a3c431fe16ac863242dd217180c3405d1063fa13116f660640a4c305244319224bc5dba8d7e46b30385c497a8632464f01938c3942ada9e841c155fb8383a16ac87fe29dda12505dba86bc46bf21ab41acc0705070b8317da73a538b07e3a16e915fe060e0793a27fca5228a460c6487fe0e4e21ac00d900e0e062fb4e901f8e8afb29d78321e9d7424ba9a0c2d590ffc05ba4e5c217180ba22bf1426221380129c3c5a90269ce7a73b07fe02b0917d81f76892ea7310b56431921870186c3ac40b750b5669c22bb750d788d7b435681ac00e0a0dee03182317da7160b870b7507fe030e818700f3a8fc75394a2bfe948c11c50a488b56431934b48a68205ba42e314d0c0c6087054383238390d5a0d5e035801af01b9e06ea038401b001bcc5361463b01868a6ca859102d101209148e05f934af07fe05a734be00b323f1e0c648c7f42c802d390ffc0581056794d60a5363f1e08e2852442d521ff80c38059a024121460155e05ed048b23c59115e04e012db09a683d5005b442362eac508c0eb760c0a0581a67f0b5642dad2c582d522d590ffc05ba42e314c50a6448640030683c9d13fe045c0f54a335d0cd89ea86948832dc0cba0a4f068f81a600d040d2606970275d159c05b442e043e0831921ff818fe8708435681c000e0a0c1f462fa94cc0c38079d47e3b4a45394c11c50a488b564319231d80c340c5f4382a1c191c1c8e0f4356835780d6006b1035e01c041b6e0de603648307d88500b4e42c881209148e0a6f56999a578238a18c90ae004b52970831fd0e1087094385238590d5a0d5e035801ac41b1c0db6037881b380de01c5806cb82d3969c64bd60a48861a0523017e418be870547072383d0d5a06b0035881b280d9a0db7036492f583ff01bd51bdc86ad035801c140e140630462fb4b1ca5383f1e0c648c36497b07fe05bb14a701f8e85812955218140c1c0f2744ff811703d528cd7433627aa1196e065d02700293c1a3e067503410349813ae8ace0252a29fc2b7410050c6486304382a1ab40dbc0dcf037501c20159e0bd7063fa30d80b32f7ea15fe07fe294888a454e50052904ff81e759e240f2763828f16866ba19b9196e0660065b0345c0d18069803450bfba89b41ff815f40b0703e723f1d125c517f293a317d80b4a0fbb678907aa01e2ca2915394027fc0f3ac7051e4f052443ff1498d9e241ea8078b28a454e5009ff03cea259c1e4ec70544a7024bc168e1adb098907fe29240fbba92f81834256416a90ffc0ffe07ff825381e4e89ff022e08a4519ae866c465b819740d3006820693034b80b68d15a453f0305c0a220b1f15bf052445ab218c90ffc044c04d3947201e2cd1f12905b47790b8c05b5025a817e8190e0c8e290e21ab40d680d8706c7036d80e0a500c5bd98131914de862e4274810d50a340a3f0308010840f3a89fb1394a335d196e0676067f83418096473a20a4887fe036501b3409924533426e226e9164e051a051f8221c0f3aa72942328335d576e657a0802863268faa12d40bf45187063fa1c210e12870a470b21ab41abc06b00358836380d9c0d5f06cb8decc099240fa08290b5668a7816e916ed47bea35c8bf6a38f0b56431922e1c0b8851e2063fa1c210e1286ad06af036380e0a0e07a395052443ff0291817ed47160c648c7628e38149116ac863245eb816e9190e0c8e037aa1bd90d5a0d5e06db01c141c0e0a6f4317228fc623418b94dc21312a357454a5dba97b1a2ab0b360c9d2245c112c51b7435683638098884ad04b3865ad0f3a841504fd99bb835d01b040d9a070822622249d26888c37025a08d68292224bc168e61ca16ac863242da812d40bf4515528c3946880bda31fe08e28524438421c251c2c8e174356835780d620d66035c035fc1b1c0db603670365c1afc04c45bd9914cd268812f544a7022fc0b4204824297111d829222918166c061a2299a32991b3e86b10e1d052442d5218c90ffc04e00527814a41e2ca291466ba19b10cdc8cb7032e81980196c0d17034601a600d04068a17f7144d81f76c5f628a921718096a05fa02da217b4a2b404c446c721ab40e101044565907fe049f025381e4e8c1751ad0524449782d1e321c17b416acc5ce4292218c90dea86f646f721ab41abc06b006c7036d80d9c0dbe0372835ec1b2c070a1bc58bb7418fe8a4605fb02cd825eac535426d05608200216a90ac40544054fa154975620a7f27bb05b48200214910b5487fe07ff92a209c8889760272941610ac2056602b283e981f4e07d503eb03ebc0fb00722072303a1c0e88076203d281e981edc0f6f03eca1f210fa28a0f05df943d515f40b0702d281f49125c0544287f214a445228cd74337232dc0cc13e061ffe4f120f5403c394522a72804ff81e618e0a1e420b548b5647ff9429d0b8c05b51265142c8a18a25b6134d016d1a1c486ad03828317d0c3807d2457fab608200a11c50c6486ac035e0377c0df20708176e831fd125c1ea82864a38390d600db706f30eb7d0bf8064605a7224980b40861c1bcc187887ff8960c0fa4858156c1063247ff813801e1c85f6025a8decc098c84c4504aa10050e12870a46af01ac00d9c0d5f020a21341300c14910c340c5f4382a38390d5a06b0035e036dc5dba0a4675bf0b564319341bca100509c02dd21bd50d5a070513582321c318418c9a1285086031821c150d5a070813000c7f829222d590c648c76135822e1c0d5a0630435e038395dba06b006db82919b45c3ffc0c1c07904497027fc3d5095ca16ac863242f5017a00b7486f546f721ab40d600db60382835ec0e140c5f576e831fd193eda2e0a488b56431923ffc09c00a4f0787341690d5a0db602f4016e91bdc86b006bd81c285dba05ea063fa29185d1a29be16ac86f53e47047147ff92a209f585049281ea21b809000481070f839190e5a072e073313f2c39a411c51ffe4a880229023f811fe0e1e03a223a781d3e075427e5875687ff92a2038665031438f039fc1e8c0f6f47bd01f000f8c4fcb1f1f04714292218c995104fb867fe214200a180e36073d01d740f440f5607af01ec81ecc0c7a03da2283c177e374e03d2224b8a00a501749fe1cc887a7a15883d500b5645e7816e90dea86ad03828317d0b03402a6f6604ac0989500203d4a18780f2c89fb754505c605eb01795c51416a94b6c056202a20afc59dc4154a0a488632654413f7517fc0c7b039883a980f6207c403f701fe01ff68a0f05df870dd0e0a8e0e435681ac00d784583176e81f959c8c8f9f626c813801f7c892e02c0cf12829232a209fac4fd0439b01d249fa21d560a48ca8803888393c1cce8a0f8ff14a8827e521da00ed80ee745dfb12ca54413f15177e101843f8b5b1829232a209f7a87f163f62283c1bcc9ca91bcf052465440c3558ff08a0f0ff50fff07d303e9c0faa0faf03ec01c881d0e076203d281e981edc844e0800852442d521ff81ffe4a88057d13cc41f4c0fa703ea81f581f5e07d80391039181d0e074403b101e940f4c0f6e07b781f65141e0bbf058387ccd0fa4892e27b9a13800a520f0e5148b3d8819ae866e43e8a32dc0cc0056202a2032d81a2e068c034501a780aa4bab1054fabfb80bb48a7f05c701021088c15761ffe4f4b078733d880fa285620f540ea894e5009ff03cc21e4112ce094e2382a131135987cc2156c44ee029223ffc8d2085f8066fa17f926820cb706fda37f919ae06ad035809ca00d9406d1036b01bd40d900798451fc5dd829223ffc9e2407d16348217e019be85fe49a0832dc1bf68dfe46ffa335c0d5a06b0035889ca00d7806ca036401b700f309f30051f8259c97ac11c50c64ca88278722c3c162e058c02c7031f81c9e072903a481da00f540f7707bd01fa81fac0fde07ef81fc5177e0b0707cb21f85125c36fb05eb01e219e2436e11f6f05aa55f8ab7d1171d39aa08e2ca882783a12000e5a072e073340d68e19811c50a488632654413b810a10050c0286838d81cf4075d03d103d181eac0f5e03d903d9811f407b443d22283c177e0b071ba701ea5125c4ee607a7add546ecc1b1d45a3bec182d52158857e2a53645c7139a9b5e52a209db08452070f03a780ea8075645dfb6be8200211c10b54ca88275b22038114c08a7022a01cd81cfe074d03a903a980eaac7ef458381d091d1c892e02b10151008d88cd74337232dc0cc00d27034c01a280ae8bab102a922e3c2da4100108e085aa6544139309d2c8406021c010e80e22071e072b81cc00e620e67621922c1c0e4087254497015880a881b224667a19a556e88cb7065f01a300d12055d45c70552a5441398c9d020f8e07b381fc01f1e0ffb07fd03b9c884485aa654401f418182856212db09a68174e2df40d508aa6829222d590c648a0f05df82c1c9c8cbfc94301030180f6207c403f703e7d0fca862e4497038390d600dfe02ff22f7c4fea84005d53815884e3285441d49029fc204416a90c6287fe254402d9818de063803b601f000ff005ac05af01fe992320b0707dd21f311f8c892e02b1096d80a88329e0aa504e01ff9909a095104e4605eb078d85df89ef5b5f43ffc95104ab9270ea26f809c20a56029481ce00efc078243c003bf81df4073903c081de91d5e0e2703bc03bb80e280eef03bb0159889ba8afa058390f89923207795fe4a3bd9174e3def42b1015100cdc9af80aa51c330200a14911ffe4a8826f92209c0e220e26039b039bc0eb8075d075f01d890ed0076c03b881dc81dce8eaf42b3024b80a024dfb1b4322e9c0ec0cdff1d580ec782c081491951009c689170524457d02c1c0ec0876560f98c96c1d8e89c683dd0471429222d590c648fff25441367d17fc060206030181018f6063e0398839981d4c075403d881f100ff007d847fda1e050acc092e0280936c115f40b0707cfa1f95834a325b1148a3cf91f7c8cd7433721414196e0660065b01a600cf209c602fc028fc48d838e444bd212b4127c2475027c21e510dac8dae46d7a1ab41abc06b006d3835e81b3c04ee49a22b3f829223e7d9b528535176ea317938621af20a48cda0626c83179141c050503ca23cf975987aa675603efa1ffe4d8807d381f541f5e0722072303a1c0e8807a503d303db81ede077a66c48844d0ac2056503e421f454d34246c4a690afa58894a8802b31313c9aea8452070f839e81cfe0749254587559b440524829222d590a680a0e16e3aaa250bd205b563774a8826b6a14e01c7c074003d103ddc95163e3a0a48cd6103bf01e001df40739071381de01ddc071403bb0271a26ed2a209a8c0f6703f88399c1f1e073403ab01ed00ff40ffa1f0e024b80a02480645d381f419a9c3ab01f7f05246544016049a8e853622da22fba0ec51314292534f00f6c072003e601e901f2c0e861b43a834d0e42d6c69a7405819a6b086e070f038d80e3c0e4f95174d2f4284038dc1cf607a103d54a8ba694a1cb41d3c0f5e03e001faa545c1001080284704238a3ffc98b24d09440f81044090007320497014049a2c072452db09a680ac43a5d98d70524455b1316941a686f546f721ab40d6006f103851325d0a6c41f183dd4c7a668223a9c0f6407c5992704014238a14910c64ccb54286828780e7c0f4604970140499ac09c602fc017f91bf686ad035601b34225a89bb42568221c08940414420a9339c71c89dc86d7904004238233b90cf08679465b832f80cc00cb6066f819a40cdc040842272237d11bc84614c270ba71069a1bd90df08d5e06b301b380d6404004200a1491138c05f80896a26ed17ac04ad042b8221c1e0e84bc420a233b90cf08679420a832dc197c0660065b065890cdc3bd6081104014238a14910c64cc872649a1158115c4c5a45db8834d0dea86f646f721ab41abc06b0037881b180d9c0dae06cb01c28992e8530029a814d8768284f9461b90fd8319216a50b508590232b05245ad88834c6a828536052f814d039c8c4d90378a1ab40e11133e08028b564319229e814f607412236abb750bd20d7e48ce2359817dd102e98ec4c6043e28cb703dcc100108e08fff03d903d3d5d02092e0280896d84d3405620f54091b0639e88df4553232f808300cce033481145120e21fe96e24c5a45d38834d6b62c4780e8d4b640a490b5647bd11fb10de28de7435681ac40dea0dff1069a8808238a14910c64ca88057d13079162e058c02c7031f81c9e072903a481ea81eee0f7a03f503f780fe28efa458383e590fc2892e02808c96c834a229147dba3cd919ae866e465b819800d30067904e3017e0147e38e442568dbb941a686f646f7235780d6006ce06cb11218200211c195104c07440701148114c0e1f073d039fc0e9a075203aaa1ce18fde8b0703a123a39125c050102b1015105824237e0b54863165fca16c816cc0638072b81cb41d3c0f5e03e002d780c6a44940efd04014238a149195104be4440f8104410dc0480071b838f80e640734438a22c1c0e428726592d81c91138c05f883dd040042d532a2097928538038f01e840f8a0f8f43bc22c1c0f6c87ba44970140445228cd74337232dc0cc00cb6034c019e448d838e444bd291dda7ac149195104bb9039c8389c1ddc0eef03bb10f8992320779477b224b80ac4253645d3cb648200a11c50a48ca8825caa1158115c08fe070f039ec0e800ea703ab22c1c125c0501074323a3d834a2291473ba335d0cdc8505065b819800d30067904e3028fc71c8b6be42568834d13dec7ee0ded0400654412d3896fe8406071b01cc01cce892e0d91310c9160e0ccf4334a1c810e4a8cb7065f015880a8806980344aaa0a5be014910f492d920a48cb7942844b64829232dd90f452d9295104b62257ba2c1c96dc87de449701405d584140496cca46c449701a614d340cb711e207da829232d8c138cd50688f03d3e0a48ca88248ca1ec80f68892e02808e2a519ae866e465b819800d30067904e3017e048d804bc42ff212b5c52c11c50c64ca8805d392cc50a1a050e071b01e880f6408fa03da22c1c41a6862c0314824b80a0207a443d4a1bd9834a0d5e03cb235d81b5c04f8427ca12e023552a2092324b224733a24b83644c4324583819a50e408725465f015880a8806890aa54b18258d218c595100c6e07fd22c1c89923e7a0a4889c695f7040042d5214e40a7407a00403816b80f7087b54497014040aa28d0f434421a250d148d16465b81974197c066003310337c0cea06690337019e83bfc1ea9474b4a88257b03d9c0fa0c4711f7f063245838834d176e062c031481bd50dec8dee592101ab41abc06b006db01b380e1a0d7b06cb0bb740bd20c7f43240140495104ad4220523d1c125c22914337219800cf204bc4256c977829232b241e9c07da596ca24b8834a442803cca148417de329a0ac423a4465f01a141aae092e223c211c10c6287fe07ff12a200a12050a063381958296c3ffc95100b0f072701ca00e90074a076783d581eec07bc03f401fa40fda07ee07d321fc10ef88566027092a2d15f40b07248c81f290fc08fb64497014040ac405440f160daf9174e05524687a1a291a2c8cb7033001988196c06980337019e87b94e3926b623e1c1069c8068238214910c6287fe07ff03ffc188e4a42458781624162c0639072701ca00e90074a03b303b3c1eac0f7603de03f390fd007e907eba1fb40fdc0fa66231019680acc4a6444df013940ef8858284f14a47457d124641f6cb6be5997018c90f9485622524240610dec8dee46af01ac00d9c0d960385017a418fe892e029222fbc148c0bd60264826ed110ed23a88e41df26b62481003e521df109c311ca0800852442d521ff81ffc0fff24d92126409340936038801c480e6a0e6e075b03adc0ebc0761476701da51dac0ed703b723b7c0ee0065a02b3128506b623e1c21e6ca1f8292213941d5c84341d7f4806480c03ab91d7e84e10281078b00b00498507632158a4e0c2be892320ec664f322e9c879a0524475fa1588941289be93a90a062502a138017ac1d620c64c9c10757240610dea86f646f721ab41abc06b00376035bc0d8406ce0386835ec1b2c070a176e817a418fe892e02c2a14910b32179b45238f5bd0c200aee1ff8b389875fa219c0c64c9d644df120191bf68dfe46ffa1ab40d6006b1035e01c200dda0de79329052464e82139409c80eae42812bff9b5da14910c648dfb46ff21ab40d6007080376816150bd20c7f452302fbc567cd3d212ee85d90677219e10cf28cb7065f0198019be0d4e0352873e836f00c4f460723a08292216a90c6287fe07ff03ffc92ea85b205b3017880c700e57039681d341d3c076c07af01f000fd40fee43fc016b00fe487d56231019680acc0a0624c821382134523500bd20c7f5a3d3312a4bd8d6c47c38480645d3840600efc87cc4f1612614896e3eea0c64c4c1576eb16d10d788c7605f702cd80d5a41a47ebd491907dd224ba4bb42e9c2a942fbc9794eac03e6414910b54863143ff03ff81ffe493745b382ff817fe0600063701cc00e640752075381dc40f6407c507ef01fe41fec87f447d7b11880cb40566249c828180a4889c624a0010016b623211640803e79174e0780449702c180c4c8d464352a1a99196e06600331032d80cf20cde0d2f314104bd42be888fcb6be45d38af940c4ca3911f3d04e005eb0f178238214910c6287fe07ff03ffc91248508028481428142c0a17038d038dc0e780e7b03ae01e800f4207a543d503d5d0f5c0f5f43d8819680acc4893248c078b1b5f42bea26f42e9c912a0f474292218c9919ec4de07a72158891d484e5080c21bd91bdc8d5e0358035bc0d9c070d06cb01c280bd20c7f4503123f909c0b06217de0bd6026481491125c12f24523026ed3ce084ad04b38221c0b380795422823299199e8610065b8341827a41dd909c2050211d2232f819f61e2c05ab323490dea86f646f721ab41abc06b006fb01b381b2c070a246a02f3c897017860c648bef21fb040042d5322a45ab414916b62481003bb213840a0409c60292218c99164853004978bb751af486be46bf235780d620d6606b781b380e1a0d97070b817a418fea0a605f782f58f38c10010b548b56626083d390ac423a4465f033ec0bca0bd605e7840991e0c85ba421f013310b8c04a102da21a611a6c8cb70331033b81a1e0661025e2f8642a9416007a3d114d78c4219c7a3c10010a4885aa43ff03ff81ffe480d429c014e40a74071d071f039f80e800ebe03d103db91eee0f7b47bf81f090f8808070202816b80b60065a02b31213115f4302a03daa1491125c0a0624338d505137c04e5027203bbd0f0885d9908d0ba702a8a343d0d10868a468b232dc0cba06600331035380cea066e0352819e836f008df4627b21401dde84e104bd3211a40a440611bdc86b00385442c9ad88c0a890200eef42708140a41a415451a1e8689468b30f95196e0cbe03310337c0cec067e06a7019a40d0a067a0e7d06de085fa697a125c07b54583017640aa28d0f434421a250d148d1661f2a32dc0cba0cbe03300198819be0676033f035380cea06690342819b80d4a067a0dbc0237d34bc897a4627b0bf409d4129a0b5085a942cd47e78292213942030c4b20800847063f6a2298114e480544338742a3f1852484970281811ae8cd7466f232dc0cc4069806a701a9836f007424dc344df9ad8840605fba0bd602f48b71d0bca05c61c743855a206074586af0dae850347e88238a18c9162e058c0b4d05828fc5059002c8811c5891a18ca138cdaee08008470429221ff81ffc0fff23d3a21b810de0438070f01c441c6c071e03912393c0e54872c072f21cc488c4065a02b301c818f6e0e274272824b88f76c43242b102279199e8669465b832f80d300d4e03523c6b9f0e0d6c420302fdd615105aa427081764125c1b224667a19a57fe28cb7065f01a601a9c0678035206de08a4012f20ffc0ffe07ff914dc8d6e477c07f303f9d0fea0e5603a601da80f5807be07e781f510fb8840147ff03e5d8eb689be02700138414ac0a5703c4a3bed7afc3c851e430f3e08b50870843852f1ec0d5a06b0020a236381bdc094f080c098e829231de50cb5165e0ffc470e07fb8397c0ea20ede03d803e180fd80fef07ddb1d7c1dfe84e104970d41811bc88df630c26e790d348d36465f019880ce006618b0f07fe03e731d6d137d1d6a4d36fade125c052443ff01588773484e0078b31d450a091cf208e087fe23988fae47d6e9b86434c21a698e320cb7065f01e7519ae0670046f2237d8e0a0f275d43811648e7611e28e361e7608008fff04478118408108cb6465b81994199e087f113d052443ff014c05dba86bc46bd235ed0d7c86ad06af01ac00d620d8e0367036b81abe06d206f70365c8e36079d5f5cc5dda38c86e19f5bc1a610d348d36465b832f80cc40cd703380198411bcc70911bf0fff237d01f458df8c6d63e670400423821188118f0fe20a48894e028a0149112ce0a3f0262229bd88961b221ffe3eb70f91052442b311b688dd284e50e19918488de2beb71d0d46ef5f5b8f969f5b81c840f48076003db0fa89fe4cfadc8db81c330743024b88db60778038a03abc1ddc0efa22ccafa8df4dd19b03c0c138630c42e9c8d9a8fbe47cfa6e190d30869a469b29a69196e0cbe03310295a2c6414918d7e84e50e1991b086a828fb747cb26e194d3484e038750f4f43d22dd3934dc70cc8d78c6b81df546ba635c0eeea35c0fa6e2425183cdcf4100508e2852443ff03ff81ffe0ab62348a104008220876021e0120009020e46472b21cb81cbe8e66023e117d80cb4469b038a21384125c461842ecc61982922139461ba469542ee017e1fbcc18c90bd20c7f5471b242a34046828238217e027ac12dc02ff211e11bf68906035681af01b7e104e42aa82cdcca143ffc8c881f2208e2852443ff03ff88bec466b447f023fc0e988e9f03a8a1d500cb40e865f5ba1491174e05d91aa0a139439cc1385f0bc10050a488b5643ff03ff88caa8a7a053d83d181ef407be43e083e190f8c065a03db319597e4c448a576ea40f88ce46f35f5bc14910ffc0ffe232321d740ed0076a43b683b790ee4065a23241191c757cfd843b0515a43b05180d8c7b165e125d16ae16ac979b0c39217e82dd410018b9a11c208e285244319219688c54858c063f03f581fbe08fb07cb2fadd0a488ba70de7a139428b0b88742fabf12a30a23d980f48c569029223bb909ca3eb745d386e19714c86984283032dc0f1c8cd704971ea9a2bf1b9ea2970d4187a0c3dca0979460563088fadc7cfc3e7d370c8698434d234d9196e0cbe03310335c0ce006610e7d4589a2f9270ce206414910ffc0ffe07f303f9d0fea07ac07e7917dd8bf08a6e8a610bfa7b8b0ffe78d107fe07ff02b1c0ac83f9e0a4887fe22d9070cc8bcec5eb432d45de83ff03ff81fce8bfa8bc707fe07ff117808a603f9e78b684e00270c5aa83ff1171c8bb23f1e12ce45005dee2ebb44e7c1ff80f9cc5c94dc321a610d348cb7065f0335c0ce01cfa881305ec0b75043e043f01021088811e20ffc451d0f9d06325f4a225d88b721e2c1908b13055dbac5b4435e231d817dc3f524356c1a4829222cd86d0c9e2c2260a18c98450bb768b4e84e0027082958386645aa03ff4595a2c9beb787ff11665485ce9fdee2c1ff81ffc45a142cc03f988b363f9e38660ffe22c0a25d88b2ec5991e2da2e9e29c414910cb4fa520ffc092e03e7315a1370c8698434d234d9196e0cbe03310335c0ce00661046fa237908008470422d022ddb76c35ec5dbb106e0ffc456622b58eff823821ff81ffc0fff034c21a69196e0cbe06678335c0d1c06700563073e808a08451446fa2379120eea220ffc07ce42ecbeb783ff0fadc3e74149116ac8ffe05e791521174e4558077dae7840b748dee435801c2874ff14be0a488b56432d0fa516b6205ba42a5017d40b98454c429b02f5a14bc72710d6006e806eb9dc9829222d590c64bc5b432d0d6c4642285ba429b0297c0bea1ce44378a17a40d5a3e6c33793eb71f2f085e22303c698c9d222584ddc12d40bf413443275052444e33dc582d5232d90cbc8661465b832f80cc40cee06a301aa01a6c04bc4dbc03139189e85c91a8d05b4a2870ee540800892e21f610fdc89e888de446fa32dc118c0464068783518880e1022196c865e4330a32dc197c066206a301aa01a6c1b78884308de446fa1090105e102212ce098742632253884ecf86a0b5487fe02ca823380c9a857542e40be6846f2237d118c046487f904515d9b045085ab218c90d588d5f435921ab40d600d6606fd81c280df005fe42fa82fb84ace16ea0b00d1ee156d1032890832115ad88834c3c1411c50e0a8e0e435681ac00d780de602d4216a5166e707e16ac863042f48b870397cab2c3a9507de43f2215884b6c96e2138d13060c648c7f459b1a5785ab3059839c885f80378a1ab4844686ca038401738979415884b6c05800553215490a8805460200211c11ffe0a7f0204232d90cbc8cbf465b832f80cc006650667819d019dc0692033801a4412f49cfa056701145754e087f425321174090c060a0adb44650f990cee433c232dc197c96c6096016d215f6c96e09049c26882b05f883b1040145ab229e814f60e3f223687b9839c81e040ef00eee038a01df1f4a42ff80e640ea703b881f1488181f7a5be8afae0b3005a84ce1a669d0c3879260b0109e2156c056212db09a699a1c18c939c886f1435681b900e1005e9170e119d857d0aca088183eea10bc43cc02922a300889e13fd222809dd03d08af19622a21968887e389e88a707fe2b9d0524427281599814c219c39042e9c5e3287fe222515ce83580db7829223ffc0cb405dc02ef02efc888485663ce92e8e221f89dd221f4219c3e6cbfa81ffe1e74578102d590b7493fd1c4f0d6c515f4086703904431a2060e4782002219c1f3c07ca221007d08318a18c9181c05e95dfb04714292218c90b3806521f5c0482a2060fbfa2070c4e82188217c140c3e08081104e20a49047146bd837980b5285a842c8ab75863fa1af10b3269520a4887fe032c819683fe416a97fee40663c590f6a1c2e31fe87c61f2611bcbcef11bf040042382106008b00551423c215c40ce28c4e433101aa4dbc4100108e08cb6066f8ea24204416a919ae8cde51aca32dc0cc40655034c035380d4c3ff70b690c271148a337946b28662032a81a986274343d6f1e1a2a160e1f421dee8b070f05047047ff03ffc0adc8ad742420b1f82fc10f2d879e38b11c580bc6087a0436a20fa01df219cc219875750f3086dc88671d7f08670f99040042d530dcd101e049a049b01c400e6a0eb603b303b581dbe08060202016c4872493d409eb10cc40bfcafdd0db286cf01bf68dfe46ffa1ab40d6006b1035e01c200dda06dc21d0818c90b0a859802f48516118feb47919f2331a8200a1491141e120b02f4851616f2613911c57a245c08288a1f1bd9abc55097c694a08e08eae427083afd87188b07578d06314773214080bb21a5e4677219e50cf48cb703300198819be0d0e06a7019b80d4a0d160e7d06de0189e8c4e5cac015240aa28ad611bf43684270013846660c2680200211c186d4433f8665040061a20470829230cbc8690877e49ea04f58866205fe46fda37fd0d5a06b1035e01bd40e1006dc21a82283c241605e91f78ae2bd0a5c1361642905fe57ee837f90d6006ed02c2a1660349a51620800847061a090cf1101c0475023b42ea8200211c1080c08ee0477c2f0a19901df00eec43331fe4b0cc8814887801ffe07798777aff257f90408a2031040042d5225d885ec8539029d01c741cfc07a007bb03df81f0e08070202816b80b60427a07c7214087f9287b545d3815451a1e86884344a1a291a2c8cb7032e832f80cc00662066f819d80cfc0d4e033a819a40d0a06a5033d073e836f01a5e44bd23139189ec2fd030504a6a17c025993706851d026a99628613013c9feec11c185dc42e84477023bc1cae073020f707208238211d408ec074d03a9107b83a150b69174e05fe46fda37fd0d5a06b1035e01b280d9a070806f3818c917ad0b5684ea427a213c02f580a030b4a099205e90e628c7f8200216a90c62bfc960e790aac856c8bff0300018041ff48f9e478ba1f910c4c8d464352a32dc0cc00cb60693819e412f484bc425001021151e04240ae9429747a3b0a8109280b566111a173884523f5e60c3306160e8c14910c64859802f48fd79834886ad0384031fd148c2b3e8447052442c2a1ea10dd8c1a5035681e55147e424284470400423821ff81ffc0fff20f701e190fa09d314e94032f839f406690342834780d500ac60dbc0114508a0887e021f011e10888048e0204214b5196c899772a13fc9608da0d38318a18e60fb452c45ab416a90c6285b205e302f1c18de063805af031980c6a050105eb1099c3c542f583c5410010a48c2214623908fc84988cbe032f019e012f484bc4250012b48496840842d081690847a895f029104d110f389abd4366b073c08d006ad36af41fb08e10b566111b08a87de236bb60e7817387ebc9344845b06ca036681325b964245c846c847142c881684155c04824bcd8fd7976cc2d598446c22a1f78855e86d76c1cf02e707fa9830a04c9095392f282cc02cda112c35f91acc0e1721fb063242f4a18b85e787ce1a7a4100108e087fe07ff01fe9160e0fc643e6224b845228cd74336a19b9196e0cbe0330032d81a4e06a1033481a141aae0679032b025e9097884a002042257c151e084602120186032bc844e42baa265c123c14b60ce024cd0238219c019f6731a0fe085026c2904345d250b071934876584370387c17eeff26080284715ffe1018081b089760270810d083b084100437021d808780e1f039a2ff2541a686f646af01b947f9c859820ab411960bf83b9c1cce075520e7814060e2c1ab40e104bca0c6486cd436721ab41abc070902f4831fd166c41a47ea5052445ab218c9125c0bd603c6b06880fccc1a5079fb06bd166c3feb05e7817850b9c05e9063fa38590d620d970264bfda8292218c90bd23f5e60d221ab40e10070c063fa148503cceb31394c1491833418ca0a48863242cc017a47ebcbf8920c821ab4830c8530176ea35e91afc8d5e06b301c341c2e207918ff0632438401c3018febf8a42e306c6074f639525d660f3f8378b3e583652365d0d5a06b1037881af9fc1c100516acc11b1069a1270093a049e038881cd8081c05e92095105980a0206324a0e873910de286ad0384031fd166c092e20a79057c3b2c1b350d9c86ad06af01bc41af42edd39c9063260968237908c0141d0e72272710de286b0035681ba01bae0708063fa30d8159e15ea0a488570209fa14c00a6a2edd4497835e91abc0d760367036b808d4412d04f789ca03ad414910c649ce44e4e21bc50d6006ad06d781b340e100c7f609689ca011bc875a423001414186e4e320a48bacc1fed075a8292218a40c580b0703b2a24b80a0222915d6601d69147e04dc427c236790d6036be0a48c09e0c6505aa42ff237ed7c3886ad037a81be481828b0704970140481e43fc9438881c9536448ccf4334a32dc197c06980336819e00d1238e45394012b40e30c0f902da21719920411284dd42d5916ec0a7e02dd215450c3a0a87174d04004238216a9114c08a7022a03a39805c8cd74336219b9196e065d03300349c0d300d26033c8e39181b605b45a8d029f82b7416a9151c05c90ae940d60433c0d184370387c0e68871445dfbfc9a052017f97f528dfb46ff2f8710d5a06b0035e01bd40d6a06c807070bb7435f840bf073381d55fe4c100108e0852447ff0283c160e40ad20442ff250a5408a604538115011cc0e8e42362335d196f01ba125c403e05ab26c89199e8cb7034c101990b8c420a0a488632604881e091d5e20d3437b237b96b628d5e0358018a40e1a070a02f4831fd166c179b45238ca685ab22efc0bb805de0773816e97f9006f54356bf7b8200211c10a488ffe02ff2fea57f928dfb46ff300b97c3888a7022a01cd811cc0755435681ac019aeafdd05838283c0dea0e0e065b83a391a4e0d2f034c10199151c0574457321858597c16a916ac85b445bb016e90bd2d2060a488ba702ff237ed1bfc86ad035801ab00d9406cd035a81b201c1c402c201b86bf080923fc9439c21d55141e092e0433c01f8292221b81c4e8e675f0e2283c160e072544970219c807a84e07fe71b224334a32f80cda1ea9139440218270891b108680698465b8333c19ae402e1ff93fc982002feac238427dc0a540867028086bf07f52c01f1fe4a21b813f609ff038c2ebb87174100108e085aa43ff02298114e0454070f81d557c388b070747211b119ae866c4337232dc0cba06600693834980d3c4002430802e3c0c5c85da430282de82b7416a90ffc05744d8522a380b78176a188e3fc442cc02cd87fb2ffa60c628c4e4627a1849f5242f5838ac24b8d914333d0cd28cb7065f035380d4886fe0c649b3e1bed063242f4831fd0e108e174356835980dd806f106bf0bb740b0a73920c62868503541ad3851f84dc8200a11c50c64886e043b010f01c3e3fc95fe7235780e1243f616ac8dbe03728c9f90b9a2afa6058d50620308dee435801c28905c11c50a4886325fd3817f91bf68dff435681ac40d7806de037201c200e180de7082a84e440bd23e1c5f78a120918fe8a47065322ab89b3c2298114e11ba0e700e276d7d052445ab218c97ef8855402f48fe087f123f8f435681bc4179e0aae02f0a2d3d0b980530176ea35e91afc8d5e06b301c341c2e650e0c6487080386031fd2b440bcf0bc30df646fba1ab40d6006bc06f30bb759f2cfdfd0d5a3f7d7ef706f5080c2219dfb0c219dfbbc40617ebed6c60802841022c104014238a14917ed48410023e0415528b006e6435881c387eba8a4640f30b565faf217700bbc3f6102dd21bd56b6286ad7ebf0711039b3f509f6705249fa9018c9179e05e9063fa1c210e1286ad06af037d80dca1fea0bc30632463b3f4e84bb0fc99f4a4fd14179e3f31435681af00dc82edd0ff50fcf4e4e42f3c7e62bf3b435684e450dc80de64ff501ac01bee178608e285245f98a1ab40d7806de037201209148e136734af052445ab237d80bc285b90ff521b992af486b1052381c3903cc149109ca3ec0455b0fc7d1e8c0f7a7d7504714292218c97e20858c063f01ca41d2c0768047d851610bea3f11429aadc585fbb7878200a149116acbecc1f75224dc0938049e073781d74102c040e02dc8fb15166e0598059b01d95125c0a061b9981d690a083ef5435681ae808d4fbd20898f89e0dac0e06031084fa86fda37fd0d5a06b1035e0379c5dba2d3e08e2bed8439f023e87d828b4702cc01ea57dba37874d8ea40613e6836da0a4889f7028201e59125cdcce0a48b4f1480c21bd51bdc86ad035801c280bf0120b0c9d224bc9ae4100508e2841002400d3c50bb80bf722c1040145ab21270207e4e1a0bf064ea7d783eba47dbadbed3bbc3d3d6e9c9dde69e28ba77d6f051514df04004238224b8140c3e081e468237911be88b7022d01021084a0461023c2337d67928cb7056b0343c2a8c181831d41de50a4884e5080c237b90d60070a05033e18877b21de50ac436be44df096d84d34ccda16acb5b11f0e0f9bd0e108e174356835980de20d7e176e8709939c805a842cd02f58179e3e7a02dd217183b52be29480c0f87909c028e60ef3052445ab216e41d5e8ec743b2a1d6509ca04e01908aa1f481ec14917c443e6a6d0d0b56559f108285ab218c9174e0bcf02f482fec17ee0c7f5f22072710d6006b503640f95c7c52be2b42dc840f50b00f89216ac8b360e7221bc50d5a06cd03860f9382b4416ea08028b56449b81270093a0816020703abd0a48844c25190401429222d590a602edd435e235e90d5a0d5e037881b380dca070d1f1822cd80b4c8ca649b0a1270093a137216acbe295f15a16e4773440f620303e230ef30ef647639018835a03638945416602bc4b7d14734ee6877b426f809c0321145eb01dd10eb240621bf6af17202d09cf09f10426081107b67bff3c8d1e83012f17c103dca42d52125439f4abe54d50019c10b920cbe1b4221a40567432d90cbc8661465b832f80cc40d460354034d9e354f7f109c00bd60f0d3df745fbb6c182bc215e9085a15320b04f7d60b3215e20c648bd605e7817a418fe86487bdd22911def36be43c32f23442823ddc480c21bd50dec8dee4356835780d6006ec0386835ec5dba103444973dd58318a1de53e709d3142e3032f843346b3e08008585446fa23790b3208b70653218400c401a8e191f0f2f82002237d11bc88b70212040887ff01fc80fe8072a074b81da41eae0f7b03df03f38773007f65e34828180b043b991e2da2e9c7b520efb5e96a16a91ffc05641de923e5d0fb88b5758190ffe080c21bd50dec8def437c23e5d125c3b9a0356835780d620d661e2901f711b1c06ec06eb01ba40d643c861e7c0f5fc130e84004200a3ff8159e0b0e1e468237d11bc9ea91148822dc08c00f2643f1212a408288421054b3c8f84bf3d6b829223ff80a080506079ba3c9971a08cd7466f232dc0cc4069806a701a98370cef6217de0ca645eb01678f38c3ff87a7407dc42c103ff87ac83b9a1f2f0ffe02708295814ae0efb47ff0f53477aabc851e7c02e9c2030bc8d037aa237d11bc86ad022d022dc1b1c38cc04c3a259c79bc14910b548ffe0283014101e4c8f3743050e34119ae8cde5e46a32dc0cc40d1f034c01a980c4abc2a31210ffe02b20f4bd0b04290c1e2da2e9c7a62892e78a50ffe1e968efb9deaa2e9de90410010b548ffe1e830e7840978897a5d40a12c40b921a8e020421281485c3ff8125c05821e468237d11bc845a045b8e3301e6ebd0607ff0f44509c23cff1df7040042d523ff879fe0efb5cf08ea05097884b102e486a38204433b90cf28cb7033001a601a9c06a578d53c85080c2f3e00dea86ad06c70259c4c3c3ff81f2e8b061e788f3b108c03c8d11bd0ba71e623bd582382b205118cea260802bcbe020a2105408383cc41deaa40610bbc04c2037aa1bd91bdc86ad06af01ac01b4e070006d701c280a48863247ff0f23411be9ea9046f28a4408b40f2643f12e3301e6ebcc50278214b80a2c34e543100c7f82f48c1e87ff0e9fd0e1486b006f704061e34410050a488b5647ff010840852084f02150f28d0a623a7f438421c250e1486ad06af01ac01b1c06ce06f70406078b684c4427001e2509bc84a837eb040047ff0ef55203086f5437b237bd0d5a0d5e035881bb01bac06e9058702b3c791a08df5148822dc0fc484085b4e0af6866ba3379196e0662034c035380d4cf1aa115ef1f61abe86b24358035980e1406f8080c0e9fddeac3ff878e83e5e0e10870a435681ac01b1c0dee080c283d85830237d19ae8cde465b819880d300d4e035306e1836f0d1ee140cf19e5218f16e1ffc0f975dcaa32d90cbc8661465b832f80cc40d460354034d9de7cefb84e4c092e07ff0f09577a23c4002c10efc50a48863147ff014180a080f26479baefad71a08a4e028e0335d19bc8cb70331035380d4c24480c75052442d523ff80b043bf14283014101e4c8f375c682335d19bc8cb703310347c0d300d4e035306de0785405b445c79aca82d52d3e116f4061505672bcc82922ef55194e05311d3fa1c250e148e1646af01ac00d6206ce06f70365c781ea9ec47ff01764370c8efb534d0efe03ee416a91ffc05821e00215840ac80f9743ee29a684b6c239116fa02a99189e8b7e0b690b5647ff0a7b177f40efb5cf0908287ff0ee6d16ac85f805eb02f3c099205ba425a84dc87ff03bed73c2ea1a0a488a6e029a3bd58318ae34119ae866d466f232dc197c066206a701a140d4c1b781c75014b50a2418ea080284c65bd98de444f7c313d5eda313a08c2237a0a4889c61dccbbce87ff3bca82b20ee6c7cbc16017bac3ff877520efb42813bc582b203e5d0fb8843402ecbbab87ff03e5d1ffc043402ec82f3c77720bd603c4ab7fc0fb8856439910b5647ff037ed0d5a06f502dd217187244856102b201f714d342488534c3b4982d529a69dce43ff81f2ebb9a03ee215900bf005fe46fda1ab40dea0bcf05ab2eb882dd4de402da41f7110ce9dde1ffca4320a48865813933b928200210c8086010221ffc3b3145d382edc41a68bbf07cba1bd91bdc86f8477da35780d600d66027081b180d9c070d06cb01c280d64092e1da7a78b076aa8ffe02808ed240fb884004200a14910c648ffe051f817e0767a8887022502f580bd212f2420a21e2518fe84ad020a830dc09788ca64677219e10b3a0cb7065f01f89196c0cc70cb122a38362810220a020ffe1da481f710ac8058174fb0ffe079ba27e83c583b491da087dc87ff015884d342488465f019a40ce01dfe521705f81d9ea112809744bca0a48863242fc02f580bd204c919430c7f820021549154c884704170408829223ff875b089f70294814a875c284e507cbaeb8d0ac2056403ee29a684b6c0bcf1d72216a916ac8ffe04ff83c9975f405ba42e30187412dc05b44200216a91ffc0bd602fe01e25754e24cc465f0331876068afa1d6e2eac50a9c0b7b02a30d1f4204410054a66a4ca0382adecc0d5a06ac037c8de6020a41bd50dec8dee437c21ab41abc06b006b3036380d9c0d96035906ca508028524451f8259c0988b7b304a7010510992a0da13f63cde69e885c6756d0ffe02808efb82922e3a0537c2a1c57b410010aa48aa642a3250c87ff024b81f2e8ffe148603ff8757e0efb5d61878b075563242758f066e5c65219800bac04b045170ffe1d4a0eac03ee4183063fc17183c580ffe1504b922829223ff809ca0a0f1d570eabc756007dc5d5aae3a1d5a4c909d4a4179417ac05e970ab2b6c0b55056275510ffe75570ffe02e30ea850ac2056403ee27aa1d51432d90cbc8cb7065f0333d4fec1605d4b42d591ffc32421d4a01f710ac41ea805e7816e975148afa046fad23446f42d5927f6ea2e357e84460667a32dc1a2e068c17f7055d8dad063282f4b11d822c047882460478845b08df829222d59138c34f45920ba7f87ff0e9f47cbc149172ec18ca1ffc3a7052170400466fa19c172e88cb7065f033b80d34246c0d5b2109825e416a91ffc3a591d212e9a1094205b4534d3a5e9d30273e919be8670465b832f819dc069a64310ffe1d2e817e03ee49a680ac4246c14ffa3a48292216a916ac863247ff0329c0cb00caf065701fd918fe85d90385286680d600c4f46f70e6b40b74897a45bb033b9370e16d20a4885aa47ff0e7d80fecba2a4250816d10d308cb706770271864808ba71069a12f10dec8dee4256835780d6006ce06cb01c2897941491743a097a44bba2e9c095a09c602ff2c9081bf686ad036501b34979410010b548b564318a18c919dc8cef433c232dc0cba0cbe065b0337c19ec067e034c034fc1a9c0cfa033481a1439f405b44eff02dd80b748dee435801c280bca05e9063fa19200c748a270266226790990843e7317052442d522d59188e05d90e98a8668197c06a804e306de0189eb9ad04bd233b9196e069802da22dd80b749f38666504004238216a90c628ffe02e30e651174e0bb703fb23e5d73341cfa1ccda74c543343943065f0339c19ee0cfb034281aa009901b7806272313d735a097a4677219e942808cb7033103258192e0cb6034c034580a5a85b44513016f816fc04784266ada140aa28aa6422681021084a247e080085aa4250812800b688698469b232dc0cc40cee068781984097884084213015450ad0056a6c8b0ffe521705aa4338273dd67928cbe05bf9cfb82fb03ff81f2e8bd603c4ae5dc0a48b97d04e3398a9cc484089ca039228318a1ff8095c1ac0422281474089c84d8426b226580be286490a5b052447ff0e5980fec865804e338f99cb4b9548657832b863fc16a919be8670465b832f819dc0d0f034d016d148d82bec12f50ffe1cb30e55c3fb418c51ffc05d916ff874c5433407dc465f015280d5007e24dbc03139189e86122b150524432c02719c9141491138ce50611beb94f11bd1ce512f504004238216a9116e045a0ee4011e10b68a46c0230812843c7e25ea6dd69d0039f538ec4292218c91ffc0ca7032c014c4195e0cae03fb231fd0bb20709470b235780d6206ce037d0365c17ac0789426488668189c861005d32dcb0095a0f374d2f2e3a90a043ff871d838f11c7c81fd90bec05fe46fda1ab40d9406cd038409ddc0fb885e90319231fd0c900bd60318a3ff80f1284c90e80074c539f40cbe034281aa036f0063a4513814b50a3438fb03f122bf86e66372c1e6f059d061f3214829223ff871da8a0e028283c991e6e892e71c70ffe04fb814080fec85e9622b0afa02f4b8e2832a0309862741491143e05320533b02d923604bc9c651ea987ff0140471b885f503ee2ba05485c18c90bfc8dfb46ff21ab40d6006f9038401bb418fe86481c5c38c3846fa237908b208b602310231c816c335d0cdc8cb7033001a600cf2246c6bc90ffe03fb216194eee05d910a0030f80fb89a5e42a5012b45d343ff80c342141190a2e2c857d61f720b3a161210cc389e10cc1dfa08e2852443192bf7418feb4d314df0afa058388a443d4cde0c3da437ed0d5a06cd225b389d425a817d8268244b610ce1e9208e2863247ff0e155161e0b1702c6016340b1c0e4f03a483b380f540f7707e7a1fa81fbc08fb03c42138027fa38861f2d37830fe30b565c38a1ac01aee06c806eb8e1a912dc0b9f02e88174812de046909eb04f500abc057c02d323edd0fc28afa57e30de606ff016990bfc8afa02fa8e15c7dbc1005089804c65bd98e18408288435435621ab435a410050854084f02fb04f5827a8056002d323edd15f4277716d007f18200a14911ffc2c33181e06d946f64380d4298012d4098884c65bd9824f810bc041442150e0c4707c383c43a403f390fd0dafa1ffc38230ed30ffe1c1b81d081f2e87cc6d7d0ffe1c1a2e08c74bc3ff8704cb8231eaf04004238221bc08720715449701380364484cd43342197467d43ff870460f7b70452ef03b53052447ff01fc80fe807894270024b86f5437f943fb2245c0a4031155be6a3cdd15f405f504fd81f713d50334f11bf052447ff029bd5fba07f203fa01ca81d2e076907ab83dec1f9c078947cba138010ce04715be3211e4096a0401431923ff8089804c65bd9810d5085404281bf101fd94eee07dc42fa817f927ac0dfb5bcf21ab40df2070805d32327863fc2d590c648ffe188aa2be86f9a85f402fa82e7818fe87dc4384a1c2957e20d5e035801f891bac06f0037402cfdbca418c90bfc8dfb435681be40e1024ce174d04015bdd813196f66041455efa11c50bea05fe49eb0ded4a2f411c516ac8b9f02e8817f964288dfb424837ab8c3b04018319236d90db886ad035881c201bfe6c323fe8120a0c648ffe04b7813194eee07dc42fa817f927ac145e46fda1948cdec3ff812de04c653bb81f710bea517a0802896f05d3210a826342b3c2be451782db0131a085010520b00b7d2196e066006a701a950dfc10050a9a842a021704c69bc1a14200f5407ae6d7d377f43d903f780ff2dafa6d829c330238a18c96dfc850c0286814380eba07a207a303d5811ec08fa063d0dd386e9a8afa1bb10dd901ddcb7660d8ea1250140cdc9216ac93fa1b6d0502049736b582e30a3701e9eb75502fa83bb90bfc850206ffa1ac40db81b1d424a36b5829223d3d0bea05fe4c9d237fd168ed3ea09c0daf26e1c8494050302c184eee0f4f5b948dcad0bea05fe46fda37f91bfe86ad035801ac40d7406d603640379c0b4c859803d4ada556e620796430a89a913944100512dc09ef4263210a0235412e426e4dc906d6a3bba168c36b50777264e90bea371903c7218283d528cd7466f232dc0cc4069806a701a999e042f3c16ac85ba437aa1ab40d700da7038003078311884a909dd052445ab229bd1b6c86dc435681ac40dea0dff02ff22f3c0b7485c602fa8160051b83d3e6d7c8f7a1b7d21380e1c411c50c648b061aa0a2c3c162e058c02c701da01eee277707dba2f59b70c102108c211e20bb21d280e98a32f80cd20cfb067f01a140d501b786d9f052445ab217e00bfc8dfb46ffa1ab40d6206ca036681b901bce04c902af22d3d27f8853002e904dc8238218c53b4e0c4e4627a6e0d0a4a051d028f011e132c4863a443f013511c5c3e580f9a07a41aa0a2be9908c2f58783c18c90bfc85e905f7817d8648431fe080084705a830237d11bc88af045b8116808b8046003c72da6d1abc0dae05eb03c1d3a501dc8023c26e7808c4046103cb2102109f28610351d0b56436a01c0409da89de42e28c1e9b46ada450f440f775fbb368e17eead41c3d4cd41c3f0c3bb81df4bf760a488a6f450fae7b829b2fdd829222719908c10f8266c11c10b54863147ff03ffc6c8ab66a4304030380b688698434d232dc197c0684034b035180ce006a8058fa73e836f0063a448703139192e14b66cc8867950a0219800ca806a5189f0400425e225e96cac8cb7065b0337c0cec06981af2073e847c40966421208de8200211c11ffc0fff066781a581a8c0c4f429606de10caa06a8458fa32f8090c1ab64423044e82d52d8dc6bf49b78432a035390d50a140065b832f812f48692034d0907856bc10010b548631430401828181c05b4434c21a691a6c8cb7065f01988199e0674067701a100d240d46033801aa00cc204bc44bd273e836f0063a5af623139192e04020423014b5094c8997089d04704292218c50ffc0ffe07ff82c3c0b10058902c5039381d9e0f5603de03f390fd007e907eba1fb40fdc0472023a018d81f4c865a02b335e082d52313d1a8c8d474352a32dc0cba0660034c034980cf205b4456ba17004bd410016bd004084417856c8200216a9083205c036df05aa465b01a606a3616d20b54892e1ac1218200c14359002da26e786b9c84b0025e233b90cf28cb70330067550cdc08b711bf04005ad0a32dc0cd40d271ad68d6f80978897a425884019119e08b7020c82379579015b208008679433d219800cc4066e068b0237911be88cf456b010940aa21f2a1bdc90344358035ed76ec16a9184e0ae74232015c9200c85ca045b812f111be86794330066e8200216a919ae0cee046f2237d097888b702e48172809620408432e2197419ac069402b908cf820021a611a6c8cb703310335c19dc0661046f2237d116e040842120731c25e43ffc6aea8baf0dcf217640d308cb7066b81a180d2408df456ba22dc2a0cd5600f34b56f430a012c066acd42a6a30350a5ab3a32dc19ae0cee046f2279c25e416a9196c069802da2d46d19de8679432e819801a4c066e02b6a2379116e08c7200d04f11aa28d50012f48cee4677a19e5196e065d033001a841a4c066e0352815b511bcb50a445b8b20830cc17180a4889c60f9d8d3c5908c16a96a5a353402da2170015ae86924693232dc0cba06a106a3b52e834c21a65196e065d06a301a880c32d42a0b54b52602da21a6159028cb7045b960682d521700128e0ad7434923499196e065d0803219b008c8237a6a1a10020b5485bc5835040042d5235190d4a8cb70330032d80d30067902da26e780978897a44afa3dd8312a189937366e7a45228cd7466f2ae99196e0662034c035380d4c1b9e0dbc2f7282922281d08a41ac40db829be0b548c4e42de062585eb078583192c9080bd2cc6e16ac85e919290d05d0b7005b902e3016d468ba34721a7101c85a43414910a0827da124c168208e2852443192d3491c6e1da946fda37fd0d5a06b1035e01c201bce0c7f560ca1949a3ac18c9692484e00270814a43b528dfb46ff237fd0d5a06b0035881af00d9a07080376838380db80de7063fa17d0697634a9696705245a53a283c0c3432170e1e0bbc10a5cb2ea0a48871403c121df05fba3479030d02918690a2b9014df0c471a50a100508e2b47a443b021dc096a26ea0c6487140ed4a17d81bf68dfe46ffa1ab40d6006b1035e01c200dda0de71a3d0c7f9a4321ca00e642cf20e49332c08a1040042382cd3d116e048c023088c402044d1d1a3f4149114bc0a0f050732fe82922bbc10a5cad5e630018ca087c08b708352f72189d05854238a1491567c859905239573829222919903411c50a4886325677017d40bfc8dfb46ff237fd0d5a06b0035881af00e1006ed06f3831fd166c139102412291d59ec100108e2852442d522d590c648539029d029d814ee0e3e03d003dd8100e07b55a1ea17d40bfc8dfb46ffa1ab40d6206bc036681c201bce0c7f459b04e4409048a47152332cb823823ffc0f708562054fa343d0d108689465b81974197c0cdf0346034fc0ccc0d260334873e8582e8524431921ff8137e04e10777a76a50bec04b506fda4d040d5a0708063fa1920148c05f2026f2221c2aec10010b54863259f1a14e00a72053a053b838f81d7c07a007bb0201c0f6ab24217ee831fd125c3402427002f583c2411c11ffe33f203dc21588153e8d0f434421a25196e065d065f0337c0ccc0d260334ac1785f702cd8663485fe592a237ed1bfe86ad035881b780dc80de709b3a2ab85a7c15d8caa4100516ac863259c6229e814f60e3f03d081ef00f8a0817040f01ed967621b40063fa1c210d5a06b406fd817f917ac078542700cefc60b840fa19be86704338a32dc197c066206a301a680d521b863e3b044c0583810d40f74892e19db88a453d5040fa13ee050104fd81de11e5c8967098d052459c901ee5673089f702948c17113f609ff079723c790a420c3705f78c85c08e2852442ff2c8511bf6aeff42ce01ab40a2a06bc09050bd603c2a138060b88b07143f87ba85f702cd80bfc855e46fda1ab4372418c9670e875c648904504443892783192cc8066ea1b40063fa1c21648486ad076781dc40ec086b406fd8433c0bfc8bd618e3a2ad881fc11c50a48b35b45f702cd80bfc8dfb46ff237fd0d5a06b0035881af00d8206e403768379c20aa1391176e81209148e32cb42c2a2bb8112c249e665e33580763b31299aa81d8198948a30352ccc490ee20ee753bba138017ac1d6608008470445b8116808f08cdf4338232dc197c0ccf032f06afc204416a966788b5f07fd21e010a0405d95819333603c1291b064b62df415f787e68dc30b7d0154cac0156d706f54de905fe85eb07748767b312827002f58787c16a9199e8669465b832f80d180698034481571370c0aa642a29aa183192311c160e33164767b24499890c7f829222cd865968a4764a90b5643192cc440ec0ba7217dec9020a4886325964a27dc14bc0a0e0507818a865fc0c7f43842c9090d5a077103b2a3abd1bf604e1193485fe8318a1920659632e003c003bd90eea8ef742b10117064b0854404970237d09c00a4f066ba19b10cdc8cb7032e819801a9c0675034101a280c748a9f460b029f9942c138465b407e403ed2afad0bacb7d250fe07de03c8a24b845228cd74337232dc0cc00cb6034c019e448d804bc523a897a85f702cd990a414910b548631431923ff865368600030081cc80ee205ad05af818d00fc8b2420497031fd654e8ab605f702cd864a8891705238c851186e079e423289ca119ae8cb70693834bc165e2b9e0fbc85621951a1385590c1ff817ac0f174270094d90bb4869c4f53069d85ab218c964da05fe46fda37f91bfe86ad035801ac40d7806de037201bd40e1006b503640379c18feb283592f1082852309bb853f812944ebc2d596500076521050b56593b90828200a11c510ec043c020601c910a9a2afa08028e26020706bf15dba054d192d83b1d166c16c6169f325c43b2ac97864bab25b207f0cd74337232dc0cc00cb6034c019e448d8097a51f104bc82708bc38757cc90c31949a6857e2a46c5be90ef643baa24b813fea1fa16ac979b210504014238a18c908240826023f039ec0e80074a07538103411ee0e86591e8c90139cc8b56573e870a85ab24fec2ff4231c204414910c6485c602fb017f91bf686ad038401c3018fe8a4619100acf81d1eabf103a32b30456580b36039ca1d5936300ca64281017641cee861015f28ae99394413840e729da942fb04d041bf6b10843568d6e9236097a8292214c0168e05fe4de91a5784a3097a9896017a40a48b1b344fb814d438b486b006f701c081c1cc81617acaf7e0802847142922c7b063bc84120413039ec0e80074a0753811e811ee073947432bb6409c2092e18f00410d4eee1ea803ab228383d5239da080284100208838dc1c7c0728039901c510e429c3c42708c77d5574c35a5d021c9255129016170e02f58179e31ce18eaa3b3c0f78bf7a63a48538075f2fde98e621d700becb99a48d892220ee207c55fbd31b818e481d818544c7085fbc8eaf4763a1d651dce84e15bff052445070c6ec5b8e8eaf4763ac6d03acc2d59173c0c1f0c5b077843db21ee50f0a84e15d0331a2429c038fc0e8207a103de01f140ef084e103db2c69d60d6bb765512ae1c05eb01ee55d021e1663088e26073781d701d7c0ecf03b883abd09c2076058c90aa255c380bd60763aba043acc18c95dba86bc46bf21ab41acc0dfb070b817f918fe8bee17d183b1d4eee3b9e622eb11503192c5f818fead850e11052442fa017f91bf68dff435681ac40d78070c06f38c56462c8892f024c0bf7538788e37071f01ca00e640714439a2b3b80e4284e016ff904382d427269202c8599071b838f80e5007320390a1c9915f6c0ca08e28524473d81d000e940ea7023d023dc0e728756474321384125c277718a42410d0a60aaea08008e7b03a001d281d4e073943ab23a1909c2050202ec82c184eee0746459b02fb8194c861015d306a3811bc88df5148822dc1d1e840843100231c73bc100508e28976186aa1048104c0e7b03a001d281d4e040a0206823dc36ca310b1d0d0632437aa37b90d5a06b017d1a9eb85ab2ba70319418c9621a0c7f438421c290d5a06b006fd9ca682fa018698784c40c0eacae9061dd044c025a8b30509bc8ab6112f052445ab218c908980a0f02f48c0f0086a098e42632a3044eaa0c7f57d1a1ab40dea05ba42fa017440bfc9d9118bf277703a32c3740bd205244319211305982303c186b231fd086a05350384213190d5a0dfb61b70bee059b14588319217f917dc0bcf13aa8c7f973f0b568200a1491613c89f7029a8283c0a0805060dd5817a438b486b0035a8c2b908200411071b838f80e500732039a21c651c5e9bc3449702c780b04060a022e056b111be8615066ba3379196e066206a701a9836f0189655129016170e02f58614e10cf0ed4adc7829c01e840f7807c507c7a1ee50f0a84e013bb87b68200a2d5960b63056429c029e80a7c0e3f03d081ef00f8a0817040f016d80bd22ff003db214910c64844c18358bb7438b4aa8943580b87017ac06b503628375c1c1c07b943c2a10d40ac404e004c729a684eee04ac572023e3d0ca00630463fa13b00e109c264356869601b6c29be0c6486bc46bf21ab41acc0dfb070b817f917ac0c7f45f701e155f4607b9427009ddc7c7c100516ac893707130bfc0d81cc13438b486b006f70bf7d08028471443b021dcea24100508e2852445ab218c90a602fdd443b021dc0bd20bcf174da12d43b528dfb435681b344dbc2d590c6486b4435aa1ab40d6006f50384037f836ba31fe0b8c2aba03922a37109c070f20a5cb6d610bc3029443387b59460010055ed0300644fb8c04d082004110db282d5910cc0a0604fd827fc0e288734438ca38bd098c8bcf1299a25b94444bfc05d1c300f57f92fdd9544a219c10cc300a57c30eaf85ab2b71d173e04c60ef32fe95747018c95fd4086717f80bfc85fba05e916e3aaa250be80c7f4384270990d5a06f102d4216680afc1f265f0c08661d5f0d8e578b9bab8238218c51ffe0b16154f08670e43086703db0bf911c6e07285fc32fe043ae03b3c10ccbf625fba2a8942fb2dc797eb8524835681ac00d782edd39392fd50ef30a67029aaf0782922be410928092f024c0299c0a6a2fcb471306d2cd93c11c536ca098e4263224f85f882f060905040045ab218c50c6487320e1e217a4179e0431042f813804eaa0408463fa32d90cb8865e4324032dc0cba0cbe033e01a100d380d460351033dc0d50063a45138be7c0e6898d00319237ec0e0a27240bfd0c470dbc014b50b5487fe06070baf9189e862542b802e3c176c861945bb828d8e4f46eac5f0c07210200210c410be04084330a19881a6cbe0a08028b56449b81270262c14910b54adc74db581718098c8f9e0507814180b6887d0478fa18257ae46dd436f01a8e4627a16a90c628c0e03042f6982d5218c55a1c0c0f129005b4829222be85e0889f7178ca25d80a0c0a0f02820bc1410ce0f475e7904004238216a90c6287fe07ff03ffc0862085f022e01021196c865e465b832f80d020692034b01a701a8c06a80dbc01895189e8b8f05db22de816f60adf44eba1908121c2c7e080085aa4318a1ff8125c0431042f81021196c865e465b832f819ae0684034e035180d5007d05792a2ffc0c0005ad05afae9385eb06de01e5e8f1f43c3213800a20045c0305014b508da89e60c4b08675d2508660eed06ad035e2edd829222d591bf6aef04356814b85b6abbf208028b56449b81270360698d845f79b40976eabb3976cc219c3e54ba385e0288670ec11b650433aefa82922bb8c31946c7831d41bd45d2216ea5d480b5643908bb385db22edd1749213190bd21b684292218c91bf68dff435681ac40e1006dc063fa29bd148e0651032912ee86fda37fd0d5a06b1038401b70d94411c50a48892f024c048285ab218c90d788d7e4356835981bf60e1702ff22f3c0bd26dda0a488632437aa37b90d5a06b006db037ec0e1405fe42f4831fd0ca206500537a24bcbcdc10010c628632439a21c990bd20bcf02188217c140c27550204231fd196c865e4324032dc197c0d46035406de00c748c0e0312a185412ce1c660a488b5643192287c14ce052e16da817a4179e05ba437aa37b90d5a06b006fd81c2839cc17fa176c189a10cc1de65182263a09c00bd60e7508670f6d0fff02b303e980fac0faf03b101e941ede2aa24f99a13840868b7c60ac4269a12362a028e2d21ac01bdc420a1ffe2e6617358b9c85ce0856607d303ebc5be21f2217fc07ee5cc10fff173483e980fac0faf3cd307bc03e2ae6096e3a1fa40ff2b86e1ffe07a103d2a1eb80f6205665b8f040145ab218c91ffe2e1b453d014f81ede87c103e3015980bd21c5a5544a1ac017ac0dd70382038380f6cae1c03dca15884d3425b61720219405c688c7f4e132166815f61eea0c6485a84378a1ab40e100c7f4e5d819381f1e85780dc30947c3dd411c50c648650063fa1c251c2c9c2646af01ac40b34049203670365c0f7484c902a2026dd0aa4a46c0dc301de11f1e896706230c5f8e71863287ff8b8485c2e85660f910fff07cf8b84c0fac79a63866b71e5be285660e198b71d5b98ae0616f4ab7f41f7c8562134d091b1700417585bf6adfd07df215884d342a024f7b05020e94299b96fd01600e1bcb7d16ea41c151c1c86ad035801af01bccb72e0ac425b602a2855287ff81f580fb01e695551215840aca2aa40fa30b5643192159838662dc746030b7315bb08c5f4382a38390d5a06b0035e037985b962beb1f7d0ffb4e650140858180fbe4e64237ed1bfe86ad035881af01bceb72e55161e0608e285a942d421229596c2d592068420a08e28b56431923ff81ffe0b1702c601da01ef40fcf47eb03f7c1f4e856605a7a4fe8378c11c516ac863247ff03ffc16dc0b6f02dc016e40b8c05b516cea2c5c0b180fcf47d3a1598169e8de74358837fced4c2c1c1f2cabf10fc30ffe07ff8ac2d15f42d0a03f901fd00e540e56074b81d300ed20f5707bd83f380fa8ad8a42708a50c77dc3ff84e4c05e91690ab60c7cbc1ab41bf676a608e2852442d5218c91ffc092e16aaa15840ac807dc55f887aa04d3425b603f12a5340b68abeb053f03bed153e8a8716ae21ab40d7806f9038401c3018fe85f4065321678174c848244b7014541e6e8f2644fd9ea986c701c000e0a062e460fa13b0096a13121ffc28f90db28b5181df6ad47430e018b95a62abeb035681f711bf605f50bfd0ffe5a890ffe169e01f8957e207dc42fa817f91bfc86b00376858485ab218700c5cad314356837ec0e0005fe460fa2e7c09d8131208e28524431921af00e10070c063fa17d0194c85fe42cf01bf909048d5e028a81c0460fc18c91ffc07f654f629ddc0fb885f502b2017f91bf68dfe435681ac00e1006ed063fa1619187c059d34af1b860dbc018240a00313e1ffe2ce644370387c0e240e37071f039190e50072d03990159836ca05e9167701c9159ea2cf3442f0219851881c5209c228e50e29072155f881c99160e27770e69063242fa817f91bf686ad037201c20232a41561ffe2cba4229038781cdc0e7b03a001d110e940e9e07538159836ca2abe165e017a41d0c8632566683a3d160e075653bb81d190beaadea0ae02bf103a3217d40bfc8dfb46ff21ab40d600708159601bb42c2c18c90e8c85f502ff2a378a2c4219856741ce608e0863147ff8b19d0b12058a058b039380e90076607bb01fa00fda063607d32159836ca05e91651a138009c20f0f5304877c83e52219c125c2c9b07db2b27056741df20a02b25a0c6485f5163c017f956f21f820ac42c91465f01a6848d88e920c6487fe033481a340d4004504224017c80bec1da9455ba37ed0a8806ad15bb87e082321006820021a611a6c8cb703310335c0cc208de423204088319217d40bfc8dfb435681c200e180c7f459b032993630061003cd29ca108ca0cd74f428ae785ab218c91ffe2c3503ea83ebc0e440e8703b081e941edc2c4803e8a17d40aca05fe46fda37fd0d5a06b1035e036fc0dc8070803860379c0aaa2b33063fa2cd826ba329a588489760270821980a02092e48c50fff03bd2b0e00f908fff043389ddc57e207d9458387d287ff813804c123c3a0acc05e95859063243562357d0d5a06b006fd81c28d86411c50c64abb842fa817f91bf68dff435681ac40d7806cd03840379c18fe8b3609c88a92424142198777c2dfc4bd4af8017ac3c1a3bfc0451443fa241c090c15b219ae866e465b819800d30068a554105aa4318a15884d3425b605532b00517fe060003132af951c8c16a9483ca6be080085aa424d024d81d8c875844bba33b90cf08cb7065f0337c0cd21cfa3bfd05aa42b12b5d858383fe857d63efe0b8015460b548562134d096d80b68a46c4e4f052c0e7d2313919be8cb71a8d04ca0238a2d590c649da942fb037ed0d5a0d6e036501b340e10070c0264831fd13769e70426e212480ba2329a0c14045c02b72237d1a4c865d0cd9076444970140412ee8cee433ca32dc0cc00cdf03370237911be88c6022d047895db1da9865ba1168319237ed0dfc86ad06af035b80d7806ca036681c200e1806d9063fa17d017ac2b9a573d0cd7466f232dc0cc4069806a701a98373c86fe08e284c9028ca11e4f38411c50a488b56428a81450090484c902ce032990ba213720c64ab884ed4a37ed0d5a0708063fa17d159f476a50c648dfb437f237f90d5a0d5e035801af00e1007010376831fd0be8ad1e0bfc8dfb435681c20567c31fe0b34120a0b548ccf4334a32dc197c06980344816d156b02a7e0b548780039c0389c4d3425b602da2ad801dee8b071391878282d52151056b09c664d3425b6138ca15100b688b7a0aa505f602ff237ed0dfc8dfe4356835780d6006bc038401c040dda05e90319231fd567c04714292216150c34062e4d2ba307d0b380515090505994d532b2c059b05940d2bc76a50bec04b506fda4d0420a286ad0d9504714292218c9191e051805a7a2cdc241418c918fe8b36030d1a5782b1096d8564007fa458383f19125c050150fd04004281017640aa48aa642a20151814fe092e020428e443d501a6f432e2237d11bc865d056b01a880c4c89e70c330fff1543aac105600872d074f0aa843eac3ffc0e50074a15508fa68200a11c51ffe2af9443b021dc51d4391a559e2af44737039ec1d4eab3216acaaf1442f2a9c87ff8ab4109c22aec55508761831923ffc55a42acc439801d481f5e85661544aa4040bd22aba02fa03fe90fbc8c7f4384270990d5a06f102d4216680fc88f9e42b10176528fc3ffc55421e965542aa8a1ffe074015508f6e87ff8aa7c555e8452070f01d110acc290102f481d5955740746474329ddd09c004e1039d2982439cc18c90bea05fe46fda37fd0d5a06b103840379c18fe8b360b510fff155081c881d0e1e694f99a15840aca07d15551213844d34246c4bf70fff551905f65513246c0aa50b56442f0aa4c55208b9f043303ffc551885660db28131810ce1de610cc0739546aa7f487ff8aa240f90843403bd29fd1127ca2fe0acc10160bfd0ffe07ff81fc80fe8072a072b03a5c0e98076907ab83dec1f9c07d454f509fd01ffc0efb42708a8351bf68dfe435681ac00d7806cd038403838542207f642810a99d08683e5e1ffc0f9742d523ff80bb22a5b42fa81f710ac4269a14d7aa7f02da411c50a4885aa431923ff8548a0789428a028bc145c0f26463fa1209549207dc42b109a683e78a6be16ac8b3e0d2ba17449a2414910b54863143ff03ff81ffe1d314e9408668197c1cfa067b833ec0d0a0d3e035407abc36f007dc4296aa8a10c800516031d23c99192e1bda4312216f82f3411c50a488631431923ff818fe8648031d2a85834ae859d059f01f8909048afe028a8313d181e3c9a1ffc0610061f0313915fc1f8a0c648630462fa191526743ff810cc29ec54fb215840ac807dc534d091b017ac078944970140449108cbe0334819c0eff414911ffc04a104a301e250a283c9a0b548ffe14d3a2f580bfc878942fa812840fb8a69a0b690ffe1f2f070a18ff0ffe049f0a6201df684e1043303ff8533429a742b0815901f2e87dc534d091b0535e07f654db0a7310a488b564319217d0173c0c7f462fa28bc0a2c07064de309578238a14910c648ffe05eb0323818fe861a062fa1c150e0c86ad06af01af034ae86c404aba14540904859e0497094d83f141c210d5a0d870382818c109d80bd612af05020e7b8922112f49cfa065f033b93c7a93321ffc290105eb017f90fec85e503c4a17d40a041cf70f5f21f7139f47abe0c648ffe06fda37f90d5a06b0037a81c201c1c28ad03fb214081f2e85d90583025e94280864821fb0ffe14a189c9852ba07f647cba3ff852f4297e42b2297b87ff017f90bea27770fb90dfb437f237f90d5a0d5e035801b900df20708036201ad40d900ffe13bb81f710ac805f5025a810050a48863242260131931fc841c021aa10a8174c8c9e526b0b5647ff024b85214856407cba1f71525c85b512650a50c3d50294d062fa1c150d5aa52a1ffc061c030ea72b835601bd40df207081456aa501378c1c1a1ffc04e0130487898200a14910c649ea8025a813190838041442150a4c90be80c7f451781458256418c9174c8c8e13970c7f8200a2d59523487054707a1ab40d6206ac036501b340dea06c902dd212a012ac04c9020a2a0f5080284be506d0b56431923ff80c608c5f4322817140b748dee435801c2818fea72e4f542138017ac1e2616aca8c11480816e90dea8dee435681ac00e14a3c216ac8632547c818c118be864505cf01869461c18c90e0a8e0e435681ac00e100dfe02ff23238d85c18c91bf6070502ff2317d191c6ab60acc1c5a4358037b8ea24160146e413804c121c5a0c6485f502ff24f58157e8dfb459b19bd82d529a684b6c056202da26e19393c11704ebc100516ac8fff022601d110ea8040a02068159836ca1c5a435801ad41bdc28c102dd210d4096a131a18fe9bd30bfd05c416ad08671d0d0fff144303e980faa0faf03ec01c881d0e076103d283db83cd2856102b281f210fa2a8a40433a8a585ab218c90c608c5f43228171418fe861a0b75092e51430fff02700134878742d591ffe1ea81235897ed4eee07d9544b81f490b8897a60b548b5647ff82bfc4e328b7a02da217184e5007985148a27fc0f2084aa1299a16e93e681c1616ac856602f48a1f0202c103405e7a0e9849707aa1148c158934e42d590c648bfe06030301c0c080731075301dc00f6207c403f701fe04ee8283c13df03e7d08e28bd6140b21ab40d5806bc036501b341b7e2857026321b210d9286b00358837981c1e05a842d4aa0fce1bc100508e284b4020a21078107e04a91424212280b5286f246af0371c0ab4a7b90aad0471428ca12090db28d5e037901c180b50a779386f048a13bc8482825a04c68200a12f808380f9f449709ef941ac213c4dbc1005502c86ad035601b580dd40414427c010a008540f3e457b027ec0fca8aff02328237919ae8cde465b819880d300d4e03530a069388086154d3b0bd602ff21e310bcaa0521bf627f80bfd04004200a24b84ff086ad035601b580dd40414427c010840850042a079f22bd813f607e5457f8119411bc8cd74336232dc0cba0cb6067d01021087c267a0e0a1c3753bb817e07df42d590c648ffe07ff89dcd17fc06020603018100e620e66075301d500ee007b103e201fb80ff00c7703faa1f610acc277407cfa100508e2844c13c629e700988842913e4a1ab40d680da7036c01bc40b528bd602450146513be8837086b0401435601af00d9406cd06df81051106c0837020e89ef109c00bd60f1927af07df22f5808e284c902fc017f913768dff444b01ac409048de738e70471455b015884b6c269a02ab09c8c1ff69c374cd3a1c191c1c8d5e035801b501b8e09df02ad21228ddbc100508e28d8f4364235780d6006b9036a01b641bcc05a945eb012280a3289df441b845e8238a26391b1c86c84364a1ab40d6006b1035e037981c1e05a842d4a2f58386e848a03c62120909c00b3707df215884b6c269a4e4708671f3f0ffe07ff89ab84e4407f203fa01ca81d2e076907ab83dec1f9c07d443c4a13801f2ea72602f482f3c16ac863247ff09d340fb885640db2813114eaa0c7f45f718d285ab21c210e1486ad0358037ec1bdc1b660bfd0b56431923ff80ac425b6134d09ce418fe8708438521ab40d600d8e0382837b84e4604c442dd21fd90ba2317e16ac8ffe049709c8c3d5007f65265013114e5c0c5f4c68070587ff030d8186e07e2479ba2bfc13f655fa14fc2a9a1ffc08671f2f064e18bf1b864be50fff138b239190acc1bab0e2d213110d600dee270f25b602b10151054fc100508e28b5653792159837561c5a426221ac036d686d506f701c081c1c04550457011e80bd21b684319237ed0dfc8dff4356835780d620708036c8379c18fe851942d42327813be8c5f05e78c1e87ff83e980faa0faf039103a1c0e88076103d283db83cd28f0e42b08159409c007c8537007d184b38c46831923ffc191c05fc04970219c48d625fb4dc301f654d6086ad035601b280d9a07080264831fd3cd6064802282333d196e0cb60663834bc4d8604c4535e898e85ab21b25499486b105c38383c3184100108028ffe0256810a408288415020421518109c9e6a42320118459741bf00e0a72260a4885140517828b84c129aa2187c695e1ffc0fff134b02f583ea4335d19bc8cb7033101a601a9c06a60dc321bf928fa6e190d34a46b465f019c0e7d43ffc4d26a65b1c8d0fff132d0996c1f4c07d507d781c881d0e074403b081e941edc079043e9279a50aca07c843e8a2d590c648fff04970219c13fe0aff02f4017f00b7486f5437b237b90d5a0d5e0358036381c0e070d06bd81c280988904e463fa12b40b380ca64308069c1186e079842328237919ae9ea8465b814981a0c13da0acc78da0802847045ab218c91ffe0bd602f4013441f4c07d507d781c881d0e074403b081e941edc079052f4816e93cd287d9437aa1bd91bdc86f842b0815940bf805000356835780d600d6603e421f451b1c06ce0386835ec0e1406b204970219c160c1e6b026222639209c8c7f4256810a4122e059c0653210510c200620020a81e614c249b86434c21a69196e0cbe06678335c0ce0089e446fa241c23c410014bf69ac9052b8149809ec8c4e4463878f86a3412d40bec04d20262236390d5a06cd026884dc842789ba8306018c10e0a86ad03842568829223ffc4b5e85320533814b84b6c25d003eca16a9125c0a060583094b94722250b055322df8f8ec2d590c64a5e103182317d0c8a061c061b1b4f85ab218c90e0a8e0e435681ac00d7806f5038401c301bcc25bf02dd231fd0c3805f402cc8ca6831923ffc4b7007d252dd21c151c1c86ad035801af00e100de612df831fd0b320c3602fe1a578292218c9191e05180f168b4e849707aa12c1c151015f6154a1a1e8689465b832f8196c0cdf0e7d24cc829223ffc4a62a5a844fb8283c4a4a1dea16ac8fff049707aa04a68077a529b01f494b0687054707a1ab40d6206ac035e01bd40d921f3012b802639098c893e02e20100108028b5647ff816e912dc096f03cc2105113f604151281016043282102216ac863247ff818c118be861c030f030d80f3089fb12b9016e91bdc86b00385031fd0c1a7aaa1ffe060e3d550b56436881bd40df2070812b0016e94acc063245e70c7f8292230d818be8e0e4358036dc84dc149116ac85b5030e0932818be87064707235780d6006d406db829bd4a8025470274029180c648fff063fa7aa90c1a09de44578160446fc100512dc04c4420e01051152e05f6174d040147ff827ec0f30896e02622107008288a9702fe0ba6857f81510f6641405292c317d0c3a75461ffe07d9528c816a9125c0b061235816d10a8a05524687a7a98344c92f139f48670465f01a692444184431d42bf8426485440e7d215493b94337e4a24852c0295073e919be8cb706a3250e91c88942c36f00a06030401600627c1500204435390d5086a9465b832f80cc40ccf032f019c4d99411c10a488fff065b21979196e0cbe066781a040ce004514228277f810f4088f0787211e1120c048504838937d129c079044eba18140c608705470721ab40d6006bc06db87cc0209c852214df052445ab2283c499404c4425a816e90dea8dee435681ac00d980db606bd826993e6004d914df061a18ff0a2608f1066903381b3285ab218c91b1c86c9435681ac40dea07080707816e918be8630430d0321c63fc11c11ffe0976123122be84226856102b281f210fa2a46b123609221197c066903380114508a09b324eff0223c196c8cbf423c232dc0cc004850483821ec090c0674067701a041a1e0692034001a440978897a5247a16a916ae05450258091bc253416a90b688b7f02e0015410a880ace15bd040042d5219780cf00689025e225e948f805b44d5b21700084c15420800854502588154108321022094204a048e3040042d521288128c0408425885b482a8227380ad2275a3ca216aa0d30869a469b232dc197c06620667819c00cc26cca0a488fff121b01f65478c853205330299c3998052447ff81f21488e856102b281f45472223a44f57832f81e1c86a811d02145036f0079046078c4f87ff8844d44fc231103e8a73210c648dfb46ffa88f10d5a06b1059b01af00e100de710910c7f91ee07ccd0b548fff120ea15840aca07d151d2232f80cd206700d99232d90cc28cb70331033b81a1e0d3604bd21549154c854502e005b4829223ffc42268b0703e928a4519ae866c4336a19b93d500cb7032e832f80cc007d1465b0337c0d3006660334819e40d1404bc44bd212b4138c05f811fe21ab41bf605fe431622de8200211c10b548fff035e01b341b7e06e409a201554209c8906023c28fa4089c84160204221fd09628a4a08008887022202af908108a87020c85518200216a912bc04ae02da2251c204416a91ffe1f3342ec017580b688698434d234d9196e0cbe03310333c19ae0670033086cc80fa285651089a2c1c45221f4a188e1bcb47870cd74523047047ff878b0471e856102b281f210fa29eaf11c888e91197c0669033801aa047408451422826cc936f0088f065b2313d08f08cb703030303c10f606740677012984bd41a240aa4854502a31ab68238218c50cd20670034281aa008a284504dbc018e9111e0c4e464b811e1090a14b61a8c9ea60d490fff1089a8d2147148d7e0c82133a0b54863247ff82cd80b3007d251b1031fd0e1086ad06fd878b046d8a36b466ba19b919bca359465b819800cc40655034c019e40d4c0c4e4627a25e9184e0b7f0b6922de3991052447ff8237d11bca3514232811640f308a070f210fff032008d740fa2a3110f910fff02cc01f4945228631466ba3379196e066206a701a9836f07f9e08008470446fa237908c808c6023c2408d105e73de1ffe07c8429222d590c648fff118788c440fa2a33b516f22978447e855e0802852445ab218c946481f30118d22978463086ad036f036fc0dc8070803860155418fe8bee065321579157e857602e82133835e235ed1afc86ad0358035981bf60dee070b883d82ff48c5d0d5a0dfb39910524431921c2018fe8bee10a585fe90b4840090ae8cb6917e88c0c46161f30460b06bc46bda1ab40d600dfb06f720eb8319219185a7c1bc51bce86ad035881bd41bfe83ae0a48a2de429a83ffc45ee22e80fa30400429223ffc3d5008df446f27aa408b408b703c8269bd140e042403cc21188811c8b7c169e957b0378a7ce10d5a0dbf037201554ff5419183194149116ac8fff1160212500a600b470f98235e91af686be46bf235780d6006b106b301b940e1a0dee03710385c203020d302aa81f210ef487d94270882743fd61f460a4885aa431923ffc44fc07d945df8834d17760b0703e421de90dea8dee43e921384125c06ad0358036d80ddc06f1037e035ec0e14228a0537a6960209ca28f4329031fd0bd40f0e5148a335d0cdc8cb7033001a600cf20a3f025e225e90f3084b0025085b48ca9a231846f418c9169ea14138370660033c84bc8238a18c94420852447ff888610a2c051803c8241393d528b373e7304704292218c50c648fff0623824b843ee8a1f0297088344432222503bd289350f90a22b03e8a2cd8166e0c7f470ba35981afc104e4483028b80a2a0f0e43c8274a03a62893f023c232f812f48cf7067d81a140d5006794dbc019800a5a86a5051f06f69189e86410c750fff03e4211c50c648fff111581f45447e0c7f438421ab40ddc06f111070b4f85ab22fb8446c7cea0dfc8dff46af01ac41bbc0de744250b5642e681730194c870d4387235780d6206e00373015542af414911ffe1eaf0f5403c390a287aaa203085de037aa37b90d5a06b0037701bc40df80d7b03850886110943238319414910c648c7f42ce04139145c2f7a08e2863245a7a323c09142c9a0a48863247ff8138009c20f0e43bd228bc145c1018437aa37b90d5a06b0037701bc41af6070a0827231fd0b380b26169f0524431923ffc43d084e0027083c390ef49018437aa37b90d5a06b006db01c29035c14910c648fff10df01de9203086f546f721f210d5a06b0035b035fc1b4e0db6037601bc41af6070a0537a411108e2863247ff811300bd40c87032302d3d124c104e508a81f453d5008df4f54822bc0f2089164278212a444346de06274149116ac8631431923ffc12ec21934320017a80b8206460787274a03a628cbe033481aa036f0063a4f99a77f83e7087d142e308668189c8612061301f490f308598051f82d3d14de86f446b30dba82d5235190d4a8cb7033001a600cf274061ffe07c84319285b50b422187459b0166018fe8708435681bb02c2c10010b54863247ff81f453d50213203e9216640b340c7f446fa23790e108e17445b81ab41acc1a6f46bf835f80848104e4204284c50b926a3a08008fff10ad81f450ac41ea8046fa237908b408b70d37a109008109023465b2223c196e0ccf08a105f805ab218c9429a0c7f4384a38591abc06b1037281b880aaa05c10ff51f3885ab28520f9d437fd0d6206dc2137052445ab2173042820a6f4d2ba1ab46db42918292416a90c628cee433ca32dc0cc0069806a701a940b689b78031d21818627c10b02a6c1588f67410011ffe07d142b107aa011be88de4457822dc122c9a6f443d0109008a29a71356d0524431923ffc145e0c8f028c03c39169e904e4e9402cdc39f47e1e0ce4247e0b3016160a2829be1ffe1f33507d227dc4218a0cd0280877a85ab23ffc41b81e694f9821af1140c09fb04ff81ab40fb2879843c8237ec0e0a0c5f4ea8a2e782ff4836441b820e84f969f30827082d590c648fff1075831fd17dc05f403e8a16e93d5e79ce16ac8bce0ed485ba829222d591ffe1e694e2d229780d600dee0f64a16d43de61f1c0fa30524429b014d0f34c3ffc174e1fd3106681de9125c834216ac8bbb05db85ba87ff87f94417a1f660a489018427281bd51bdc86ad0358036d80de20d7b038507cc00b5085a94e0d07cc8537c14910c648fff04bb0138441268530029b07cc11af486be46bf235780d620d66036701c341b2e0e17104e81f4541480c7f459b02fb903cc2d590bf005c102f507ce1099205ce09b9063247ff815883d5e1ece078721f49412805ea18ff059940f50524431923ffc3c58205703e8a15883d501eaf0f6703c390fa4a0754297028bc145c207f42cd016643774413a0b5086f14e1821ab40e180bef05ab232990b8205cc3e7105244319281a40b5086f1437a21ab41acc070806dd029bd0bd441120b3205ea40cd0a3f14df0b564319231fd0e12870a46af01ac01bac06e80567816000b821f3842e681730f9fc11c50a48863247ff82ad83fe68b27059b82cd80b3007d2457f0808018fe87084384a1c291c2c8e174356835780d6006b106b3036d80de206e506af81b881afc05a942aa8413909140a6f4d71017e008008401429222d591ffe05c10f9c21734157c89a70225028fc08288798420a81021151e095f35ef0470429222d591ffe1ffb0fff21ab40d780dbf037201c20209c85550f9e824180b5286f446b3036e82af60a6f4f9c21468172e05cd055f217a8110e0f0e4e94074c508f08cbe06739e29831921bc40c8c16a60a4886324647814600b52904e4378a1ab435e42d590b5086f14356836fc0dc806f502aa853c516ac8b9702e6855e831d218486274149116ac8bbb05db816e90dea8dee435681ac01b6c06f106bd81c283e6005a842d4a70683e6476020a488b5647ff814d00a6a0a5e0fdb01f65177e0bbb05db828380ef485ba43c8213840dea8dee449701ab40d6006f106bd81c280b5085a94f9e81f453d507aa60a488fff062387e740ef490184282014180dea8dee43cc21e41125c0b06035681ac00de20d7b0385016a10b528b27058f07cf43d181f4616ac8fff04bb013843e7685b502e702e5c0b9a05cc049707e180b5086f14356836fc0dc81a5742aa817a80abc0f0e4f5787d1831923ffc3ea407d1459b82cd83ef0864602f5016a50de286ad036501b34a8a4100508e286324226031fd0e1087094385238591c2e86ad06af01ac00d620d6606b381ad01b7606f1037e01b380dca0d5f0371035f80b528bde42aa84139157c890f024482a183ea6044a020a210d82104134026e418c91ffe05620f5407abc3d9c0f0e43e9217a80b320c7f4384a1c291abc06b006eb01ba0159e0580057b2118046f47b9c319425182da42d590b827ce23d501f4616ac85e142dd237d90d5a1bd61ffe1f2208e29c1e0c65052444978126082741af11af68d7e435681ac01acc0dfb06f70385c3e4417fa0bd016ea16ac86324ed4816e9179c739a36f0313e0a488fff0f85a138414ac077a42fb014100a0c0a0f09ea01e610f2087d942d4216a5160c7a3a125c052447ff87aa03df0077a428201418141e079843c821f65160c08df446f222d808b2046204639023829223ffc3de81eab0fb305d93dcb063242fa817f91bf68dff435681ac40d78070806f3816a10b528b37059b1c1c831923ffc0ac41eaf0787217a83d9c07d24f6a816a10de28de7435681ac40e100dff3afb063242cc831fd0e1086ad037e037ecebcc151015fc1a89444781650f3542d590b748bce07ff87a0c3c6c05fe4787213803d081eb90f911d314e8d832f819ee0cfb393d0fff0f5081de91ffe092e02fc01f453d501ead03eca74a03cc274c60a488fff050701e410b02600619ae866d465b832f8196c0cdf03349b32829223ffc0a080506050781e610f2087d9449702c183d2a05f80fa306324e7321c210d5a06f102d4216a5164e0b1e0ad6211940c2a0544046f215d519ae8cb71a4f0fff3ce9063246fda37fd0d5a06b106b701b280d9a070806f3831fd0b508650059b01670f394219c3e4417a0787417a0099204014226026ed09b88857112f088713770fff3c9f05244319276b43b761e6046fda37fd3b42762e34e277fa0a488b5647ff877e40ef484e10433079000fb289c60e2d217f90d600e0e0b8a1c5882eb017602da41141199e8cb7068b81a30154e157216ac86f146f321ab40d6006f50707016e90c1818c23c5878f219dc8408465b8cb685ab271690d600dee02dd22f38f184149116ac84e40e2d21ac00bd06f6e1ffe092e0f1587c882cd104e84e30524829222718f144231848fc11c516ac863247ff871690bfc86b0036a837b80b7485e802e202e1c1e1c9d280e98a32f80cd20cf7067d81a140d5006aa0dbc070500f209dfe03e8a2fb818fe8708470ba1ab41acc06f106bf016a10b528b37082721228121e13c208e08562022821145111e657e0802852442d522d591ffe044c027287169375605fe435802f7c125c06b506f7038380b748b7602f401710170e0f0e44c7213110c6004e0042f012b4085207d943e4210d5160c04150ee406e180b68896702fc01e610fa2861402b101514172c8552469ba32dc687c2b3c2bc410010d30869a469b232dc197c0662066b8198411bc8408421101184cb1414911ffe1d7203bd2139438b486b00503027ec13fe0e0e03eca1e613aa21e4216ac85b50ec8276840a4885f63ae70d464352a32dc0cc00698033c9d498238a14911bf68dff435681ac40d780708036e0379c0b5085a94e0d01648209c89263b01196c1bfd05244319275fd1bf68dff435681ac40d780708036e0379c18fe85a842d4a1948383409c614df06324ebe075d463fc1c210d5a06fc029222f7909c805f60bfd052442fa027182ff42d590c648fff0281027f813f407d943c821e6138e41d5642da8187418be87054383238390d5a0d5e035801c201bf40de602d4a75600c8c31fe0c648c7617bd05244ea8a38390d6009c638b50b5643192317d0c608c37030681838da7c18382dd416a912f484bc4250825782da4149116ac863244e3017a4179e05ba42fb017f91bf68dff435681ac40d9a070806f3826ed18fe86520b510400432f019e00d341d054dcf025e9097884a03a390400466fa19c13a009cf7465b832f80baa04a0067701978097884b108111d17465f019c039f4744a0cf0069a0e82a6e7812bc12f20cd20670068f073c1111c0669067f01a141a3c06a80cb126de00a3a73720b548678034d06e7835a816d20b5486704e7ba32f80942069a0b690470424a8125823c4337d0ce08cb7065f033b80d341b9e12f5047043ff03ff81ffe1962423c2112010fc727609cc13d234a61c2217de31fe196e33ba394818ca17dc0c7f4384270990d5a0b37037885a88238218c50ffc0ffe07ff814b5144e0a26031d211e1111c044e422822658158c85f0135f0fff0de587d987fda17647cfc17e02ff46f203f84657c267411c50a488b36052304e4413768896090505244e3902718e43418c90ca0064e334f0b564319216e9395686ad035e01c20201e8c7f46f3218680d600e0e18bf070003829c41835801ac41bfe05fe45e79c5882d4216a5166e0b3602c80709863fc132026642b18228c35ec1bcc40ba0c648dfb46ff237fd202c86ad035801ac40e68870807070379c0c608c5f42d4216a5193c710a0c608b5645c38bde85ab271690d600e0e0318271f80bfc8b8738b10471431921bf91bfe9c5346af01ac40c8a06d906f381465091416a608e2852443192139038b486b00707018c138b88dfb46ffa714d0d5a06b10517019140d78070806f38120918fe859c0b5105fe42f41c5886f306f142d4c2d591bdc0e0e02dd22e7862fc14910c648dfb46ff237fd0d5a06b0035881c201c1c06dc06f3818c114de85a842d4a19480c8831fe183e18c21bfc9016435803838e1bc1ff837a2397e0ffc07ec45eb078885ab218c90c0406301ff70b5642f20632835687058292218c90de286f44356835980e100dba063fa28bc537c11c50e108e174356835980de20d7e37ab0591090509260329041390b2431fe08e2863246478122818fe859c209d0631431921794380205fe46fda37fd0d5a06b103840379c0b528b1e0323031fd0c90063a46078144864342d590c62863247ff86fd10a240510031d23c390c9005ea02f41bdf82fb05ba85ab218c50c648fff0296a6f681e1c85ea02f406f880c748c0f064322c780b5286f1435681bd4dbbc2d590c648648063fa1c290bec06b006f705ba8238224fc0998899e4de804c88241216442d4c1c210d5a37ee17ac1c5a0a3a657e1df485d91f2d077842ec87b687ff81de90bb21f220ef885d90f950d5e0d890de60dd705a885ab218c90b5286f149ea21ab40dea07080dae0c7f863fa35f91acc385e08e2852446bd81b681b6e0482449302f580a3229be0c648dfe03851ba18319236390d9086ad035801c201bcc0dfe02d4216a50bfc864603280c7f82d521754175e16d2080084704318a3ffc0d30869a465b832f80d0c0692035406de10b10058a03be22b5d0ada85d905d7810602a0c32dc34c416a90ba80bae0b6904704318a14b5144c0a27023c218e9111c064a0227226584d7c6b04318c1c2036b631fe080085aa42ea02eb80860043202da210211a6c86620cc30b56480b040d00bfc8bcf05cf85ba85ab236390d909b40435681ac00dea0dfe02ff22f3c0be816ea0bfc85e905f70c7f85ab21bb01bf6058502ff240d0179e05f50b750c7f42dd21c290d6037ba08028b564319224dc0938075d03b681dc8360698d84328018c91b1c86ad038410fd85ab218c90d588d5f435921ab40d600d6605e7817a4d884100108e085620d5f8114108a2888f0204221ec23c46c4c200c4e2063fc100516ac8937073786b6cd81c100108e0886f021c044e83240c7f8238a14910c64850c02868a6f829221484187e05f4194d0466109d098e4263212a4d7ec37ec0e1406f802dd217f90be831fe0800847044530229c08a8057442a7056e8200a149116ac849c0757a1394262412d820a414911d5e84e5219f0bf6194d06600d1505aa43ff0697919dc8679433d232dc0cc00662034c034dc1a7e06a5068b0154514fc05b4461382e59189c865417cf0631465b21979351c8cb7065f01848d68411c51b1c86c8435681ac00d780de62ae704a112f5063a432a8289c296c35180d50063a432a9aae835e21ab46c741828312c18c51a0c8d07465b819741a8c0d4f06272195088fc1114d5d41588088c1142112c1aab35590a8f0aa307fe067b833f80d406976080085aa432f019e00d34040844bd2251c2da43038627c193863fc6a449a2418c9112c0bf60493a1b050d8486ad06af01bc40e126a0614fc16d208e085aa424b014b008f08cdf4338232dc197c0d46034d03139189e8c27030405b486cfa249d0d62361a196c9592465b819501a8c313a0ac405440d402111808a085524334a32f8344c697c63fc100108e0856202a2015491a1e8689465b832f8196c0cdf03348102108f0887b08a30cbe0cd309670c45040042b10176434bc8cee433c219e9196e0cbe0331032d80cd20d16020421141108e154a0b202d3e0bb212f232c4098f026b226b90a3c17c60a4414920c6487080386194382d421ab4378c100510bc08370d26824b8d21414910c6493d402ff22d3d1bf68590035681bd40e10070c26d5052445ab218c90ffc0ff6072f01db81ebe07c207eb83fb80f9c99fc05a7a1bc50de486f44356835781acc06c1037a838180e10070c036a01b641b741a1702dd22f5c170e05ec063fa291c0b020a6f4653268310a3289fb04efa27b83cec11c50a488b564319217480ba205604248829bd194c0c8e18ff052445ab218c9096a05ba45eb82e1c0bd80c7f4ce50291c194c99404537a27b813be146616ac863243ff02c780b2005810ccc812d4339407fc4cf0016e90dea86f646f7237bd206886ad06af01ac00d620da706db01bb00e1a070a06d305b1463fc100108e087fe05bb0259c0f3a99bb0ad606755196e0cd7334b040042d5232d819fe0d06034c0102109cc05b444638185027ac1ff833428b760ce183f1d337609670f3b06324583816a1334e86f1461b01ab40e1031fe080085aa4318a3ff832a68465066ba32dc196c0d060693834bc0d30040842da22a3c185e0575427b21930597c16a132da317e11bc88df44638116880ec2d590b7486f6481a23578160e0dbe02a69954829222d590c6487fe02948281813f609ff03fe21e751e4e896e0290066080b7486f646f7235780d60070d0385031fd186e329a080087fe030702ab80bd8055e455fa3c59150e08870cb1232f80cbc066402042213908c80fc74583816a10c608de643580e0e8200a65302db00414435621ab40d680d8e0caa898e8238219a40ce0655e10fc11e208e08cd74336a32dc197c0cdf0334811e110fc113a089810d6112c158208008470446fa237908b408b70232101d8200a1b910dca86ad06af036380d5c098e4214841486530c7f844b0abf846388de85ab217440c4488960493a2bbc2b0411c50a488b56431921ff830e485080286014380e380e7a039f03adc0f440f5607af01ec10f6408f6063d04d0427a813d60c5fa2c78320089f702830283c0a6a078e43da216a1125c05820c80864400bfc990946fda1ab40dea420e203087a4437aa219c0d5a15ac4376190282ff237f90d6006c803768131510bc59920ae0161612f644b631d298f5225b040142ff237ed1bfc86ad035801ab00d901496098d040145ab25b6012fc05fe46fda1ab40d5806f5020a212d412ac16ea0802912d4b6c0637c0bfc8dfb435681ab008288bcf31a9040142ef04061319a06f8420a23598359417f909888dfe435806c885ab263340bfc8dfb435681bd4096a16ea177e1018426101bd50d5a0d67035c0369c0e000c1e02ac0156409dc08be0841052445a7a169909280535057d06215174e0bbf02ef040610f4887b4437aa219c140c06ad035c0361c1b4e070005eb03c1d311e05aa460f013b80f1c851003050117011be8cd7433623379196e065d0331033fc0d30068203530275913ae862644e7212900c2816d2127c188b025623078abfc12a40f1c85100305011702716237e08028b5642ff237ed1bfc86ad035801ab00dea06c805e7816e930e80414425a813190838131212de145e098d04014238a149116ac87fe0a2c03fd81cbc0e5f03a801d440edc0f5f03e103f5c0fd80fee0abd05a45095a16d80ba505e6c2f980414425a816e916ec09560c1a227dc0a080a0f029a829780a64079d43fe22d3d125c06f1437921ab41abc06bc036501b340d8004824220824590bd808af078b2132409c009bb42c10221c0f9c88670c0008df8200a11c50a4887fe0be4a55ec2ffe0482424c04e45088206f14379237990bd806ad06af01ac01e2c86ca036681b781c0c070c036001b2009c004c904c722178106e07ce448b224b80a5c0515065323c9d13fe180a4baaa2be8be0c1ff80ff896ee4583018800f3a89bb44438600008b8237e2fa816aa0802852442d522d590ffc06bc46bd21ab41abc0d8e06d381bc41b7c0e07038682639169e85a6442f020dc09280530053382be80f9c8ca64be0817b0170e07fc4b7723c5909e00a0602bb0188009c00f2742b021e7508b80887046fa335d2b128cb704638331c0d30084e42a405b48238a1ab12f30357e08e286324bd881209272286f1435681c20bd6c100508e287fe0baaa2c1c1f8e892e043385eb02f62048249c8a1bc50d5a06ac0bba84148319235f91acc0e1705eb8c7f8200a11c52f46048249c8a1bc50d5a06ac0386179c8200a35e91af68d5e035801c341abe179408290471437aa37b90d5a06b00378835ecab9c100508e2852445ab21ff82eea0482435e235e90d5a0d5e06c70369c0de20dbe04c722d3d0a9a083702980299c0ac08ca64443817b0170e0c37078b213c00f3a84e02eb50401429221ff809301391422081bc50de48de64356835780d6006de036001b200a9a098e42b0217b0106e0887078b2245912ce04e0028a81e751e4e84fc0232823792e26335e16ac85a64378a37990d5a06b0037a83838096a05ba45df17148200a11c50a488b56431921ff8163c059102c8012090d788d7a46bda35f90d5a0d5e0358035981ace06b806c70369c1b6c06ec037881c141b7c0e0703868357c0da40dee070b812d408288c7f42dd210540c9009560b7b816a1092805300533814d4194c97060b4ea2178106e07ce42c085c3d170e18c22b128cb705478331c42741ff80ff896ee4503015c00c4015ac0274013b4793c2d590ffc05c205df01f390ff896ee45830219c140c05700310056b009d004ee1e4f07fe057d016902daa8bbe026081f390ff8892e2dd5054d02b0226d812ce50d60c6288670503016152d8a857004578237d19ae866c465b819741a3e0d4e069302b380c748c0e0adb040142170215c2b04100516ac8409020a812d40b7489560b4ea217809800837049705b15160e054d0557055e8238214910ffc07fc42c2a28180ae015ac0793a5a8414de8ca6428a018400c400576078b21e750ac084e0044385aa011be88de422d0231c08c41038480d8478866ba5625196e08c7067f8341809cc13d60a48852e0290813a0276c26390a488b5642830297812f608be0653217440b74854202ac84208200a11c50c64962c0a57a2be82c9e8b1e02c881640090486bc46bd235ed1afc86ad06af01ac01acc0d8e037601bf01c0e070d06af8385c18fe965e020a259882ce004c544a785ee8200a14910ffc085e020e01311125c09f702830283c1e4e87fc42c2a15c0ad64149112ac04c44557105a829221ff828bc04c644fb814100a0c0a0f052f03c9d0ff88ca6449705745187c161608028471429225904090486bc46bda1ab40d600d8e03788357c169e853529310401429221260272286f1437923799294086ad06af01ac00a0c0532035601ae40d8006c40364051e90802946716ad052445d3855c915f415ff424c01644272286f14379237990de886ad06af01ac01acc06ac036501b340dea0708038601b000d900dba0b02055ec0802852445ab216e90b9805cd0a69215810a5c160502250414866b88df8220952b8292218c914bc15174a960b568238a149116ac863243ff012090d788d7a46bda1af91afc86ad06af01ac00d620d6606c70369c0dd806f10367037581c0e070d06af81b480dd00dee06cb8385c2b9a89f7028201418141e0535052f03c9d0ff88b4f449702c780b200c7f4653217300c4485700ad62219c3e7410050a488b56431921ff82b020b4f458f0164018fe8acf0acf010512b4405ba45c302ef80b84098743fe22178106e05854497028180ae015ac0793a277d09e084e84297018806534182808b808df466ba19b1196e065d068f83498159c15b60a488b5642e6029186534100516ac945e04c3a2e180b7485cc02e682ee80ac0885602be05858318a32d90cbc8cb7065f035180d5006264607063a866ba19b5196e0cbe065b019a42070843e089d05244298157d822f09de823288de85ab25468319417045ab411c50dc886e54356835780de20d7a09c884828200a11c50a488b56431921ff82a2695270aa1812090d788d7a46bda35f90d5a0d5e0358035981b1c0da7037881c341bdc0e1702d3216a10b20049402980299c18fe8ca64308017300b748b8605df017080f9c898743fe2219c160c08370503013c0272e3c9e0a488b56424c0164427228441081a01bc50de48de6437a21ab41abc06b006b301c200e1806c00364036e82a56852e0a6921730a78c100528e40916441b8987829222d590c648535052f016a1206806f1435681b280d9a07080386017040b7485cc0653031fd0bda04c909b904014238a149116ac87fe0a668120909301391481a01bc51bcc86ad035801ab01b9e06ea070301b200828945e0a6c227dc0a080506050781e751e4e87fc4497053cd0b98518e16ac94f002e085ba8200a16a916ac87fe02e3017340f9c8560443382c1810ac0af707e3a11940c2a08de466ba3379196e0662034c01a980b6886090c4d0b5644c3a2e180b7485cd022505608292218c914de8ca6028c0c7f8200a149116ac8632435e235e91af68d7e4356835780d600d6606c701bc40e1a0d5f06f70385c0b4c85a8420a216400a6005350a2f031fd130e8ca645c3017302dd4100508e294940a5004e44090486bc46bd235ed0d5a0d5e0358036380dca0d5f293104014378a37990d5a06b0035601b900d9004c64262251780838105208028471429222d590a0c05350299016a1206806f14379237990d5a0d5e035801ab00d7806e4035c81b000d8806c802412164428d485b50a3a8131528bc0414422090d08200a51c828de105208028441041f09168200a102409588442045f89168200a2d590b74945b020a251780b881316159e0622454b0158110ac15e60802884f021505608200a255808824346080284714292218c90898134109ea04e4427ac10550a0d850a40bfc8dfb46ff21ab40d6006ac035e01ad40d90143a02d3216a1162e05350241213190814040d086b04714319250d0169e8b17270d0622194d04014292214c00a6a04c642622107009bc9386422503a5820a440611bdc86b006cb01c2817ac04c90a10050745a7c11c50c648b1725e50524429804dc8200a11c50a488b564319212b4279c8b1702c70393c0e920e96076703ddc0c7805a645a7a1579157e8afa024a0299c0a6a0a87021601748110e13fc02ff24fe110ce3e5a16ac8dfb435681bd48414100108028bbf02ef0406112fc07f1437aa37bd0df08a06035681ac41acc0da70380036980d64041444b3810541e6c84e8060f013b80f24845c046fa335d196e0cb6066381021118e213a0dc8933f0dcb06f146f3a1ab40d6206f506ff933b8200a11c50a48863249c822e9c177e05de080c2130412fc06f5437b237b90d5a0d5e03580369c0de207000386835ec0e1405e9063fa4e4409048455045703a190eac93a402d4212500a600a670653213b410ce05810503018409cc4149115f409670523039dd194c84fe030803078125c086704ef839d908b8060a046fa189919bc86620d4d116f0a4905fe46fda1ab40dea4e1e0a4213e60cd889d7432e868282908a6f88418b5689be2100516ac8a7a053d848690abc934446e723598368414910c64932b449784ce826b886ad037201bd40e10070c080c017f91bfe86b106f382d3d0b200c7f452384d8465342d59157e855e4224817400aec153616ac8bcf0557016e90ba0157a08e286324378837ec169e85fe42c802ab80bb81018437b237b91abc06b006df01b940e1a070a055fa157918fe84490248841582a6c1491112c052209bd06cd436721ab41abc0dfb037b040602ff410050a488b56424e822580a4409bb4366a1b410d5a0d66037883738169e8aae157f040145ab24c790e10870a435681ac01bf60dee02ff24061093a0e6f254f0401429222d590c64844c097104bc10d5a06ca036681bd40e1812ee480c01028081a05fe46ff237fd0d6006b1035a81b200dda06dc06f384bd0169e8590063fa291809b88ca64264a4bd5141e043502c2a1315187c04a80b7510bb0a49044c021a909a82922487c319437ec245417fa08e28524435e01bd409049018024c016440bfc8b4f46ffa1ac46f3c10050a488b564319212741cde4b0608028470429222d590c648fff0473811d0122e049508a922e9c0bb80bbf0944a209c126e049c024e838981cde075d03b122058081c1299095384af10d5a06cd026e2291887ec11c50a48863246db01bb00de205e9063fa291809b886ce46cfa1b411abc06b106b3035e80dc0070e06e70418c241411c50a4887084384a385d0d5a0d5e06b301bc40d9c0d7e026e212090a6045ba0a488632422602cd80bd20c7f438421c250d5a0d5e035a036380d9c04dc452f010d44c3c18c91ffe1160093e849751b8c86ad037a81c2020308f6f487f121a8238a18c91ffc050d050f03d180f4887b4480c21bd91abc06ce0896a26ed095a0967044381e59146e04fe02310219c11bc8cd7465b819c81a0c0d2f048fa13d90c2a0c260b2d0401429222d5923a6120a491521c250e148e1646af01ac00d6206ce0372837b81b2e103d480c22f580a780a7a053d83e3d243484c903c2a2af9164e059802d08137109c0088703dd215690a340a3f043d03cb9119c0615048fa19c919ce8cb7065f0333c0d2a089f422722a782bac14910c64920b090d040610dec8dee46af01ac00d9c0d9602f482f5818fe84c9052304dc8200a11c50a488b56453d029ec0e82055e48ce01b91090486ad024c016440de22d3e21fc18ca08e285244318a18c91ffe07d507d781d101ede07d9480c21bd50dec8dee4356835780d600db6037601bc40d9c06e50386835ec1b2c06e103850120920c68b2702cc02cd80fa48c7f4320017a8099204dc44dd21468147e088703cc213f8119c0615048fa19c919cc8cb7032e835181a9e0c4e432a063a8238a14910c648fff025681304235e074407b784061096806f5437b237b90d5a0d5e0358036d80dd806f106df01b940e1a0d7b037081c2809048555024c0418d0b300b3602a6831fd157c851821e504014238a2d590c649181080c214f014f40a7b03a084670090491944378a17a40d5a06e40384046542af418c91af48d7e46af035980dca0e1721ff0b3618ff04714292218c90930059105a7a1569166c05e90244031fd0e1087094356835781b6c06e50537a26d855f411c50a488632437aa1bd91bdc86ad06af01ac00de2070d06bd81c280bd20c7f459b045b40904849802c88b4f829223a190eac89670523039dd194c8a37027f0184008c40867088e08de8200a11c508220876021e01030203086f646af036f80dca1055455f216602a6c17f91bf686fe46ff237fd0d5a0d5e035801ac40d5806bc036501b340dbc0dbf037201bd40e10070c036001b640d6a06c8037681b701bce11290238a2d590c648fff088f21434143c0f4603d32420c26e411c50c64850d050f04dc8200a149116ac8937024e0127409888a5e09b904dc45eb04c9832a863a8867911982210916866ba13d9196e341a0802847148862104410ec0877021e0103020aa89ba455f21660096a153608028471429222d590c648fff087081209093010fc453d029ec1ede855e459b017a463fc149116ac86324831a2cd818fe85180878a12d4179c16ea136c29be080285244872a2978098884c6420e010510bd2044a02150155455f4137109bc84c9422510dc8200a11c5104c047a084b90c78238a3ffc090490d745eb0f6f8200a105120c6894f022001684098a8837122d040145ab21130126e049c040b01038086a13160802847148272120908240e6e03a003a191d3c0ea702050103485d44144537c14910b548b564226010d410ce109c44fb81410141e0a5e073ba1d59146e0462046f2335d196e0672068301a60123e8887026f212b4096a04f642dd2185016ec16d221082d5a148c29be0a488b56429a90848200a11c108e2852445ab21130164e048d082a8418c209c8482420903a190814040d0840a14d4086a04c6425a82f3c2dd414910c648b4f42c8031fd0c900a46029222d59089804350433841b414de84c644c7212d40b7484a802550519829223ff813ee0a0f046f2161519ae8570065b834bc2cb414910c64849805a7a16440b24104a42aa831fd141e0a5e02af216150aec329a08028471443b010f055fc131109b8899f0993047147ff839180e88120a08e285244319212280b240a6f45230c7f8238a3d3c0e480746090505f81d8f05f80f73077945ab217780ec007b60b75040043ff01db80f8410220dea8dee435681ac00de20d7b0385100f8200211c11ffc076907ab83dec1f9c40760bca0bd602670f068200211c11ffe076103d283db808f084084338232f832f4309c2da42d590bb8401e1bf68dff435681ac40d78070806f3811c50c6485a842d4a16400b220c7f42ce048282ef05ba8200211c1196c0cdf020421e801eec11e2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18504 22599 == neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 118) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18504 22599 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b118 : f 118 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 85, 152, 175, 200, 212, 237] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b42 b76 b87 b100 b106 b118
