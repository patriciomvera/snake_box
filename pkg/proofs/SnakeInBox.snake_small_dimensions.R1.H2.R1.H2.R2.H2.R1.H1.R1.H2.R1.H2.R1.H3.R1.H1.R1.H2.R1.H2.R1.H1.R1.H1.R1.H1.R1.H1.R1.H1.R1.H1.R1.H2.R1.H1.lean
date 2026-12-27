import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 46730922074117))) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 30238650327047) (leaf 47830836371463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 14698111123) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416572945)) (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161703) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 68723570745373) (leaf 95509714816837451367415836)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681115943859833552900))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933703852101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 128107668906183) (.fork (leaf 128107668906181) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 113813212455051) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))) (.fork (leaf 121509793849541) (.fork (leaf 130306960629963) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 130306155323533) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085556937) (leaf 132506252353741))) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 64327135158341)) (.fork (leaf 64327403610181) (.fork (leaf 64327672045637) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415303))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426865737))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 136904298930391) (leaf 123709622509721))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470688569400049107100)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 145080544100153216969933008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))) (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 1925227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630988))) (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 61029808201775)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 140203773452495) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 141303419347177)))) (.fork (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440295481)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833435)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889607277) (leaf 68727732084845)) (.fork (leaf 68727732084797) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4309255) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 4243821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4538761))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839)))))) (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4473319))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555241) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 12550832180) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214362166)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332)))))) (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 38790381618) (leaf 39058980934)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39998783592) (leaf 40133034092)))) (.fork (.fork (leaf 5620291) (.fork (leaf 5702319) (leaf 5784135))) (.fork (leaf 47518786119) (.fork (leaf 48189956681) (leaf 48324190793))))) (.fork (.fork (.fork (leaf 48995361355) (.fork (leaf 49129595467) (leaf 49800766029))) (.fork (leaf 6079197) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 52619682389) (leaf 6431319))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31718440885c612823e718f208b9c63b5636718bd5899c610d63a7185d58a9c63f5632718635889c62af63c718b8d8b1c63b0e34718516891c62c92387185468a1c6131a30718408881c62fc63fb184498bec6436237b1857889ec615c23bb18ba88aec6596233b18b9988ec63e663db186698b6c62da635b18455896c64d4239b18b398a6c63ec631b18bfc82c224363092d1f58c5ecc5d6308731b58c334c4d6309d31d58c54ac55631ecb1958cdf442a4522b185ff8f2c62eba1cf69658c3004696309411258c2b8471631e411458c5644616317ab1058c20447e631fab1798c5c6c2c913731853889cc6170a3b3184968acc62a923331931888cc615e23d318b2e8b4c62aba35318439894c6135a393184e987b2a526309651898c7a943c2921318f0a8f8c62d4a09ac9718c29643c1d363193e882e124c630a711d18c2e145463092d1918c552444630b451e18c2bc4586317b31a18c21cc48630cd31c18c274c5063152b1818c7b2c40631d231fe8c2c8c5fa315431be8c2a0c135927d184698ef4651422bd186698cf4614a623d18a958748a7ba30a3516e8c29946ba33ad112e8c584473a30b9114e8c245463a308b310e8c274c2d153ed18ae182ae25da315e51b68c5e744da31e9d1eb04eb4610022ad185388cb46146a22d185328f346122a2cd186458d3462d1624d186698e34613a628d184698c3462f6620d184598fd4611022f5185788dd4615c2179093a8c300476a3162d15a8c55ec66a31d7b11a8c2dec7aa30bab16a8c7eac6aa30c6b12a8c2c6c72a308bb14a8c261c62a31eeb10a8c2fac7ca334511728c59246ca31d211328cc04474a30bb11528c59e413a1325191888894617223c5184798b14613a608b29a28c2e1448a31fa31c28c2ffc50a315051828c2a1440a31e851fc8c56145f2308c51bc8c213c4f231e0f1dc8c5f8c5723087119c8c216447231fe31ec8c88845b231cf71ac8c7c7c4b230aa91cc8c28d45323151118c8c2e44432317331f48c334c5d231df31b48c22ac4d2316991d48c21f43ec52a918bd88ca46642208709148c200479230a351648c5d74692323111248c5dcc712308f31448c73cc61230cd31048c274c7e2317d31788c234c6e2308b31388c262c762308811588c2e4466230a21048a48c462eba0b689e88c2e145a230bff1a88c5dcc4a2308f31c88c334c522309d31888c2bcc42231df31f08c30ac5c2339611b08c7da44c231f191d08c326454231f05063e4c8461802221186608f04613622c118f208d0462c5a241190f0876aa702309871408c291c4cc130118b168804610e23fe185bd8bf8618d60bea9bf0c20d44fc335e11df0c7fd457c3093119f0c58b447c316491ef0c55ec5bc30bab058d4d7867dc225e18af28e7863d6229e18fed8c7862c5a21e185d5855ea7dc308351770c59246dc315e51370c7c6c75c30c6b061d4ab8618ea32e18fb188b86129a3ce186558b3862da60cca9a70c200449c3092d1c70c234c51c3080b1870c782c41c30acb1fb0c22045ec309591bb0c26b44ec31dd11db0c750c2a712b618fd582e6a66c30bab11b0c261c2fc53d618b168b5861746356185bd8958618d60a869cb0c29c452c308b318b0c21cc7cc121618f7082bc27cc30af11730c7b842b2136618b88859224cc308530bf14e98669822a618ef08c9863af622618eaa8f1863f56173a9630c206c68c31e1b1230c2eac70c31e6b1430c55ec60c31f871030c5e1c7f430a2d17d0c5f8c6f4315c51f1049e862ce23ba18ed58ae865b42086a99d0c59c4474308fb1ed0c73ec5b430bab1ad0c31ac4b43157b1cd0c286c524129a186008c686134221a18650820d27d431f451750c5a146d430b590bec49a8617fe3aa185798aa863be632a1861588a863ed23ca1863e82a62594308650eaa4d28619d209189250c2bc471430cd30bd94a2863f4630a18469882863da63f2186698bc8613a637218a9589c8615563b218a918ac8611061f629990c59c4464308bb1e90c32ec5a430bab1a90c7eac4a43157b1c90c306c524334c105044c486175621218abd8ff027c431ded1710c2fb43e2536218ff6898862d3a176c9d10c300454431de11910c77043d11222186008f0863a422c218f90820d268430c011210c7a4470431dd51410c7f5460430aa1064848086117a176c9fe0c33242c592fc18b42858926f831fd513e0c77547783171115e0c5e7467831d750af248f06117a3dc18bca8b7062eda35c18bce877524b8308911ce0c7a142f3129c185168c7062a0e21c1853585dea7d830a6b1760c541c2ff936c19d6085f8a4d8308650b2a4eb06130e2ac185d58cb062c0e22c18f5e85ff279831dd51660c5d342fc534c18464893062b1a0a2c9c60c59c4518308f91860c73e42b3120c18b2987d8a7e8317e10f444bd062fc21d549ba0c26342fc5274186008ed062ce22b418bb08cd0611c21fd491a0c59c47a831fff16a0c789c6a831617050449506130a17e29ca0c59c452831f4f18a0c549c4283091705044f90616ae2e418fbe8775a6c8308011320c2ffc748308b71520c25bc110132418600889063d223c418bd88b10618e234418f44891062a623841846082982508316dd1820c23742ed92041851a8c6027f0308fb17c0c73ec6f030bab13c0c31ac7703157b15c0c286c67031d871b0048e0610023d8185388b6062ffe3581849b896062b9e39818fd78a60611be388098c0c7e8c430317ff1f40c5bd45d031ff51b40c7abc4d030a751d40c79d455030a9304a64ca061002228185388f2063ffe2c818f6b8d2063a9e24818b978e20615e2288184408c20610e6208184e987b4a7e03092d1780c5f946e0316a51380c25d47603154304d64ac062c0e33018a8388c0617563d0185358b4061036350184c3894062ef636009c80c5bd452031ff51880c297c42031e9f1f00c29d45c0317e50ada4d8062ce226018b168e8063c5a2a0184c68c8062b1a22018bf18f006119a0a089600c200468030a711200c234c700317b31400c22046003164f1000c56bc15e1) (ReplayFast.packedGroup 6 0x80318dcc7ff4437308bd1f5cc25f42ed92eb984968dae617fe26b984d68eae615962ab98b658cae63d9622b98ae58f2e619a62cb98b698d2e613a624b98be98e2e62e6628b986598c2e6149620b985158fce62b562f3984398dce61556273985e98ece652322b39962c8cce63ece2339989c8f4e639ee2d398bff8d4e6727225398fa987dda727317ff149ccf8e43eed31398538884e65a321fa29f1cc331c5c730cc9191c4d8e6100626398ffe8e8e6157a2a3985be85f8a64731671111cc7ffc78732319161cc22346873084d121cca0e43ced38398abe85db250730c77181cc59dc407314f71fecc5bdc5fb308e71becc555c4fb308771decc5edc57b3265919ecc25dc47b31f4d1eecc5d345bb31e591aecccb644bb30bab1cecc581c53b3080318ecc7ff443b308bd1f6cc2af45db3157d1b6cc5f8c4db3176d1d6cc761c55b30c6b0e7d4cb6614e222d98b388f3663f462cd985ff8d366103624d984c38e366141228d98bf18c3662c1220d986028fd662da22f598ac68dd663fc62759855e8ed6615e22b598fb18cd66100623598f498f5663c0e2d5992f4859f26ab3167112acc206c72b3098714acc282462b317e310acc56347cb30abd172cc200c6cb331a90b2a4996610023a5985388a966146a32599e848896617223c59938c85e4258b30bff1a2cc5ffc48b31fff1c2cc30d450b30b91182cc5e4440b327991fccc285c5f330a971bccc74d4172d279985388ee663f462b99914c8ce665a32239984008f66614e22d9985ff8d6663ffe25999f4c8e666185e29998ff78c6662c6a21999b8c87c7a7d330801174cc29c46d331fff134cc24d475331d35154cc753c65333719057748a6610023c9985388b26617fe34998bff892663ffe3899849f8a2662b9e3099846f882663bde3f198f1a8bc663a3e37199e8489c6612223b1984408ac6615c20af0998cc54c43c8123198fb38f466503222b0968cc54344c31351997e085f8a4a331ff51c8cc2cc46021291984008c46614e221198f308f86612c21590970cc31ac6c33090714344986614e23a198fd18a866161a32198ab8888663b6a3c1984da8b0663d4a0cd09a0cc59c448331f791c0cc23e42c4928198fff8c06618ee20198f3b8ffa616ee2fe98bbb8dfa62dee27e986638efa611ce2be984638cfa610ee23e98fdb8f7a62f6e2de986648d7a63cb23ee892f4c784473d31fab14f4c564463d3151b10f4c33843d113ee98b388bba65ad236e99c3489ba617563ae9840d8aba6163632e999b488ba614123ce98b688b3a6698234e98602893a63af638e98bbd8a3a63f5630e98535883a612b63f698e838bda62a0e3769861c89da610063b698f098ada6103a1f8299b4c85a414e1236984088f5a654d20a7096b4c29c46ad3386912b4c2eac72d3081b14b4c2c6c62d3346910b4c26247cd31e311734c2a146cd316491334c2bc474d308111534c2e4464d315911134c205478d31d091634c78243f6934698b38891a660d20a089c34c581c50d31ebd04014c1a62da220699a608fea6180a2fa98ac68dea63af627a98bbd8eea63f562ba985358cea62a3623a98a838f6a63d122da9860c8200a6b530abd12d4c26347353080314d4c555463533c610f03486a62d0a3ea98ae18baa612fa08529b54c7ff44d53097d0bf14eaa62f061f129554c5ffc3eed32a9840d88aa63c363ca985d58b2a63cd634a98abd892a62f0e38a985168a2a63aa617e29854c200441530a711f94c2e145e5327491b94c22044e5315651d94c284456533d291994c252446531e711ce44f4a6125a2d299b988d4a67ba2252990848e4a64a9223089494c24b462532d891094c26b47c530a831714c5a946c5315231314c78547453172b1514c774c3d15322985c2888a6125a3c2985ff8b0a6462234298bb9890a629e638298e798a0a619a630298ee9880a62fa63fc985658bf26179637c9861589f262e563bc984c58af263c2a33c98b5288f26135a3dc98aa18b726193a35c98e918972614a61e7c9ce4c20045393274918e4c2204439315651f64c7f445d930c111b64c54844d9308331d64c30cc55930a331964c58cc45930cd31e64c5b4c599309d31a64c774c499317331c64c322c519316cb1864cc52441931d4b1fa4c2e445e931e151ba4c59347e01274985c28ed263f462b4984698cd263da623499b188f52619a62d4984e98d5263c86228892a4c274c7293168b14a4c7b2c42613149853888526170a3e498fd18b9263ffe36498a998992611663a4985858a9261556324985c8889262b223c498fb18b12613c234498b2989126110638498efc8a126164630498ba2881262a563f898b958be262b123789866989e263ba63b898f258ae26159633898f4588e267e021e149ec4c774c2e552d8985658d6262d96258986698e6262da6298986458c6262a56218984a58fa263c2a2e898a918da26196a1e749344c28a42ed13a898fb18aa262ca632898efc85d124513152b1e44c2aac59131f631a44c594c76e1248984008e22618421d109444c2e1461131fa31044c782c7e13090b1784c334c6e1316d31384c54ac76130cab1584c748c66130a53106048c26142235089e84c28d45a13161105c84d426170a250985ff8e4262de629098bf98c4262c562e109084c29c47c130b851704c24b46c131fa31304c2ffc74131fff1504c54b4641309651104c550c781331f11604c274c681308b31204c21cc701316f31404c5fcc6013082b1004c2aac7fe31eab17f8ce5846fe3159113f8c2bc477e31f6915f8c2cf467e31d0911f8c54247be30c9916f8c7c646be317bd12f8c311473e31f6314f8c220c2c2531f185c2887c63f463ef18bff8bbc62d1636f18aa589bc62f963af185958abc63c2a32f1864e88bc63a463cf18a918b3c62f7a34f18b29893c6196a2ae09c78c200451e3092d1878c7b4c41e308f31fb8c7b2c5ee308811bb8c5da44ee3092904d64edc611060b2295b8c2ffc39ed3371840088dc618023d7185388b5c6170a35718fd1895c6175239718e828a5c62f52)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf11b1ac5e8c4c6b0ba31d1ac31cc546b17d3191ac5aac446b1f631e1ac224c586b17e31a1ac560c486b176d1c1ac2744506b179d181ac5e943e2920359bea8ef527fab090317eac5e8c177d37d5851e89f562c7a15fc9deac796463492bd59daa8cf567baa23d58f2c8fb927bab0c0116eac59c46bab24d512eac78b473ab157b14eac2dec63ab3e1510eac2eac7dab0c6b176ac76ac6dab081b136ac2fac75ab163b156ac282465ab0ad1116ac790479ab0861166ac2a5469ab1ea1043849356180238d58b388a3562b1a30d585048835610363f55850d8bd5617563755863589d56514a33049daac2ffc56ab09bf19aac28bc46ab1f3f1eaac56fc5aab3c151aaacfe044aab2d951caac5f8c52ab3a5518aac58b442ab36011f2ac564c5cab081b1b2ac2e8c4cab0bab04434e95618022a558b388c9562af622558ebd8f15616f62c559f0a8d156175624558fd58e15618d628558ed58c156103620558e838fe562c762f9585438de56141227958bd18ee5615a22b958f208ce561886239584308f656174a169496cac30046b2b167112cac2634732b1dbd14cac78b4632b157b10cac75ec7d2b0b7b174acf8546d2b0bab134ac7eac752b0c6b154ac76ac652b081b114ac211c792b163b164ac2824692b1f13124ac2b44712b1583144ac7904612b176d104ac21847e2b08e5054a4bc56170a371585ff89c563b723b1592c28ac56622a3cb0998ac55ec462b1f7b1e8ac2eac5a2b1e6b1a8ac261c4a2b15db1c8ac5f8c522b1e050b124c4563cb23fe4908ac78442d313e1586008b8562af6361585bd8985617563a1586358a8563b56321585f588856614a0c709e0ac59c4582b09871a0ac5e1c482b0bab1c0ac79ac502b157b180ac786c5ac920158ac6828227fcb302517f2caf147e4937e58f8a89f9640f20a3a9df2c5dec57cb0a6b19f2c541c50d123e585248f7963f262de591a08d7963b1a17e292f2c59c473cb171314f2c5a2463cb17e310f2c233446813ee5866b8bb96105e36e58a9789b9668323ae5856d8ab963db632e584ed88b962bb63ce585d58b39618d634e58535893963cd638e5847d8a3962c7630e58a83883963ef63f6584018bd963ffa37658f1689d96117a3b65862a8ad962eda33658ece87c5246cb081b1eb2c5dec5acb0a091ab2c56343c5925658f208e59618c229658bd285a5262cb167110b2c28f47ccb0ba71732c200c6ccb16071332c781c74cb09071532c541c64cb0bab1132c7eac78cb0c6b1632c29ac68cb081b1232c7bac70cb0beb1432c5dec60cb162d1032c78b47f4b158d17d2c28246f4b1f8913d2c21c4774b17b115d2c318413a133a584c388e96175616069ed2c7f245b4b1ebd1ad2c78644b4b08031cd2c2e6c534b1fab0f034c696180221a595808fa967f022ea584018da963ffa26a5845e8ea96157a2aa58bb68ca9612fa22a58bf18f296130e2ca58ec38d296175624a586358e296577228a584358c29610c220a58630879027e4b29851792cb2146e4b33c51392cef14764b175d1592c9c14664b14f71192c31dc7a4b16f71692c331c6a4b15571292c231c724b2a791492c2b2c624b1ecb1092c572c7c4b3f811712cac046c4b0cd31312c274c744b17d31512c200c644b1ffd1112c5ccc784b08731612c2f4c684b08bd1212c9964704b176d1412c55f412ed30258b7a880963fea3fc595c28bf163d0637c594c289f16590a3dc49de2c5d742eed2bc58bae859da678b1fff11e2c5d743ced3dc584008b71614e235c585c2897163f4639c58bae8a7162cba31c58aae887164e0a3ec58ebb8bb16118e36c5953c8d3124d8b0b7b1d62cc9142c592ac585048cb162c621e409162c5f8c798b1e1b1662c79ac2f0d34c58565893162d9638c58f658a316139630c58ae58831619a63f458b698bd1613a637458ee989d162fa63b4584b98ad16141633458e8588d162a563d4586198b51616e635458439895161556394586058a51617a631458491885163c863e4585a18b9163ec636458aac8991613f23a458ba28a916688a24849922c241c448b1d871e22c200c588b33850ffe4d11619b2244584688e1163ea2284584408c1162a52204585788fe163fa22f858ab28de161822278597028ee163f52152095c2c5d742aed33858e898f612470b1f8905044f616172617e296c2c7c343c59358585e0827424b0b27051cc2caa14530b175d043b4c6163cb221858f5e8fa16560208029742c28442d313685849689a163cba3a858eae826b2550b1ecb1942c274c450b0aab1e42ca3e4590b175d05bb4d2164a620aaa9242c2b2c710b09cb1442c334c610b1dd31042c282c7e0b0c0b1782c556411b13705866982b2a4e0b092d1d82c5974560b155d04d64cc16180223058b388f4162dd62d058ef58d416147625058abd8e41618e229058b4a8c4163c5a210585e08f816111209d09702c24b46c0b155d1302ca9e4740b09ad1502c2b2c640b1ecb1102c572c780b0cd31602c274c680b17d31202c29cc700b1ef31402c21cc600b0aab1002c2f4c7ff3080117fcc29c46ff30b8513fcc7e8c77f3170515fcc5e1467f31f0511fcce5847bf30af116fcc7d8c6bf30a1112fcc2c6473f3168d14fcc7b8463f3088110fcc27a47df30b4105844bbe614e236f985c289be63f463af98ba28abe62bf232f98efc88be615e23cf98fb18b3e63c2234f98649893e62b2238f98b7482a6251f30b85187cccc243f4520f985c28fde62d722f798bdc8dde62c8a27798f228ede6128a2b798fc28cde63f72237984dc8f5e63b722d7985118d5e618462579853b8c5e272f30bab04c34a5e62da20a0898bcc255c42f308c71f3cc7d9c6cf12e799f5c85f8a6cf32a7912dc499e617563a79847d85db254f30801193cc24b444f3165d1e3cc557458f30ba11a3cc5e8448f309ad1c3cc220450f315cb183cc5f4c17a520798b1d8fee617562fb986358dee6103627b984c38eee616f6360095dcc28ec6773157b11dcc581c7b73169516dcc78b46b730c550401496e62cba39b98aae8bae25373) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ddd84ae8d77616ba25dd8fd08e776135a29dd85658c7763d9621dd8ae58fb7619a62edd84e98db762fa626dd8b998eb7614962add84398cb76155622dd85e98f3764cb22cdd854f8d3766cea24dd8b038e3763c0e28dd8a838c376175620dd8fd58fd7614d62f5d840d8dd761636275d845d8ed762e0e2b5d84c38cd762e76235d8e838f576108e2d5d8bbd8d57674ba255d84c68e576157a295d85168c5763e9a215d85048f976120a2e5d8f898d9761086265d850e8bd0274bb1671152ec7e8c64bb17e3112ec224c78bb174d162ec2df468bb1f63122ecd30470bb0983142ec282460bb3369102ecbeb47f3b158517cece0446f3b179d0be149e763ffe3b9d9a4e8ae765b3a339d8f7188e7613c63d9d9c568307a5b3b0bff1acec7ffc4b3b2e9d1ccec289c533b154f18cec7cbc433b17af1f4ecdbd42add2e9d85ff8da76459a269d944e8ea762af22a9d8be38ca7611ae229d8f678f276185e2c9d96a6874ba693b0bff124ec79b4713b23f50f9f4a27654ea309d917a8dc72413b08031f8ec7ff45e3b08bd1bc64dc76125a271d85ff8ec76715a2b1d9b168cc762f4e231d8fd38f476196e2d1d8aef8d4762b7e251d9fc08e476675a291d84ae8c47616ba211d8fd08f876135a2e1d85658d8763d96261d8ae58e87619a62a1d84e98c8762fa6221d8b998f07614962c1d84398d07617a6241d932c8e0763e3e281d9df68c0762c5a201d8f168ffb63e9a2fed8ba68dfb6131a27ed9e0a85f8a77db0c0115f6c59c467db0bff11f6c55ec7bdb1d7b16f6c2dec6bdb0bab12f6c7eac73db0c6b14f6c76ac63db081b10f6c7f6c7ddb08bb1776c261c6ddb173b1376c2fac75db0a871576c5e8c65db0ba31176c5c0c79db366d1676c5f8c69db15931276c230c71db1f431476c264c61db1d5f1076c5db47edb081d17b6c28746edb179f13b6c7bd476db356d15b6c282466db2fad11b6c57947adb1ea116b6c32044ea1356d8600895b62ce2396d8ac68a5b674c2316d8eaa885b63c823e6d8b848b9b644420c709b36c59c44cdb0bff1d36c7f8c54db15131936c560c44db179f1e36cde3458db176d1a36c5e7448db0ac31c36c757c50db1ef51836cbeb440db0a091fd6c582465192fad85388deb6131227ad8fa68eeb615e22bad91b4820d2675b0c0111d6c59c47b5b3dd516d6c5bc46b5b34ad12d6c78b4735b1d7b14d6c2dec635b3e1510d6c7eac7d5b0c6b1756c7bac6d5b163b1356c2a1c755b0ba31556cb2b4655b176d1156c5e74795b35850f8a4b2b6174a3fcc9a56c3004495b098d13164e2b6180228ad8b388c2b62a0620ad8b338fcb6177e2f2d9fea8dcb67ac2272d84438ecb6190e2b2d85438ccb63d0e232d85d58f4b63f562d2d86358d4b63cd6252d840d8e4b63dd6292d85bd8c4b63fd6212d8f168f8b62b1a2e2d92e6828226c5b21cd1b3a498b6485a3a2d8b168a8b63af6322d9f0a888b67f9a3c2d8fd58b0b61782342d8f7582742485b16711c16c2334505b1f891816c5f8c405b3979115a4ff363af62fcd85bd8df367c2a27cd8fd58ef3618d62bcd8f758cf362c7623cd84e88f73618c2169496e6c286c6b9b0b7b19c0497363f1239cd8bd88a73610e231cd866082742439b16071f66c241c5d9b15071b66cac044d9b0bab1d66c31ac559b0a6b1966cbd3412cd22cd85ff8f3363ffe2ccd8af78d3362fde24cd8ff78e336183e28cd8f138c33613ae20cd85a78fd365a9a0a1e97a6c261c6e9b0a8713a6c5dec769b17a315a6c2e8c669b162d11a6c78b47a9b159315464b5362ce2354d8f2c895367f1a394d86358a536150e314d8bd188536509a3e4d8b038b9362a0e364d99c68993617563a4d85358a9362c0a324d8a898893610363c4d84c38b1362ef6344d8504891362fc6384d8466858b2509b08031826c7ff4409b0cbd1bc64fe3616f62f8d9362878b26f1b1cfb13c6c2a1c771b176d15c6c56741745338d8b0388e36120e3d8d8a838b6361756358d86358963614d6398d84c38a636150e318d84ed886362ef63e8d8bd18ba362c4a368d8b1689a363c5a3a8d8fc98aa36122617e29946c29c4451b16711e46c24b4591b1fa31a46c2ffc491b2a751c46cbdd4511b30f51846c8bd4411b2bf51f86c26fc5e1b17a71b86c577c4e1b1f3f1d86c56fc561b095d1986c2d74461b09ad1e86c7b2c5a1b09d31a86c21cc4a1b0aab1c86c2bc4521b1f631886c2624421b08931f06cf0545c1b17e31b06c26344c1b1dbd1d06c78b4541b157b1906c75ec441b0bab1e06c7eac581b081b1a06c546c481b0bdb1c06c5cec501b08471806c2824401b1f131ffac5f845feb1e891bfac560c4feb1d551dfac2b4410c92bf59b7a8cfd63cda23f58b5f8f7d63b5a2df586718d7d66faa25f58f038e7d6120e29f58fd58c7d618d621f58e838fbd6150e2ef5862185e8a6deb3675137ac241c75eb2b01157ac31ac65eb0a871fea48bd617fe3cf585178b3d63cb234f58f5e893d6683238f584018a3d650ea09da987ac95d441eb0cd71fbac273c60e92f7586008ddd62ce2277585ff8edd616c22b758fb08cdd63f4e23758f2c8f5d63d7a2d7584018d5d6734a091892bac2ffc72eb217514bac32dc62eb15df183a485d64d6a3e75933a8b9d6136e31849b3ac796450d12675983a8e9d62fbe3bd4953ac59c464eb0bff113ac7c3478eb1ddf163ac78b468eb1e591df2491d62ef6387584018a1d614d61506983ac59c440eb2bd51fdac57c45f6b09891bdac5bc44f6b34b51ddac58b4576b1e2d19dac2334476b1f891edac26345b6b22b51adac2eac4b6b081b1cdac261c536b3ab518dac9ad4436b17e31f5acff545d6b1e591b5acb864150d26b58f2c8c592756b0bff155ac26fc656b1f3f1b0048ad62dd63cb58ef58b2d6774a33049a5ac29c4496b1fa31c5ac2ffc516b157b185ac75ec416b0b7b1f9ac5dec5e6b3e151b9ac2eac4e6b1fab1d9ac31ac566b0a6b199ac23ec466b09871e9ac7bac5a6b163b1a9ac2a1c4a6b15071c9acff54526b2035189ac5e9c426b1f3f1f1ac56fc5c6b) (ReplayFast.packedGroup 6 0x33538bf188d4e130e3d538ac38b54e2f0e355385d58954e3f5639538f358a54e3bd63153856d8854e2af63e53866d8b94e12f636538f0d8994e2c5a3a538f168a94e109a32538f2c8894e3ffa3c5385de8b14e2afa34538ebe8914e15de385385fb8a14e146a30538a888814e5b263f9391a08be4e169a37938f7789e4e2bea3b9385328ae4e122a3393856a88e4e19163d93866982e2a5b2716711ac9c5bc44b2716891cc9c2224532709cd18c9c5894432717b11f49c2cc43b092e9384be8da4e3cb21ffc9349c3004752716711549c7ffc652716071149c241c792715071649c2eac69270c6b1249c29ac71271dab1449c206c612709871049c2fac7e2709db1789c5dec6e2717e31389c58b476271e2d1589c224c662708cd1189c5d347a271d4d1689c7e4c6a2725e51289c8d0472270aef1489c7bbc622716251089c58247c2708891709c28d46c2715f51309c2994742716591509c31c4642717b11109c5bbc782709151609c2fdc682715d11209c2c84702729231409c5a2c602715111009c79047fc73dd117f1c274c6fc7094118a449f8e3cb23be38b5e8200a57c716d119204cf8e3ffe23e38abe8f78e3afa2de385778d78e17ee25e38a888e78e146a0b9094f1c2e1463c71fff10f1c5ee47e993ee385d18bb8e2f4636e3866189b8e3b063ae385c18db6255c70bff1971c7ffc45c739631e71c57bc59c717ef1a71c7fbc49c71e271c71c275c51c70b4f1871c7cbc41c72f631fb1cdd8c2c752f639db18dd8e18d627638f2c8fe3276c70c0115b1c21ac66c70beb11b1cb50c7ac71e4116b1c31846ac7169512b1c2f0418e13963917a8a58e180231638b388858e17fe3e6393118b98e3f02366385b08998e3ec23a6384708a98e3f4e326385408898e657a3c6386358b18e1536346396218918e3cb238639b3a8a18e3d7a30639ed18818e3c0e3fa384548be8e3f5637a385cd878624f47092d1dd1c5da457470b6919d1c28a447471ea904d64f68e117a2da385d28d68e100625a398d4825527347080114d1c7b4c634708f310d1c7b2c7d4737231751cda146d4717691351c2da475470c2917914aa8e100232a38bd988a8e10e63ca391918b28e6d8634a386698928e13a638a38f2e8a28e185230a38bb98828e3da63f2385b48bc8e3b5208809b91c24b44e4708f31d91c7b2c564736851991c9a241359232384968f48e10e62d239b618d48e13a6252385148e48e3d9609ac9491c2e14624709491091cc70c7c4726311711c21cc6c4739311b424988e18023a2396118a88e2e4a32238f928888e2f5e3c238f378df9258470bff1a11cff0c4847156d1c11c7cfc504737d51811ccf0c40470c6b04834ff0e2ce22fc392e18df0e678627c386358ef0e16f62bc396c28b73267870c0111e1c21ac7b870beb16e1c58ec6b872d4312b24970e17fe39c38f1b8a70e630a0cb698e1c29c443870b851f61c25245d87154905784db0e2f6626c384398eb0e19a62ac384e98cb0e2ee622c38f658f30e6d0a17689661c2e1469871eb91261c741471870aa91461c2da4618717731061c334c7e87080b17a1c782c6e870959049c49d0e43c209869da1c556c56870b0719a1c7e0c3fb123438ef98f50e19a6177296a1cf3541801354385d58950e2c0e36749ca1c2df4528717e318a1c261c42873c151f21c2eac5c871f4d1b21c55ec2c5926438fff8e90e678a0a1e9521c5d74177d32438bae853da448734431e21c7b1c5887080517ba4d10e608624439fc18e10e2d1e28438bae85eda60871db71021c5d742aad3f839bc18be0e778a0a3e9bc1c97f44f071e591dc1c7e8467052b839642830fa6707175d1ec148e0e4e0616709ec1c24b45b07095d1ac1c2d744b0709ad1cc1c2b2c53070cd318c1c5dcc43073a031f41c59c45d0736751b41c7af44d0708051d41c581c55071e071941c541c45070bab1e41c7eac59070a6b1a41c206c49071e9b1c41c261c5107151b1841c2e6c410709db1f81c58945e072d031b81c243c4e0709851d81c7a14560717e31981c28244607098d1e81c5b447e812d038b388d40e3a32250386748e40e2c322903848c8c40e3f9221038bf08f80e3ad22e0385048d80e1552260385428293a740716711501c2e1464071eb91101c293c780736751601c7af4680708051201c581c70071e071401c541c60070bab1001c7eac7ffb0a6b17fec206c6ffb1e9b13fec2e6c77fb09db15fec589467fb0a8511fec32147bfb0a0916fec33a46bfb17e1048c497f63f4639fd85bb8a7f610ee31fd8463887f62aee3efd8ebb8bbf63dee36fd953c89bf64e0a3afd907c8abf6159632fd8f6588bf62b963cfd86698b3f613a634fd8be9893f62e6638fd85258a3f62a5630fd8439883f615563f7d85e98bdf651f2377d932c89df612ee3b7d9b3a8adf62c0e337d8f0388df62a0e3d7d85d58b5f63f56357d8535895f61036397d858d8a5f6130e317d8423885f62ef63e7d9e3e8b9f62fc6367d8ff1899f6140a3a7d84c68a9f6157a327d8fb1889f64f7a1f129e3ec59c458fb1fa31a3ec224c48fb174d1c3ec7d8c50fb34c1183ec220c40fb0a091fdec248c5f7b33691bdec2d0c3f6d27bd8f218eef62e06092295dec3004677b167111dec2ffc7b7b1fff16dec5d646b7b22bd12dec2944737b165114dec585c637b179710dec9af47d7b160d175ec795c6d7b175d047349af62f623abd85f58aaf618d632bd84838d9d2457b1fff1e5ecbc54597b323d1a5eca8f4497b349d1c5ecce74517b0bff185ec7ffc417b333d1f9ec57bc5e7b1fef1b9ec789c4e7b09d71d9ec2d3c567b1f2f1fa64ccf62cee233d8b388f4f617fe2d3d949e8d4f63fe2253d84048e4f66c5a1fa6949ec555c627b0bff109ec73dc7c7b1ef7171ec5ddc6c7b0c7716a6498f617263a3d84c98f582547b160d0f7b4c8f62ce2223d84968f0f617fe2c3d8fff8d0f64f3a243d8b7a8e0f63fea283d8b068c0f62b7e203d8f338ff7612ce2fdd8e978df76165e27dd861f8ef76147e2bdd8b5f8cf76177e23dd850f8f77618be)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x279b84408ee6e13520b6895cdc7ffc673727eb11cdc238c7b37326b16cdc76346b3716ef12cdc77d47337351b14cdcaa6c63370aef10cdc7d347d372341174dc206c6d370bab134dc581c7537216b0bfe4aa6e3ffe329b8f4888a6e146a3c9b95c58b26e3dde349b85a68926e4682389b840d8a26e1756309b84758826e3b363f1b8a8c8bc6e19c2371b8ff089c6e2f223b1b84a08ac6e1166331b914888c6e13a63d1b8ad48b46e135238f09a8dc7ffc4a37162d1c8dc55ec52371d7b188dc5dec42370bab1f0dc7eac5c370a6b1b0dc206c4c370b1b1d0dc7a6c54370c07190dc2e6c443715071e0dc8d04583717fd1a0dc262448373e6b1c0dc586450370aef180dc53f4403709991ff5cf7445fd716491bf5c24c43ddd27eb8fff8efae7dd62beb8b168cfae2af623eb8bbd8f7ae17562deb85358d7ae130e25eb8a838e7ae2fc629eb8bfe8c7ae775621eb85be82bba7dd716711775c7ffc6dd7236b1375c2bbc75d71f4d1575c5d3465d717e31175c261c79d70b871675c5e1c69d70bab1275c29ac71d71e6b1475c766c61d7157b1075c581c7ed7159b17b5c786c6ed71e2d13b5c5ff476d7234115b5c7df466d70a891a5048dae3ffe3d6b851a8b5ae7756356b95c5895ae2ffa396b8f778a5ae2c0e316b8ea68cd8242d71f7d1a354f9ae3efa2e6b8fa68d9ae19d2266b8b168e9ae2c322a6b95b0875ea64d71e2d1135c7c4c78d71d7b1635c7eac108d346b8ecd891ae2af6386b8b168a1ae3c5a306b8426881ae76563fab8b0d8beae14d627aa9bd5c766c4f57159b10554eeae2ce22bab8fff8ceae146a23ab95c58f6ae3dde2dab99558d6ae2fc625ab84c38e6ae2f0e29ab85d58c6ae3cd621ab8ecd8faae2af62eab8f0d8daae2a3226ab8b168eaae3c5a2aab85448d6ca65570b931155c5df47957162d1655c55ec69571d7b1255c2eac71571fab1455c7a6c61570b9b1055c33a42c313f2b8eee8bcae2eda372b85fd89cae175608fa9d95c2e1456571fa31995c7ffc46571fe31e95c744c5a571d8d1a95c5ff44a5723411c95c5bbc52570bbd1895c2d3442571eef1f15c27d45c5716791b15c31e44c571d0f1d15c263c54571e831915c2d0c445715231e15c54ac58570cd31a15c22ac485709ab1c15c7d8c505728f91815c2c143d25202b91f2859c27f971d8d11a04bf2e2e9237cb846488d024f970cc910b94ef2e17562bcb8abd878b267970c0111e5c7c547b970a9516e5c5b046b9708610f204972e51f20b229ce5c2e1453971fff18e5cd3cc43971fff1f65c832c5d9731c31b65c5ecc4d9708731d65c25e455970c791965c334c459709d31e65c79dc599726431a65c287c4997098f1c65c5dcc519738f11865c26a4462120cb8fff8fd2e3cee2f4b8fff8dd2e52e6274b8bae8b92a7697157d15a5c7ff46697160711a5c541c7a970bab16a5c29ac6a97081b12a5c261c7297177b14a5c58b462971e2d10a5c7d347c97174d16f24b92e3ffe364b851a8992e6b163a4b95c58a92e3dde324b90258892e2c5a3c4b8abd8b12e2ef6344b85d58912e14d6384b84c38a12e2a0e304b974985f8a4097084d1fc5c75345f1717e31bc5c261c4f170bab1dc5c581c4ba52b8b85328ce2e2bea238b9ee88f62e12222d8b85268c5ca6b171fff12c5c9f8c7317160714c5c541c63170bab10c5c29ac7d17081b1745c5dec6d17162d1345c78b475171d8d1545c5bbc651723411145c77d4791709891645c2d3469173dd10f774922e3ffe388b8bb68a22e5816308b8f9e8822e10063f0b8b038bc2e2a0e370b85d589c2e14d63b0b840d8ac2e2ef6330b8b1688c2e3c5a3d0b8ec68b42e4682350b8b778942e1312390b8fa68a42e169a310b85778842e3dde3e0b9e798b82e5fe6360b8fff8982e12f23a0b8f3b8a82e143e320b84fa8882e52463c0b8bae8f742581737f312d94d02e5546240b9fd98e68a70170cd31405c274c601708d31005c5ecc7fe708b3132c4bfce3ffe22f29bf9c7ffc4fe716071df9c541c57e70bab19f9c29ac47e7081b1ef9c261c5be7177b1af9c5f8c4be7162d1cf9c213453e71d4d18f9c5d3443e708cd1f79c7bbc5de70aef1b79c8d044de716091d79c5bbc55e73cf31979c93cc45e71fa10f3b4f3ce170a2cf38fff8d3ce18b21e769279c7ffc71e70a651479c28d461e71ef51079cddcc7ee7317317b9c95cc3ced3773853889dce12223b738b088adce15e23373994088dce2f663d738f528b5ce19a635738645828524ae71fff1cb9ca48c52e70979050f4c5ce3ffe27b290b9cf2cc7ce725b31739c581c6ce715071339cdccc74e70bab1539c29ac64e7081b1139c261c78e709db1639c5dec68e717e31239c58b470e71e2d1439c7e4c60e725e51039c79642c493fb396288baca5f67095d1bd9c2d74135927b385c88eece2e662bb386698cece2b1623b385c58f6ce3d2a1f5496d9c334c11a535b385a688d024b671e591cd9cfe345367080318d9c31ac43671cfb1f59c32f42ed92eb385388dace146a26b385c88eace2f222ab384888858265670cd3064548ace3e6a1f749e59c934c5967373313f14d2ce2cb224b38ebe87ff27167152b1459c5cac61670cd31059c774c7e670acb1799c53cc4f4537338b3889cce3ffe3b338b038acce120e33338a8388cce17563d3386358b4ce14d63533840d894ce130e393385f58a4ce150e313384ed884ce2ef63e338b168b8ce3c5a363392f2898ce12263a338ec68a8ce2f46323391a0888ce2dde3c33850f8b0ce131234338fa6890ce3f12383385a68a0ce149230338577880ce3dde3fd38b128bf4e13ea37d38fcc89f4e3cee3bd394f18af4e524633d3843888f4e678a3dd38ed08f7425ba7256104834d74e11660b9092e9c7ffc73a71e5914e9c7ff463a70bbd10e9c55f47da71d7d1769ccf8c6da70aef1369c2fdc75a717331569c28d465a715111169c334c79a7158b1669c2e2c69a71e95066a4934e170a38d38fff8a34e3cee30d396a68834e18b23f538fd08bd4e53c63753850f89d4e4c863b5393498ad4e5d26) (ReplayFast.packedGroup 6 0x15f5134bc28d4752f1eef154bc553415dd32978fff88a5e680e3c97850f8b25e170a3497862c8925e19923b169c4bc5d34512f0b7d1cf34c25e3a9a20979cf38fc5e153a2f178e7e8dc5e2efa27179cc38fcaa762f1fff158bceb6c662f1e59118bcf89c7a2f0aef168bc28d46a2f2b8b128bc7bbc722f3ee7148bc7d14622f1e05108bc58147c2f3a17170bc2d346c2f1d4d130bc8b1446813a178bff8a85e3ffe32178b168885e2af63c17998a8b05e1756341784498905e1036381785238a05e4682301784c48805e73ce3fe785de8bf9e2efa37e785fb89f9e2a223be785c88af9e2e6633e7866988f9e2b163de785c58b79e119635e78f4a8979e3c9a0cd49cf3c5ff453cf085318f3c77b443cf169d1f954fb9e3ffe2ee798b38db9e2c5a26e78abd8eb9e3af62ae78fbd8cb9e175622e78fd58f39e3cd62ce786038d39e130e24e785cd8e39e2bb628e78b128c39e66ce20e78bf18fd9e130a2f678b428dd9e17ee276784c78ed9e2a222b6785548c94266cf08e311b3c5af47acf17fd16b3c2a746acf3f2b12b3c53f472cf1fed14b3c7a642c3131678fff8859e169a3e678ea68b99e474e36678b5e8999e2ffa3a67854e8a99e7e5632678ff68899e17da3c6799358b19e3b1a346791a08919e2dde3867840d8a19e183630678efa8819e17563fa78fd58be9e553637a7856d89e9e140e3ba784c78ae9e2c4a33a78642853f2474f0c011ed3c7ffc5b4f17e31ad3c561c4b4f1d871cd3c5e1c534f1fab18d3c31ac434f1e6b1f53c2eec5d4f086b1b53c26ec4d4f1e1b1d53c8d04554f16091953c5bbc454f1f351e53c77d4594f39271a53c5ff4494f1ded1c53cfcac514f151d1853c7a74414f169d1f93c73d45e4f0b311b93c74c44e4f098f1d93c7904564f09411993c8a44464f09a91e93ce3c45a4f32811a93c274c4a4f09111ae94e49e153a29278e7e8c49e7e5621278ff68eeaa7c4f16711713c7ffc6c4f0b551313c9a1c744f1f4d1513c5d34644f154d1113c7bbc784f15f51613cb91c684f17e31213c261c704f15871413c761c604f0b871013c5e1c7f8f0bab17e3c7eac6f8f0c6b13e3c29ac778f1e6b15e3c77ac678f1d9b11e3c2b6c7b8f157b16e3c2bac6b8f0cbb12e3c21ac738f159b14e3c74ec638f1e1b10e3c78b47d8f15951763c8d046d8f08891363c2a24758f16891563c5bbc658f16251163c9d24798f24c71663c73f4698f1f7d1a504931e100238c786008a31e3ffe30c78bfe8831e3bda3f479f958bd1e3d3a37478bea89d1e528e3b478e8c8ad1e3e223347864288d1e3c823d4784c78b51e1282354784408951e2aca394784d48c8a2528f0c0118a3c7a44428f0c911f23c22842f612e4794c38d91e408e264785d58e91e10362a4784c38c91e429622478f168f11e3af62c478fd58d11e108e24479f108e11e7e562847854e8c11e2d7a17fc9023c766c7f0f157b17c3c78b46f0f1d8d13c3c744c770f234115c3c5ff4670f161b11c3c2a747b0f1f7d16c3c29ac6b0f3f2b12c3c566c730f1fed10554a61e2e26318784828861e3c5a3e8791a08ba1e2af6368785d58206a4d0f162d1d43c55ec550f1d7b1943c7dec450f0bab1e43c7eac590f1e6b1a43c206c490f1e9b1c43c78ec510f08bb1843c23ec410f09871f83c2e6c5e0f08471b83c576c4e0f15951d83cc41c560f176d1983c77b4460f17fd1e83c2df45a0f17e31a83c78144a0f16251c83cf81c520f3fcb1f104c41e153a21078f4e877527c0f16711703c7a146c0f08491303c33a4740f1fd51503c2a74640f1cfd1103c5db4780f1fed0b0c4b01e3c861d229a03c2e14480f1fff1c03c2b74500f1f5d1803c79dc400f176d1ffdc31645ff708fb1bfdc73ec4ff70bab1dfdc31ac57f70adb19fdc55ec47f70a1b1efdc761c5bf72fcb1afdc58b44bf71e2d1cfdc213453f725e518fdc80ac43f7214b1f7dc58945df70aef1b7dc59644df70a351d7dc2fdc55f71511197dc2e4445f731731e7dc22cc59f716651a7dc799449f709d31c784e3ee3ffe28fb85e28c3ee2f8a20fb84628fdee3d8a2f7b94b98ddee3ffe277b84118edee3cee2b7b85c28cdee18b2237b90ad8f5ee2a3a2d7b84ce8d5ee153a257b8f4e8e5ee2d3a297b95ad8c5ee75b6217b8bfe8f9ee54f62e7b8b168d9ee2af6267b85d58e9ee2d7a3810953dc7ffc64f7263b113dc2bbc78f71f4d163dc5d3468f7154d123dc7bbc70f715f5143dc5af440f5307b84698220240f708011fddc30045f7716711bddc7ffc4f7717e31dddc261c5777158719ddc761c47770b871eddc5e1c5b770bab1addc7eac4b770c6b1cddc29ac53771e6b18ddc77ac43771d9b1f5dc55ec5d770aeb1b5dc316c4d770cbb1d5dc21ac5577159b195dc74ec45771e1b1e5dc78b4597715951a5dc8d04497717d51c5dc222451770a89185dc5bbc417727491f9dce4ec5e770a191b9dc33a44e771d191d9dc7c4456771e41199dc2504467708811e9dc55945a770c791a9dcc8a44a7709a904c74e4ee1802293b8f488c4ee3fd2213b8acc8f8ee19222e3b84508d8ee3a420bb0931dc300474771fff151dc7a4464770b55111dc28d478772b8b161dc7bbc687716bd121dc2d3470771d4d141dc5f8c60771587101dc761c7fb71fab17edc31ac6fb70aeb13edc316c77b70bbb15edc21ac67b709bb11edc5bbc7bb71f3516edc77d46bb71cf512edc31e473b71d3114edc263c63b71e4110edc2a447db70941176dc5e646db72291136dc2aa417ed3adb8fff8ab6e2c0e32db8a8388b6e17563cdb85358b36e103634db84c38936e2ef638db8b168a36e3c5a30db90a58836e15de3f5b851a8bd6e5716375b8f7789d6e169a3b5b8ea68b79256b7092d19adc7ffc46b731c31eadc21cc5ab736c31aadc59e44ab709d31cadc743c52b71ecb18adc78a41359215b84008f96e3ffe2e5b9f958d96e3fda265b8ef68e96e17da2a5b8b3c8c96e18f2225b8e878f16e131e2c5b95cd8d16e6386245b8bd98e16e10e6285b9b618c16e19a6205b84e98fe6e2c522f9b8bb98de6e3da6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b118fc596c7a3f159b168fc74ec6a3f1e1b128fc5894723f1595148fc8d04623f2fef108fc5ff47c3f1ded170fcfcac6c3f099d130fc7a74743f169d150fc5f54643f201f110fc7904783f08a1160fc7484683f1f11120fc76c4703f1d85140fc5b44603f1d59065c4807e2bc23fef856887a225fdf0a9d1bf7c73f44fdf1f7d138b4efbe3ffe2bef85778cfbe455e23ef8f778f7be3a9a2def85a68d7be2fc625ef8ac38e7be3f5629ef84bd8dd3a63df0cd310f7c5ccc17213eef8b128bbbe109236ef84c28d0824ddf092d1d77c7e8c55df17731977c53cc45df0cd31e77c774c59df0acb1a77c22ac49df172b1c77c26b451df28f91877c7d8c41df1f0305914fdbe3ffe2f6f8ffa8ddbe3dde276f8b778edbe455e2b6f85778cdbe50de236f8bf18f5be16fa2d6f9d378d5be1756256f856d8e5be2af6296f8b128c5be145a216f8b428f9be130a2e6f85468d9be131e266f9f4782fda74df0c011537c7f6c64df1e3b1137c22ec78df15951637c7f5468df31071237c775470df0aa10af24a1be2ce2306f84c3881be2b0e3faf8ec38bebe170e37af85d589ebe3f563baf86358aebe14d633af8ecd88ebe14f63daf8abd8b6be197635af8e7d896be3a7639af85168a6be2b2a31af8fc6886be620e3eaf85448babe2eda36af8ef689abe3fda15189d57c274c555f0b231957c2aac51f122af851a8ae2a795f0b851657c7ffc695f09491257c7fd4715f26f70f774a2be170a30af8fff882be11c63f2f93a78bcbe2ffa372f8b0389cbe3c0e3b2f8a838acbe1756332f8fd588cbe14d63d2f840d8b4be3d36352f8f1d894be1176392f8f3d8a4be11f6312f8a8d884be17363e2f8e838b8be108e362f84ed898be2ef63a2f8aca8a8be3cee322f862c888be3c0a3c2f8b128b0be485e342f9c4785bba485f1fff1c17c973c505f0a2d1817c7634405f23411fe7cf81c5f9f1e851be7c2a144f9f0aef1de7c2fdc579f098f19e7c28d4479f15111ee7c2aa45b9f0b911ae7cf14416d125cf8b388e73e2b9a29cf85248c73e7c4221cf8f898fb3e46822ecf8bb68db3e2e0626cf8f4e8eb3e6e9e2acf8bea8cb3e102222cf84218f33e2da22ccf8f448d33e19c224cf8ac88e33e2e6628cf84598c33e19a620cf84e98fd3e11562f4f85958972a6e9f1ff504e649d3e170a3b4f8fff8ad3e153a334f8f3b88d3e18b23d4f94078b53e3c0a354f8fff8953e661e394f9f958a53e3fda314f90478853e151a3e4f8ec68b93e2dde364f92478993e15de3a4f8fbe8a93e17ee324f8fff8893e3fea3c4f8f778b13e7d1e344f84c78913e6b1e384f8b128a13e15b6304f85d58813e10363f8f858d8be3e2d36378f8ead89e3e2e0e3b8f91a08ae3e3b86338f8f1888e3e2c923d8f855c8b63e2e221e689ac7c2a144b1f23411cc7c206c531f161b18c7c2eac431f0a6b1bd54fa3e16862e8f85548da3e5986268f85b48ea3e61522a8f8f418ca3e3ee6228f8f528f23e11a22c8f8fda8d23e2da6164a9247c28d45e1d388f8fff8a23e5246308f8ffa87bba411f0a2d1f87cf1ac7c412f0f8fff8dc3e2dde270f8ffa8ec3e3dde2b0f94918ae2a661f16711187ca1047a1f0b151687c23ec6a1f14fb1287c73ec721f0bab1487c7eac621f0c6b1087c2b6c7c1f157b1707c32ec6c1f0a071307c286c741f153b1507c5894641f0a2d1107c5654781f1d8d1607c8d04681f08491207c7a14701f0bd50a7e4a03e2b9a300f85f28803e7e563ff78ff68bfde3c0a37f78b3889fde7c423bf78fc38afde108e33f7862388fde17563df78fd58b7de14d635f78f4d897de3cf639f78b6d8a7de3f3631f78b12887de14923ef78ffa8bbde139a36f78fbe882aa4def26310b774ebde100a1624957bc2e1465ef1fff117bc5ee479ef160d050f4b3de170a34f78fff893de17ca38f79c3b8a3de2d7230f78b22883de3c8a3f7793e58bdde3cee37778bdc89dde143e3b77989b8adde19923377847d88dde39f63d779f1b8b5de175635778635895de15b639778abd8a5de143631778ec3885de2c5a3e778f168b9de405636778426899de42963a778b128a9de15de32778b2c889de146a3c7785fb8b1de2a22347798b9891de14ca375a9c3bcd6dc50ef3db7183bc332440ef1fff1fdbc85cc5f6f3f8d1bdbc31ac4f6f1cfb1ddbc922c576f151d19dbced2c476f39cb05774f6de104a2db785e2885ca6b6f0b8512dbc7ffc736f0a5d14dbce3ec636f1e7710dbc31647d6f3297175bc79246d6f0b45135bc2114756f31c3155bc5ecc656f1fb3115bc21cc796f0c73165bc334c696f16d3125bc274c716f17d3145bc5dcc616f0c8b105bc54ac7e6f15ab179bc7b4c6e6f1ecb139bc5aac766f0b69159bc5da4666f1fc9119bc79647a6f1fff169bcb0dc6a6f3e37129bcc4dc726f0a1f149bc781456ad3137856e884de3eba176c9f1bc23ec5c6f1cfb1b1bc2eac4c6f0c6b1d1bc55ec546f0a1b191bc761c446f162d1e1bc97943c592c378fff8d0de6bae2437850f8e0de15ba28378fae8c0de2eda2037847d8ff5e39f62fd785d58df5e18d627d7856d8ef5e2af62bd7850d8cf5e3b0e23d78b128f75e2c5a2dd79015878b26baf092d12ebc7e8c73af082314ebcad5c63af08e310ebc7f8c7daf16bd176bc7d8c6daf3cd7136bc58b475af084d156bcf65c65af171d116bc7c743d253cd78abd8b35e3af634d78bbd8935e662a38d785d58a35e3f5630d785358835e3d363f5785cd8bd5e2a0e37578b0c89d5e2ffa3b578f4c833a256af092d19abc7ffc46af26931eabcf15c5aaf38f11aabc26b44aaf3d971cabc26a452af16a918abc7db442af162d1f2bc263c5caf0bf71b2bcfcac4caf157b1d2bc321454af0a9d192bc5a7444af0bab1c084f15e10022c5784968d15e3ffe24578a8e8e15e3d5228578ed48c15e113a20579f958fe5e17ee2f9784408de5e3bda27978ba08ee5e2ffa2b978b0a8ce5e3efa2397851a82bba7b2f080116cbc24b46b2f1fff12cbce3c4732f09ad14cbc2484632f1eed10cbc27b47d2f0b23174bc58546d2f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fc18b3297f062b526fc1a760874a29f83092d3be0c7ffcaf8309ad33e0c7bb48f8309ed3de0c5854b7830a6535e0c5cd4978317b50b775cf06100253c1849698f063da643c184799f7062d165dc185b49b7062ed24dc1bce09d706135a55c19c789970613da45c1849085852f38308012ce0c5994d3831da924e0c5854e3831741044054706100261c18496907062c527ec18f1497b0611026ec18ed4826b29d8316153b60c5564ad831da53360c2ad419b146c197d9824b2f5830acb2d60c7b2cd58315cb2560c334ce58309d32960c5f4cc58317332160c21ccf9830bd3132c573063ffe6cc1bca093306143e74c1adc0953063d8a64c184e2913062b8a78c19321963063ffe68c1a3a092306186a70c1849a9430615de60c1a84090306b5027f4184e997d0615566f41a94093d06100a7741947c95d063a1e6741864182c8a8e831fff3da0cb3dcb68327df35a0ce97c96830aef39a0db504a6831ffd31a0c200c8683157d3ea0c2df4ba830b13175f5b5062c0e4d419daf9d506175655418ba699506130e45418f0285f8af28344412ca0c24b4d2831fff24a0dee04e2830c3528a0c24d4c2830aef20a0d6a04fc8309d32f20c22ccdc8308732720c9964ec8308d32b20c2f4ccc830cd32320c5f4cf48317732d20c322cd48315cb2520c5da4e48309152920c5454c48316652120c27b413597c418ba087852b88308013620c24b498831ea93a20c5aa4a88309ad3220c24a41101444184969e1063ffe584185ae9a10612ba484184d69c106159650418f65981062b96404186699fe0613a65f818be99be062e664f8184399de0617a65781932c99e0615de4781849a9ee062c1a2cf6adc0c208cd70333c525c0c29c4e7031fff29c0c7964c703408121c0c30d4fb0309352ec0c2bbcdb03340b26c0d4204eb035a812ac0c274ccb0308b322c0c21ccf3030aab2cc0d4a04d303179124c0c2e44e303265928c0ca3e4c303091120c0c234cfd030b232f40c2bc4dd030cd32740c7c0ced030c832b40c2b84cd0309732340c5dccf5031d290bb456a062d166a81848a92a062cca72818f328e3c2a5030a713140c2e1485031fa33e40c22ccb90308733640c2c2c99030aab3a40c5e44a9030b913240ca3e489031f633c40c2444b1031d233440c5a4c91030af13840c54242e8950818a959820670160b2aa040c7ffcfe032cf72f80cf9fcde0377011fcf53c0618261de8bb80c2f34ae0315cd3380c5d348e0355013d80c5f8cb60309873580c761c96030bab3980c31aca60316073180c73ec86031e593e80cb4fcba03303f3680c7ff49a0308033a80c55f47d655501969f994063cb24501981f9e4063ffe59018ffa9a4065a7e49018f779c4062dde51019157984065e7e410193a49f80615de5e018fa69b80646824e019b9f9d8063b5656018f4d9980614b646018f1d9e80611765a01847d9a8062b2a4a018b5e9c806100652018f0398806120e42018a839f0063f565c0186359b00614d64c018a8d9d0061736540184ad990063a0e440184239e00617d6580184ed9a0062c4a480196bf9c006100250018600980063ffe40018f898fffe2e062fff9c7f8dffe2eda27ff84218effe2da22bff9b7f8cffe190a23ff85fb8f7fe53fe2dff8f208d7fe128225ff84408e7fe2d5230a894ffc300463ff16e510ffc54c47dff17d5177fc74843b6136ff8fff89bfe131e3aff85ac8abfe168632ff8bec88bfe2a463cff8fe48b3fe2e5634ff8bb4893fe3ba614f29c7fc300451ff1671187fc587441ff201f1fbfc54645eff16191bbfc79044eff17091dbfc33a456ff1f1119bfc5f5446ff1f211ebfc7a843b612d7f8abe8d5fe3efa257f8bb68e5fe19d2297f8f9e8c5fe3e26217f8b0e858627cff1fff173fc33246cff1ff5133fcb4fc74ff1eef153fc5bbc64ff303f113fc8abc78ff0aef163fcf6fc68ff333f123fcbcfc70ff0a2d143fc2a3460ff1d8d103fc744c7f7f234117dfc200c6f7f150713dfc29ac777f09db15dfc5894677f0a8511dfc7a146cdd3dbf935f8b6fe175635bf856d896fe2c0e39bf8b128a6fe3ffa31bf8401886fe2afa3ebf8bc98bafe2fc636bf98d98761a4d7f16711d5fc33ac557f1e3b195fc22ec457f09871e5fc5654597f17e31a5fc2df4497f1ffd1c5fc7f54517f1507185fc29ac417f09db1f774fcfe19a61732979fc206c6e7f0bab139fc581c4fc53b3f86728acfe2afa1dd4999fc5dec467f0a6b1e9fc541c4fc52d3f84968d4fe3ffe253f8ffa8e4fe2cf2293f863c8c4fe3dde213f8b778f8fe3a1e2e3f84c78d8fe1686263f8f418e8fe2a462a3f8a958c8fe2e56223f86698f0fe3ba62c3f85658d0fe29e6243f85b48e0fe2ed2283f8ad48c56a607f0cc9101fc7ffc7fbf27df1e7b4bf7e3ba637df8a7982da24fbf1fff1defc208c57bf3caf19efc917c47bf1f451eefcf3cc5bbf2a5f1aefc9b7c4bbf3a5f1cefc2bbc53bf174d18efc7d3443bf17e31f6fc5e1c5dbf1e6b1b6fc786c64bd26df8b388eb7e3ffe2adf85f28cb7e74be22df85778f37e76be2cdf9faf8d37e2fc624df84c38e37e175628df853d8c37e2af620df9a2f828b27ebf0b7d17afcd57c6ebf17fd13afc77b47e553b5f8f038ad7e2a0e335f8fd588d7e14d63d5f8b3d8b57e2ef6225e9aafc7a744abf169d1cafc214c52bf164718afc791c42bf1fab1f2fc29ac5cbf093b1b2fc2aec4cbf15950eea4e97e3ffe2f9e952fc2c4c515d325f8b0288d0244bf16711e2fc28b458bf17131a2fc5a243f19245f85c28e17e3ffe285f9a798c17e3ffe205f93cf879da7f3f0aef17cfc8abc611d379f947c8748a4f3f399f1dcfc5af4515d2b9f84968ce7e2a56239f8b958f67e19a62d9f8ee98d67e1596259f8a798cc8a733f0c0114cfc2f94633f3f6f10cfc57347d3f3bef174fc5d346d3f1f4d134fc5f8c753f0987154fc561c653f1d87114fc2e1c793f1787164fc2eac693f1fab124fc31ac713f0a6b144fc79ac613f1deb104fc246c7e3f1d9b178fc2b6c6e3f1607138fc2d6c763f0cdb158fc32ec663f) (ReplayFast.packedGroup 6 0x1dbf2768c227ceda317e32b68c261ccda33c152368c2eacf5a3157b2d68c58b4d5a30b4d2568c2d7ce5a30a352968c5d74b64162d18fff90b46ff221d4ebe68dfe4480a15cd184009b3462ce24cd184969d3463ffe54d18a92993463a4a44d185929e346102e58d18b979a3468b2248d18e9a9c346177a50d18abe9834612fa40d18ace9fd46173a5f518ebe9bd46f5c24f51b8b09dd467f1a5751845799d462fc647518efb9ed4611de5b5186359ad46130e4b519e0a9cd462a2253518bad98d46175643518abd9f5462c5a5d5184269b5463f124d5185a69d5462daa5551855c995463d5e455185579e5463f1659518f479a54613ea495184e99c546168651518aa5831d2c2a30c0120a8c59c4fca31fff2f28d7e44dca35c512728c2944eca316512b28dad842c2d6651862c8239a8ca3157d3d28c7ff4b4a316073528c541c94a30bab3928c29aca4a309873128c5dec84a317e33e28c5d342c595c5185c29b1463ffe4c51bfc89d1462c4e5451850b9914642e64451861a9e146166a5851849a9a14615de4851a0289c14618b25051b730981468d824260a028c7ffc3ced7f918e9a8c612bf231da137c8d3d849f2355913bc8c25f4af231fa133c8c7ffc8f231e773dc8c74d4b7232dcd35c8dc58497230c6b39c8c5f8ca7230beb31c8c261c872317873ec8c2eacbb231e6b36c8c55ec9b231e1b3ac8db0442c5955918fff9964645e645918e9a9e64656021ffcacc8c5ffcd3231fff24c8c58fce323153f28c8c5a9cc3231ea720c8c2a5cfd2316972f48c24dcdd2315cf2748c7ebced2308df2b48c77bccd2368112348c2e14f52317ff2d48c7ddcd5230c592548d5844e52316072948c781cc52309072148c2eacf9231fab2e48c31acd9231dab2648c206ce9231e9b2a48c216cc92308bb2248c261cf1230b9b2c48c2a1cd1236e112448c2cfce1231fa12848c24b4c12317ff2048c5d74fe2347112f88c55f4de231d1f2788c28d4ee236e612b88d8f84ce23641104d651c462ce27b11849696c462ffe6b11840292c463c0a73118b0294c463d7a63118b8790c462fc67d11850497446ca226d118e8f93446146a7511b7309544662b663e0b288c30048a231e353c88c5b34b22338113488c5e7492231f9d3888c20d4a22325c13088c5c4482230ce93f08c7904bc230be10f0c5b8462f464e1185d19d8462a264d20ab08c24b4cc2317ff2308c7e84f42336752d08c30d4d4231e352508c747ce4236e612908c26b4c42346c12108d9044f7c17c118f7a8567ab823087317595b0462ce24c1186389d04610e254118f8488e12c82317ff2208c78a4f02308050b87560463b0e17e2b408c2e14902317ff3808c7f24a0231f773008c316480231fa13ff0c5ffcbfc345e137f0cd9d49fc30c353bf0c78d4afc31d1f33f0db9848fc346c13df0d8f84b7c30b3f35f0dbb8497c31d8739f0c31aca7c3378d2b7058f86170a43e18bdc9f7866d865de1b9e09b7862ed24de198e19d78613a655e18bb9997865b667520a2f0c3004f3c31e072cf0c241cd3c31fab24f0c31ace3c30c9b28f0c2facc3c35ee120f0c2b04fdc31dc1063857b86100a08a8b770c78149dc317e33b70c25f4adc31ebd0efe59b86157a46e18b8987552f5c362e12d70c5e8cd5c30ba32570c544ce5c3159d2970c7d0ca6c162e1844390b86150e7ce185d59738618d66ce184c393386120e74e18401953863ffa64e1858989aa289c30c1d3c70c5874b1c308033470cb74c2f4548e193a482202e1c31df52870c24b4c1c36e612070de184fec30a352fb0c26b4dec327053ab053d86180277618b3895d863ffe6761852891d862ca27b618b0b96d8614ae6b618e9a92d867f1a736186359e982a6c317e331b0cce943ff9436196d985c2afac30a353f305758614d66d618bbd858b29ac31f8904385d5862d4a1514aab0c24c4141165618f68879028ac31df50acf5e58613260ba2acb0de184d2c30a3524b0c29941429716184c694586157a6161923a878b282c309c31c085f986b6425e6193829b9863d964e61bd609d98613a6566184398c70accc317332330c334c3be57a6185f585ec2b4c30bab042d5a986734a1618a530c5e6ce4c309072930c5864c4c31e990efe509863ffe7c61a2d0971863d8a6c618ae2931863e8a7461a050951863ffe6461a030879da88c31ef50b775e186191658618b459a18619a6486184e99c18611a650618bd99818663867520a030c2e14ff431fff2fd0d3c84df4315b927d0c7ae4ef431d0f2bd0c263ccf430a0523d0c3014f74370a12dd0c221cd7431e8725d0c2eace7431e6b29d0c206cc7431d5b21d0c261cfb431feb2ed0c8d04db4317e326d0c78c4eb430cc32ad0c22e4cb431ed90bd8516863ffe79a1b05096686e34269a18b5c926869e421e76b8d0c2e14a3431fff30d0c332483431e773f50d3c84bd4315b93750c7ae49d431d0f3b50c263cad4370a13350c221c8d430c873d50c2a1cb54316873550c7a1c95430bab3950c7eaca5430c6b3150c29ac85431e6b3e50c206cb94309873650c546c99431edb3a50c5daca9431feb3250c589489430a853c50c5a14b14323413450c5f8c91431d8d15f15c286174650a18b618fb8ac1431fff2050c287cfe431e772f90c2e14de4317b92790d9484ee4331c32b90c21ccce4309d32390c7b2ce7817b218b2187d8ab64315f53590c8abc96430a653990cc70ca64309153190ccacc2f6543218ff187d8afa4309a50440574863e6a1cf4b690c211c3e254d218fa185f8aea4308b32a90c21cc4cb165218538914863ffe7921ae60964862dea6921967b92486186a7121849a9448615de6121bd60904868d827e21b9e09788613a66e2184599388610e676218bc89588617226621932c918865d667a2184889688611a66a218ae99288615e272218669948863ba662218a84908863c127c218570970863a126c2184b9930862ee674218505950862e166421864591086149678218605960861896682185b4920862ed27021a7e094086125a60218fff900862a5a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68c98501923262c0670c98a9194326e3125080b064c24b48193424131f05fd26de925f498b06856dade93574924a453d26125a7749851a91022ae9317f533a4c76fc8e930a9f3da4d192418bd5b4984009ad26125a4b4998e19cd262f665349843998d2619a6434984e99f5262ee65d4986459b5263d964d49b8a49d526135a5549a3609952671e2454985b49e5262ed2594984909a52613da1e14a4a4d4524e293160d0edf54526125a6149ab24905262c3e7e49851a97926dcc26e49bc3093926135a7649ba0485a7aac9346493324c5834153d464984969e926146a5a49b7309a926f0c24a4984d69c9268d827560a924c59c4c493092d2124c2014f89316052e24cd9d4d89316072624c781ce8930bab2a24c7eacc893081b2224c261cf0930a472c24c741cd0930a092424c5f8ce09308cd2824c224cc093097d2024d2424ff1361f12fc4c214cdf1321a927c4c290cef1373892bc4c56dccf131dbf23c4c2a7cf7131f5f2dc4c317cd713596125c4db9847c617389840094e26170a6389849690e262f727d898bae97626e3126d89b744936262d9275898aeb956263fae65898bb491626146a798985329662639e66989848a926262fa6098ab8c4c2e14a3130b4530c4cc70c83131d233f44c5eccbd130cd30a955ba26b5124e89b3449da26113e5689915782d7acd1326ef2344c8c44f5134a890bb456a262c3e6a89915785a7a951308013944d4384a51336313144c563c8513690905875f22618025c898b389b226170a4c89842c9d22618b2548985db99226696644898ebe9e2262c0a58898f5e9a2262c0e48898f039c226120e508985d5982263f56408986359fc2610365f09842d9bc263c764f0984c39dc26148e57098b9d99c2617d6470985049ec263b2a5b098bf19ac26119a4b0984299cc263f3a53098acc98c262f324309840c9f42617125d0985889b42612aa4d098f209d426178255098b60876c2ca13164b2284c5b4c2b6579098bb49642616d269098b1496dc2921379f10b385c426169a0a08a884c29dcc21309572084c21dcb4117e098496978262e666e0984599382619a6760984e995826159666098b4591826135a7a09b80482852b41350093504c28d49413092d3904c2bdca4131f673104c231c84136e613e04de184b81309ad3604dd02498131ff50ebb5d026125a5409853299026e0125960a204db984f01378612c04d6584d0130a652404c26b4e0130ced048a540263ece6009857b90026504a7ff1846397fc63ffa6ff18b0393fc62a0e77f185d595fc614d667f18ed591fc610367bf1842d96fc611766bf184c392fc6148e73f18bbd94fc63c0a63f18b3890fc62fc67df184bb977c62e9a6df1a0f8937c6702275f19a60957c63f3a65f18504917c64b820bb6bcf8c7d0cb3e315a334f8ce04493e30c4338f8c2334a3e30c050504587c63a9a4160a0f8c3004fde316712f78c2e14dde374712778c5d34ede321a92b78ce044cde334c12378c290cf5e3179d2d78c270cd5e30a092578c20d4e5e309892978c5c44c5e30b892178c7904f9e309412e78c55dcd9e31d772678c7edce9e31ef72a78c26e4c9e337312278da3c4f1e336312c78ccdc4615168f195de8890a91e3092d3878c7e8ca1e30aad3078c5ab481e3083d3fb8c30f4bee30b6337b8c269c9ee31e973bb8d9dc411ed577185d587a6acee30b8523b8c3164f6e31fa135b856dc613520880b5b8c59c496e30b8539b8d11c4a6e30b1f31b8c55f486e31ffd3eb8c581cbae3150736b8c2eac9ae30a6b3ab8c206caae3085b32b8c22ec8ae309873cb8c291cb2e3177b34b8d09c492e317e338b8dd1c4a2e3174d30b8c2afc82e321a93f38ce044bce334c13738c5ee49ce3175d3b38c5e3cace3179d3338c7e748ce30a093d38c20d4b4e325c13538c204494e30a0f3938c2aa4a4e30b693138c8d0c193142718b389f1c62e265c7184829b1c6145a4c718fa682822e8e317e32a38c5d34c8e31f431c08511c6146a7871bc30961c690e268718b0682afa90e3175d3838c2454a0e30a653038c7fd412bd40718b389fec6170a5fb184969bec63f464fb18fff9dec6b32257b1b15899ec6e26247b1841e9eec6187a5bb18ed39aec62b2e4bb185f79cec68b2253b18e9a98ec62afa43b184be9f6c62b3a5db185ce9b6c63afa4db1b8b09d6c67f1a55b1858f996c62fc645b185079e6c618d659b184c39a6c6782a49b1842c9c6c62a2251b18bad986c6175641b18abd9fac62c5a5eb184269bac63f124eb185a69dac6157256b184af99ac62f1e46b18e829eac6146a5ab185329aac615324ab1856a9cac63fe652b18be98212ac5630a712158c59c4f9631fa32e58c7ffcd9631d0d2658c2c34e9630aa72a58c325cc96309ef2258d1644f1631d352c58c2ef4d163157d2458c25f4e163159d2858c2e74c1631d7d2058deb84fe6371612f98cfe34de63091f2798c5f8cee631ff72b98c30fcce630c6b2398c261cf6633c152d98c5444d663175b2598c2eace663157b2998c58b4c6631f892198c2d34fa630ab92e98c297cda631e9f2698c763cea6309f52a98c2d0cca630a352298c2994f2630ad52c98c31d4d2631f8b2498c274c2a9571318600944c62ce2613185c2904c63ffe7e31a218978c62cc26e3185b0938c63ec276318aa3958c62e8e66318be3918c6184e7a318f13968c614ce6a318e9a928c6f5c27231b8b0948c68ca2623184b3908c62a4e7c318663970c618b26c318fd0930c6146a74318bae950c6dcc264319ed298f8288635cd13c18dc0c4b0630b673418c2f9c90630c5730a85c0c6bf2250318400980c6170a403184969ff463ffe5fd1be689bf4618b24fd1b2e89df462d9257d18f6499f46139247d18f6b9ef463a6a5bd1a2c89af46f5c24bd1b8b09cf468ca253d185de98f463afa43d18adb9f7462bae5dd18eab9b7462f724dd18a889d746193255d191a1875a2cba31fff22e8d8b44f3a361512ce8c219cd3a31f9724e8c207ce3a31d3528e8d1644c3a37ae120e8dc584fda346512f68c25f4dda3) (ReplayFast.packedGroup 6 0x73598fff94d6610da6359863690d6614da7d598b36975662a3a6d598ad693566d2b275598f8695566111a6559866f915662bde79598e9a9656668ea0a2cb4acc2e1492b317ff38acc7ffca2b3407130acc5bd482b37c993f2cc58fcbcb3153f372cc5a9c9cb31ea73b2cc2a5cacb31697332cc24dc8cb315cf3d2cc7ebcb4b308df352cc77bc94b35259392cc31643eed5259b14c989663c0a4259b3cc9f1662ce25c598bff9b1669d324c598e8f9d1662afa54598f1a99166c5c244598ffe9e1662c0e58598f039a166175648598fd59c1661036505984c398166148e40598e839fe662fc65f998fa19be6610a64f998ad19de662d9a5799a8f88310acf3317ff23ccc2cfcf73317ff2dccd3a64d7331d1f25ccc55f4e7331e3529ccc7ff4c733566921ccc581cfb331e072eccc2eacdb331fab26ccc206ceb331e9b2accc216ccb3308bb22ccc261cf3330b9b2cccc5f8cd333089324ccc7ddce3330b8528ccc5ee4c333175d20ccd4244fd3326ef2f4cc7f242ed16e999aa18261a9d3317ff3b4cd3d24ad331e5f334cc20348d33159f3d4cd4384167d5a9985c29aa664e0a4a99947c9ca662d0652998edc82c8ac53317ff214cc7e843eed7c998600972662ce26c998fff93266da3274998b309526616c264998470912662a8e78998ba3962662f8e68998613922663c4e70998553942663b4e60998533902663a6a7f199ad497c6696326f198a9393c668e327719ad8c95c663f420cc6b38cc7af42aa9471985c29ec6618b20cc6ad8cd3d24d6331ff50f9352c662afa73198ffe94c662c0e631985d590c6611767d1984c39746659822740b68cc30049a3316713a8cc7ffcaa335419328cc7e448a330a513c8cc5944b2330947348cc2d9c92330be7388cc205ca2331617308cc325c823315973f0cc315cbc331681370cc76049c331d353b0cdd064ac334c19330cc7a448c330a0d3d0cc7fd4b4331717350cd3d2494330917390cc55f4a4331ffd310cc241c84330c6b3e0cc2dacb8330beb360cc29843b614c198fd08239ae833665105c25506614e2641985c2910663f4678198fff9606695d268198e86920662e1a70198453940663e2e6019861b900662b5e7fe9856f97fa617be6fe98f3193fa613de77e98e9a95fa63c0a67e9ab3491fa6b7d27be9862c82ddab7d34be935f4c7e8416ed4be985c29cfa617fe53e98ffa98fa62c1a43e9852f9f7a6187e5de985bb9b7a657064de98bdc9d7a683d255e9848f997a6146a45e985329e7a6b50259e984e99a7a63f1649e98b159c7a63eaa51e98baa987a62a220a7ca0f4c3004fdd362690b3857ba617a22c00b774c20049dd30acb3b74c572cadd30cd33374c5f4c8dd309b33d74c2f4cb5d30cb13574c2f4411014ae98fff9cba6fcd252e985f798ba6103e42e98b139f3a6142e5ce98f6b9b3a63a9e4ce98b979d3a6f6d254e98577993a62afa44e9849a9e3a63ffa58e98b039a3a62a0e48e985d59c3a614d650e9840d983a63c7640e9845d9fda6130e5f6985239bda62ef64f698aca9dda684e257698bf199da62e9a47699ae08214af6d30b852db4d0144d6d30c5925b4c2004e6d3092d29b4c7ffcc6d30a3521b4c7fd4fad3160d2eb4c7bbcdad30a1f26b4c5bbcead34f492ab4c2994cad317a122b4ca9e4f2d30ba12cb4c2204d2d308d324b4c2f4ce2d30cd328b4c5f4cc2d30c8b20b4c572c85517e698e9a979a6c5c26e69a478939a63c0a7669a534959a63b5666698435919a617567a698635969a62c0e6a698ec38daa294d30c013934c59c4a4d36da93134c55f484d31ffd3e34c581cb8d31e073634c241c98d315073a34c2eaca8d31fab3234c31ac88d30a6b3c34c206cb0d31e9b3434c216c90d308bb3834c23eca0d309873034c291c80d30b9b3fd4c2facbf53177b37d4c5f8c9f53174d3bd4c214caf530a2d33d4cd3048f53179d3dd4c8f04b7530a0935d4c20d497530b8939d4c5c44a7531e4131d4c3004875365113ed4c7704bb530ac10ed85b6a6f9524da9b2d49d6a63f4255a98fb3916a2cb531fa1053b516a6100279a98496966a63f4269a9857b926a6118e71a984ab946a612ee61a98bd0906a617427ea9851a97aa611026ea9846993aa617a676a98ffa95aa62c1a66a9866991aa62fa67aa98ebb96aa63dee6aa98abb92aa6191672a98ae594aa614ca62a9953c90aa67c620c14be54c29c4b9537c893654d442499535a293a54c771ca95315e73254c5d5c8953164f3c54c58bcb15309713454c5d3c91530a353854d82a4a153160d0e97582a6170a40a984969fca62f725f298bae9bca6b5024f2984e99dca62a665729845999ca6f252472985a29eca63fea5b2985679aca614ca4b29848a9cca6191653298f4598ca61316432986699f4a63ba65d298be99b4a615964d298b959d4a639e6552984d6994a6164645298f7685da2f2530c012c94c7ffcd2530ae92494c5e44e2530b912894c2784c25308112094c5444fc5336752f14c2504dc5309f72714c581cec531e412b14c75f4cc530bab2314c29a4f453085b0bcc568a610026a298538928a6125a72298fff948a6f79262298492908a62a4a7c298592970a63f8e6c298bf3930a63c0274298457950a6146a6429850a910a6191678298545960a62d1668298669920a62da6702984e9940a62f6660298499900a62c967fc9845997f2663866fc9975993f262f2277c984f095f263c1267c98e8491f262b6a0aaebde4c2004b7930a7135e4d97249793524939e4c5404a7931e6131e4c2584879308673ee4c249cbb930a3536e4c76449b937e093ae4c2994ab931ff50b9359726100245c985389e726160259c984289a7263f2e49c98f0b9c726c39251c98b068595ac3930b8520e4c5ee4fd93175d2f64c59c4dd9316052764cd9d4ed9316072b64c2eaccd93081b2364c261cf5930a472d64c2824d59317e32564c2334e593097d2964c214cc59361f12164c290cf9930b172e64c545cd9930a65149453326125a74c98fd195326146a64c9b73091326f0c278c98a8a96326c192)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x464584708d6a2f48b0bd904545691615ee6a458abb92916100272458ffa94916547a62458ebb9091654f27c458bd097116174248e0b622c99e42c0d4c45953c89d22e88b7a852a22d521495096445855e91116131a2e58bc22c2004b08b0b853422c7e8c908b1fa13822c5e84a08b0ba13022c2204808b08d33fc2c7b4cbf0b0cd337c2c274c9f0b152b3bc2c21ccaf0b0aab33c2cc70c8f0b0af73dc2c3324b70b1ff535c2c5834970b68f139c2c75dca70b1ef731c2c55dc870b27493ec2ca3e4bb0b09b936c2c76e49b0b1fb73ac2c5edcab0b080532c2d7a148b0b1fe33cc2c2af4b30b098d34c2c7d8c930b080338c2c790ca30b1e0730c2c588c830b1fab3f42c5c0cda415e859b3a9ba162c0e4e858a839da1617565685853599a16130e468584ed8d462f50b16712d42c5d24d50b08c9050452a16103672858f0d94a16175662858f3590a162c0e7c858bc3972163ffa6c85840193216117a7485855e8b9e2a90b08fb3242c73ec890b0bab3c42c31acb10b0adb3442c581c910b1d873842c7ff4a10b08033042c2af4810b17e33f82c5e4cbe0b0b933782c58949e0b174919d05dc16180257058b3899c163ffe470586209ec1614825b0585289ac162ca24b0584a89cc1617ce53058b0b98c16192e43058acb9f4163b2e5d05862b9b41614ae4d058b409d4163b0255058f789941613e24505ba0c9e416bc0a59058ed09a4163b6249058ef59c41617d6510585d59841618d64105847d9f816120e7b58af02c2834dc0b68052702c7ff4ec0b08032b02c2c4ccc0b08bd2302c5db4f40b14fb2d02c73ecd40b1fab2502c31ace40b083b2902c2eecc40b0a1b2102c761cf80b17e32e02c2df4d80b0b932602c264ce80b39412a02c2794c80b0af52202c5c5cf00b7d612c02c58343cad680584839201618d6700585b59401617d677f8b002c5734800b174d3ffcce504bff31d9537fcd65849ff30aa50b2a5dfe63d226c18abfcc3004cff3167123fcc7ffcf7f357792dfcde5e4d7f30b8525fcd4fe4e7f345f9066354fe6170a63f9befc90fe68bf216f6befcd63e4bbf34cf936fcd57e49bf359f93afcc79bc630955f985c2997e62aae45f9862c9e7e63f425378acfcc59c4d3f30b8524fcdbd64e3f3163d28fcc24f4c3f337d520fcc581cfdf309072f7cc541cddf30bab277cc31acedf30a6b2b7cc206ccdf3085b237cc2facf5f3177b2d7cc78b4d5f3162d257cc5a24e5f30a09297cc3124c5f30b99217cc583cf9f308592e7cd4de4d9f31da13608533e63ffe74f984f7953e6103e64f984eb913e63a9e78f98f979f2e2b1f30b85347cc7ffc91f31d35387cc2cd4a1f309ef307cc207c81f309d73fbcc753cbef31f2f37bcd01449ef30c593bbcc7e84b7b157798fff99de63fba47798ed39ede62b2e5b798b9b9ade62cde4b79845f9cde6c3720beea9bcc7ffcc6f3757921bcc7d1cfaf317672ebcc275cdaf31f3726bcc26dcff2175798600955e62ce265798fff915e6a2f279798528965e62ca269798b0b925e63b2e5b60b8bcc2e943e2951798600985e62ce241798fff9f9e6ef725e7984209b9e616c24e7984709d9e62f8e56798f13999e6154e467985d39e9e62cce5a798e9a9a9e6e2c24a799fc69c9e618d652798e7d989e62eda4279845e9f1e610065c798b039b1e63c0e4c798a839d1e6175654798fd5991e614d6447984c39e1e62e7658798bbd9a1e62fc6487984aa9c1e62c5a50798ba6981e63a9a407985529fee62a4e5fb98f939bee6b2c24fb98f7a82c9aef731fff2bdcd66e4cf7375b923dcd4ee4f77343b92ddcc74d4d7730b3525dcc27bce773081f2dec54ee6180663b98bef906e287731fff3edcd96e4bb7309ef36dcc5fbc9b73081f10b95d6e6175e55b98bb7906e2cb736f5922dcc5b7cf3730cbf265c566e63ffe69b98f27926e63a9e71b98be7946e63c5e61b98e9a9bd6283731fff3f5cd32e4bd731f2f375cc79bc9d731f6f3fc85dae62c5a56b98abd99ae6175646b984c39eae62fc65ab9931e9aae613264ab986779cae63eea52b9938298ae6b64209aea15cc9d0c2fc57cb98fff972e62fde2172b65cc31ac67854cb984969d2e617ca54b9adec992e63a6a44b9b31c9e2e6deb258b98b7b9a2e68e7248b9aeec9c2e68a7250b9864f982e6146a40b9b7309fce68d825f3984d69bce6100a4f399b3a9dce6151e5739937a99ce63c5263e0a39cc59c4f673095d2d9cda4e4d6731605259ccd9d4e6731607299cc541cc67326f5219cc2eacfa730a6b2e9cc57d4da73081b269cc5decea73175f2a9cc2824ca730b4d0b16514e6a27279399fea964e63bea085eb49cd38e4cdb1493984e99c4e6655e1d22a89cc221cc2730a87209cc2eacfc730c6b2f1cc206cdc730b7b316c538e6146a7639bc30958e62cca0914b31cc59c48c73163d3d1cc24f4b47337d5351cc581c94731507391cc2eaca4730a6b311cc206c8473085b3e1cc5decb8731e2d361cc58b4987362d93a1cc5a24a873084d321cc5c7c88730a093c1cc2e7cb0730a35341cc2d3490730c49381cc557ca0730b99301cc299480731ef53fecc583cbfb35dd937ecc54449fb31fbd3beccc5ccafb30ad533eccc70c8fb3178b3decc5b4c3f655bd98fff9af662fde4bd9860f9cf6642e653d9a02898f66186a43d9849a9f766a0a20aeeaeecc74d4dbb36cd926ecdbd64ebb315032aecc5bdccbb35ed922ecc2e8cf3b308872cecc2a1cd3b30bab24ecc31ace3b3081b28ecc2decc3b362d920ecc327cfdb34649042f57b66170a6ed985df93b66548676d98bdc95b66999266d9864f91b666cea7ad98b0396b662a0e6ad985d592b6614d672d9840d94b662ef662d98b3890b663c5a7cd98b16973662d124c70b66cc59c499b337d53a6cc581ca9b31507326cc2eac89b30a6b3c6cc206cb1b3177b346cc78b491b3162d386cc5a24a1b30a09306cc2d3481b31f4d3facc557cbeb34f490b8f5bd6656024f599fc09ed62eeb30bab2bacc29acceb308fb23acc541cf6b3176d2dacc22f410056b598b3892d662ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x150725cac2eace72b1fab29cac29acc72b08bb21cac23ecfb2b09872ecac291cdb2b0c9b26cac2e6ceb2b177b2acac5f8ccb2b61f122cac5c5cf32b4f492ccac245cd32b167924cac5d34e32b08a928cac28b4c32b085320cac8f04fd2b179d2f4ac7754dd2b1f950a8c53a56ad2a76958ffa85c5aad2b0b85334ac75f48d2b157d3d4ac2b9cb52b0917354ac21649e914a958ffe9ca56474a3810a94ac238cc52b0abd214ac2634f92b56e52e4ac200cd92b1607264ac781ce92b09072a4ac541cc92b0bab224ac7eacf12b0c6b2c4ac29acd12b1dab244ac206ce12b169b284ac7a6cc12b085b204ac236cfe2b1e3b2f8ac23ecde2b15fb278ac546cee2b0b9b2b8ac2f6cce2b173b238ac741cf62b08472d8ac2dacd62b0beb258ac276ce62b177b298ade054c62b4815218ac59b4fa2b15ad2e8ac33249a296d158f1485da29a2b0a2d3a8ad6454aa2b1ec5328ac7c4c8a2b1ea33c8ac59e41085591586009a4562ce24915bf0a9c45614a251158b28984562d0241158ec09dfe2fc2b0c012f0ac59c4dc2b1e05270ac7c4cec2b16252b0ac2924cc2b0a09230ad0854f42b1e412d0ac2194d42b6445250ac7654e42b09d5290ad3054c42b1f23220a5085618027c158ef0970563aaa6c1585e087a22982b16e53a0ac3174a82b0a69320ac59a43b0944159e818210af02b0c012c0ac5c94d02b08a532225205618027015bff2940562b92601585e4900563c0a1618bff2c5db4bfcb0cc937f2c28b49fcb16713bf2d4f94afcb1e0533f2c7c4c8fcb0a1d3df2d9114b7cb1d5535f2c765497cb1f4d39f2c5f84141153e5860098f962ce243e58f489f79614a25de58b289b7962d024de58ec09d79614c255e58ed899796118a45e58f629e7963e2659e5850e9a7962c3a49e5b2229c7963b2a51e58aea9879613aa41e58b0c9fb9619d25ee5863c9bb9612d21798a772d1b94edcb0cc938b055b96180266e5b322859c28dcb5c653d72c5f14b5cb08c53572c7b1495cb3f8d3972c31aca5cb0b6b3172c2fac85cb0a9b3e72c58ecb9cb6e653672dc39499cb58e53a72d1944a9cb58e53272c59b489cb4aa53c72d0394dd4958e5ab129a3963e8e48e58bb38c612e1cb0c012872c5c94c1cb1f250f8a5039618027f658b3897d9614826f658b4093d963b02776584f895d96cc4a67658ad691d963d227b658f5e96d966cea6b658b0392d963c0e73658a8394d96175663658fd590d9614d67d658675975963d366d65842d93596130e756585cd955962ef665658548915962fc679658f169659612fa69658b3c92596115271658a8c945962c326165852a9059619d27e658f8a9799610ba1798b732c30049ccb16713b32c7a44accb2f753332cc6148ccb0a513d32c5944b4cb16813532c760494cb0a6105d85c99663860b90a932d1b04e7816265beb0875da84cb159d3e32c310c13455c6586009b196170a4c65aad29d1963c4a54658b92991963e4a446586529e196144e5865860b9a1963c9e486585d79c1962ede506584c0981962f0240658b3b9fe96cb8a5fa5862c9be963e2a4fa586649de962ce257a58f4899e967f1a47a5a2c89ee9672865ba586359ae96195e4ba585b59ce9617d653a58bdd98e96dcc243a5851a9f69614c25da5bb5c9b69617264da58bf19d6969ac23c14aad2de694cb4b1f4722d2c5d9cd98979a5b8e296696d64a69a5b25292696b94a71a58664946967f1a61a586359069615367ea58b1d97a96954a6ea5a2c893a96560276a58ece95a9612fa66a5840191a963e2a7aa58bf196a9618aa6aa59de58261a954b0c013952c59c4a54b0b613152c7d84854b08e13e52c2a0468c55ca586009b2962ce24ca585289d2962ca254a5866492d82c94b78a52252dba642fc578a584be962963ffa68a584839229618d670a585f594296de4a60a5af92902962b8a7f2597ba91312be4b76c515805bc9618024f258b389dc963d225725852899c962ca247258b409ec963b025b25853087ec2d64b7cc52592c31ace64b1cfb2992c5db4c64b08bd2192c200cfa4b16072e92c541cda4b0bab2692c29acea4b09872a92c276cca4b177b2292c5f8cf24b0cc92092564968d8269258ad482da2924b0c013892c59c4a24b0b613092c238412a941258b169f8963f265e258b129b896aff24e2586139d896102e2b00ab12d0b14cc4b0c012312c30ecf44b163b2d12c73ecd44b176d2512c22f4e44b0ba52912dc5e4c44b08032112c5a54f84b1f212e12c581cd84b15072612c2eace84b0a6b2a12c261cc84b177b2212c5f8cf04b0cc930125609611f668258e7d9209617567025863594096b18a5810b012dcf14804b162d3fe2c75343bc95fc5bde29bf162fc64fc584c39df163b0e57c585d599f1618d647c58b0388272f78b097d2de2c7d0cd78b1ffd25e2cb74c174573c59fc694f1618d663c58e7d90f162eda7dc5845e97716b4a20802b6e2ca3e412454dc585d59d716169a3642aae2c2b6c2c4965c5851d917162c7679c585d59671618d669c5840d92716f50a3f8cb8e2c55aca38b0b6b30e2c2eac838b0c6b3f62c23ecbd8b09873762c241c9d8b29b90bf15db165eea56c58fa29ad62cd8b65a92362d3064b5897ac585a18248ab58b53453562d5c64d9894ac585389cb163f4652c58fff98b162e1a1e94a162c31acf98b0cc91fc6573163d060b22b662c332463094cc585d59d31618d654c5840d99316f50a2dcca262c5714f18b17c53a22563162c0e68c5844392316f2c21ffcb862c3324634950c5953c9831651f240c59b189fd1616465f4584969bd163f464f4584419dd1615065b44aba2c24b4ce8b1fa323a2d6a64f68b0c832da2dec8413596b45866492d1612f228bcb9a2c7a0c4b9553458b7a98d16a28a43458b5c9f516c28a5d458fd09b51616ee4d45857b9d516100255458bd0995161742454584409e51612f259458ffa9a5163dee49458ebb9c516988a1576a8a2d7914c28b1fa1043b5051617567e45840d9ea12bc8b0b853722dafa49c8b78453b22c3164ac8b16452d225991616c2) (ReplayFast.packedGroup 6 0x6e8d8bdf93a363ab2768d85ac95a362cf2668d84029ba128d1b0b7d3d46c5d34b51b58353546c28b4951b75d53946c764ca51b37c13146c2e54c419428d8eca9f2362e9e5c8d8f729b236146a4c8d85329d23610ee548d94c29923618fe448dad409e236846a588d8fdf9a23613a6488d84ff9c23616fe508d8ec5982363dfe408da5629fc362dfe5f0d843f9bc3615fe4f0d8a7f87dfaee1b160d2b86d1294ce1b0c012386c59c4f61b480d2d86c2df4d61b174d2586c7ff4e61b16072986c781cc61b15072186c2eacfa1b1fab2e86c29acda1b081b2686c2c6cea1b169b2a86c296cca1b1d5b2286c7f6cf21b08bb2c86c23ecd21b17072486c2e6ce21b09fb2886c5decc21b27412086cd304fc1b7a852f06c2824dc1b0a2d2706c5614ec1b6fd52b06cdf04cc1b1f952306c2e54f41b17952d06dc834d41b15c92506c2f243c31720db10685db2a41b1f290f0c588363fea420d8be19f036b2aa5c0d8f189b036dd0a4c0d8b249d0361122540d8b88990363cd2440d8b9c9e0363ab2580d84ec9a0362db2091ca406dfad4e01b4b752806c227cc01b15272006c775cffeb0a9f2ffad2414dfeb44c527fac587cefeb48f52bfad1fd4b7e967f58ffa8787a8feb0b853dfac5ee412ed5bf584bb9afd62eba4bf58ffa9cfd63c3e53f58f5e98fd6100643f58b039f7d63c0e5df58a839b7d617564df58fd59d7d614d655f58ed5997d619d645f5840d9e7d6163659f58ead9a7d63c7649f5847d9c7d63dd651f58b9d987d62ef641f58eca9fbd62eda5ef586009bbd62ce24ef5ac7a9dbd63c8256f5a87a99bd6180246f5baea9ebd6145a5af59a609abd62b0a4af58b189cbd6151a52f58b2498bd6162242f58e909f3d619425cf58bfb9b3d67d1e4cf58ac79d3d618f254f58b9c993d6dd0a44f5bfba9e3d63db21db0ac7ac2f84d1eb1fa504aa523d6170a70f5862c825daa1eb15cd307ac233481eb73e50aaa5fdd618025f758b389bdd63d224f7585c49ddd62d225775864099dd63a42477584e8876c2f6eb2fdf0b9556dd610f66b75a882831ea96eb0a3539badb5d4a6eb1eb731bac76dc86eb53d53ebadf584baeb1ff5041b5b5d6170a4d75b4ba9d5d614ce557584b3995d6f6324575b7309e5d6b63259759382938e2d2eb44c524badf1d4e2eb6e6128bade184c2eb0b8520bac24b4fceb66752f3ac7cb4dceb1dbf273ac2bdceceb17b92b3ac5d7499916675b93a919d63dee7a75a360969d6bbaa6a75a71c929d6ae921f5eb93ac9c14a4eb4e39313ac545484eb60c925045f1d6170a5c75842c9b1d618b24c758ea29d1d62c8a54758f5e991d6100644758b039e1d62a0e587585d59a1d614d64875840d9c1d613b6507585db981d615ee40758f7b9fed62aee5fb584c29bed62efa4fb5a6049ded614ca57b5b2da99ed6a76a47b58b129eed62cf25bb5863c9aed62f6e4bb58fdb9ced63d067ac4a9dac59c4c76b080521dac5814fb6b17b72edac2824db6b1e8326dac2334eb6b09232adac290c702165b58a95916d62e5679b58669966d63ba669b58565926d63d1671b5938282452a36b177d30dac23ec836b23a50ffe5fad614e25eb58fd19bad63a1a4eb585869dad62e1a56b5855399ad62c6e46b585ef9ead616e25ab585319aad6187e4ab5848f9cad6146a52b5863f98ad6e16a42b58ffa8297af96b092d2e5ac5cccd96b08b3265ac334ce96b09d32a5ac2e2cc96b0acb225ac5a2cf16b1f552c5ac9c14d16b1515245ac59947c6170b585c2942d610ea60b58532902d6da6a7f358ea497cd63c8a6f358aa293cd616ee773595c195cd6122a6735ad4091cd619167b3584e996cd619a66b358fc592cd62d6673358f2594cd63eaa6335863a90cd614ea7d358b08974d616860c30b69ac2e149a6b7be93a9ac2e14aa6b7035329ac7ff48a6b16073c9ac2eacb26b1fdb349ac78ec926b16bb389ac23eca26b1ee5309ac7654826b08b53f1ac5db4bc6b1fbf371ac21fc9c6b0a7f3b1ac7db4ac6b08bd331ac75fc8c6b177f3d1ac23fcb46b1cff351ac5bfc946b1eff391ac27fca46b0b77311ac5ee4846b0bff3e1ac7ffcb86b175d361ac59fc986b5a813a1ac57fca86b09d3321ac77fc886b082b3c1ac74f43cfd58358ba69a0d6dfaa48358ac29d752e06b0bbd281ac5df4c06b1755201ac7fdcffab0b8b2feac544463dd6fd585be93f562e9a4a94bbeac3004afab167133eac5d848fab08e13deac5604b7ab152735eac57942fa94bd58ed49cf56e3821e14a9eac2e14c7ab0c590aab50f5619a67dd585088c1eabbab6e6136ead3d249bab46c1271c5d7562ce255d599d099756950a45d58bb69e756141259d5845e9a75648ea34c0a4eac3004e3ab167128eac2e14c3ab0c4120eac2904fdab0a512f6ac5944ddab0bf1276ac2f9cedab08172b6ac325ccdab0c57236ac5a04f5ab1d812d6ac7bc4d5ab09f1256adc714e5ab7855296ad4354c5ab44d5216ac5f8cf9ab0b7d2e6ac5df4d9ab0917266ac2b9ce9ab08592a6ad6014c9ab7d613b4a51356130e78d58ec396356175668d58635923562c0e70d58e7d9ed62a1ab1ffd306ac581c81ab1e073faac541cbeab0bab37aac7eac9eab0a6b3baac33acaeab081b33aac7f6c8eab1e3b3daac22ecb6ab08fb35aac5c1c96ab098739aac291ca6ab173b31aac276c86ab176d3eaac5f8cbaab08bd36aad19549aab08c53aaadf954aaab1e5732aada5548aab08533caac7fd4b2ab0c790be15a556170a49558ba69c5563a9a5155848b985562e2e4155b3289f582fcab0b852f2ac5fd4dcab0ca3272ac5c5cecab4a952b2ac239cccab0c59300251956d4aa7a55866496956ee0a1624b52ac2e1494ab1e91392ac7e4ca4ab0985312ac2b9c84ab0c913e2ac2164b8ab160d362ac7fd498ab1e573a2ac5c5ca8ab15e5322adf58488ab0835048b5e1562a3a58558ad69a1569d2a48558ffe9c156120e505586359815617d64055a7ca9fe563d225f9585309be5619921db0a7cac5f14ef2b08c52bcac7b14cf2b741923cac7ff4f72b16072dcac781cd72b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x789d8bf99627619a6689d8b699227613a6709d8b99942762d96609d85c8902768d827f1d8f229cf02be3b678d05c25bc76170a4f1dbf0e9dc7610b2571d862c99c763a8a471d8b229ec7612ee5b1d951e9ac76146a4b1d857b9cc76198e531d85db98c76898a431d9a599f4763afa5d1d8b039b4762a0e4d1d85d59d47614d6551d840d99476130e451d84ed9e4762ef6591d8bf19a476a1da491d84c29c4763aee511d853298476cb6a411db3da855dafc3b761d2f0ec2a9cdc3b0a67270ed6c642a4d761d853895876170a661d8fd19187617fe7a1da26296876f03a6a1d8e86928762e1a721d85ef948763cc6621d848f90876146a7c1d8b0697076187e6c1d8ffa9307614be741d85bb95076590a641d8532910762f7279e8bc0ed0074b03b089f340ec28d4903b6e61380ede184a03b7149300ec208cc2e9401d85c29ffb6125a5fed8fd19bfb693da4fed8f229dfb6638657ed8bd999fb610e647ed86399efb619a65bed84e99afb62fa64bed86459cfb63d9653ed8b5598fb6135a43edacf69f7b64e0a5deda6a69b7b6e3124ded8b769d7b63e0655ed8a8a997b63ec645ed851a9e7b63c8667f4acf6d6d24d3db6a093324527b6edda71edb776947b6146a61edb730907b6f0c27eedb93a97bb6fe924a08b776c2e149ddb7bf533245dbb62c1a56eda37691292cddb7f450e9151bb611267aed84be96bb63ffa6aed8b0392bb63c0e72ed848394bb62a0e62ed85d590bb63f567ced8635973b614d66ced840d933b6163674ed8f4d953b63c7664ed8523913b6173678ed85ed963b62e7668ed8543923b613b670ed8eca97db2a1db16713076d87c481db1d4d3fb6c561452415f6d8ffa9bdb6f4da4f6da9b69ddb6a1c2576d8f0f99db6dada476d84bb9edb696da5b6d86749adb686da17f6a5b6c2614e6db52490b1254db63ebe636da7a482a7a86db50e13eb6c787cbadb1ebd3cb65b5b62cf24d6d863c9d5b612ee556d8ac7995b62eba456d85a19ba22f2db0c012cb6d45b4d2db086524b6c5704e2db17c10f0c545b62ce2616d8b2a905b612aa7e6d8ac6979b62b9a6e6d8670939b61412766d90d4959b62b0a666d8ac7919b616866a6cbd36c587cb4db4f490b4f5a9b618024a6d85c29c9b6a1c2526d8ac7989b63c3e426d8e829f1b6f0da5c6d8f209b1b62c624c6d85749d1b62c92546d8408991b62b22446d9f9f89a82f0db09412c36d46b412ed686d8b38921b69632706d8abe941b6898a606d8ffe901b62c0e7fad8f0397eb62a0e6fad85d593eb63f5677ad853595eb6103667ad8f4d91eb610b67bad8fed96eb611766bad847d92eb6130e73ad85cd94eb62ef663ad8bf190eb62e9a7dad8516976b669826dad8504936b62b0a75adb7ea956b63f3a65ad9be0916b6478279ad92e0966b63f2a69ad8674926b683d271ad8f6282462a35b080130d6c5d74835b363112ff5fab610025ead8b389bab6170a4ead84969dab6124a56ad8a9299ab6164a46ad86139eab62c9e5aad8ad79aab63ade4aad8f009cab6120252ada69698ab616aa42ad8abe9f2b63ffa5cad8b039b2b62a0e4cad85d59d2b614d654ad840d992b610b644ad845d9e2b6130e58ad85239a2b62ef648ad8bf19c2b6112650ad8ba6982b6905a40ad9a609fcb643525f2d85049bcb63d1e4f2d84c49dcb62b0a572dba3899cb6dfaa472d84779ecb62f3a5b2d8fce9acb613724b2d841a9ccb64b82532d840898cb63bee432d842c9f4b614ee5d2d85549b4b67a222310a696c29c4ea5b1fff2a96c22bcca5b0a352296c2854f25b0c8b2c96c2a2cd25b168b2496c334ce25b16d32896c274cc25b17b32096c24ccfc5b164b2f16c22ccdc5b31c32716dbf24ec5b682d05c2558b61002662d85c2918b6125a7a2da5a6968b63c4a6a2d8492928b62a4a722d8592948b6184e622d8b6b908b62c9e7c2d8ad7970b63ade6c2d8f00930b61202742da26a950b6898a642d8bf1910b61126782da416960b6b39a682d862c829da905b0b853816c7e8ca05b09493016c5524805b1d493fe6c2d14bf9b1e4537e6cc70c9f9b2c013be6c7eccaf9b0c7333e6c334c8f9b160d3de6c7fd4b79b16d335e6c5f4c979b0c8b39e6c54aca79b08ef31e6c7abc879b0aaf3ee6c7accbb9b094b36e6c332c9b9b16ab3ae6c2854ab9b1f6332e6c81048b9b08833ce6deb14186159cd85389a7363ffe49cda1669c736115e51cd851a98736155e41cd850a9fb3619165ecd85459bb362d164ecd86699db362da656cd84e999b362f6646cd84999eb362c965acd84599ab362f224acd97599cb3613c252cd8f0498b363a1215b4a166c2df4f99b174d2e66d60d4d99b1ffd2666dd754e99b1d932a66c581cc99b1e072266c541cf19b0bab2c66c7eacd19b0a6b2466c2c6ce19b169b2866c296cc19b1d5b2066c7f6cfe9b08bb2fa6c23ecde9b170727a6c27ecee9b177b2ba6cdf04ce9b176d23a6c28b4f69b0b952da6c5e54d69b160d310652d361802734db12694d363e4a634d845290d363c9e7d4d85d7975362ede6d4db0a6912929a9b17b33aa6c21ccaa9b0c7332a6c334c8a9b09d33ca6c5f4cb29b152b34a6c7b2c929b16ab38a6c9c144b95514d908a82bc2c29b7a4d20a6d7934195d7e4dbb26833babc9b160d3726c33bc9c9b664d3b26df584ac9b1ff504d759936170a464d862c859daf49b0b7d2d26c5d34d49b1ffd2526c7754e49b16072926c2eac1175624d8538909363f467c4dbb869713616f26c4d8be39313611ae744d8b17951362cc6644da26a91136898a784d8bf196136ff1a50a8b426c2ef4909b177d3826c27dca09b15113026c2e44809b6661054c5fe36170a5f8d84119be36ef1a4f8d8bdc821daef1b0b852bc6d1e34cf1b0c59043b51e363d7a7b8d840196e362c0e6b8d8f0392e362a0e738d85d594e363f56638d853590e3616367d8d8b4d9763614b66d8d8ead936363fb6758d8f1d956361176658d847d916362e0e798d84fd966362ef6698d8bb6926363eda718d8ffa94636159e618da34690636851a7e8d8abf97a3612fe) (ReplayFast.packedGroup 6 0x43039c809f40e123e5d0385989b40e5b9a4d038aa69d40e18d6550385f58aa42ca0708012281de80cf20708812c81c2d042b69690384009240ef806710385b49440e2ed2610384d49040ee4067e0386699780e19666e0385259380ef406760384da9580e2b6a66038f419180e16820cd0bd01c2004b407092d3501c5d04940709ed123c5c80e125a520384699880e15964203a4ae826b2f807092d2e01c5dccd8071f732601c334ce80716d32a01c2b2cc807164b2201c26b4f0070a832c01c5a94136968038a8e9200eaffa70038a799400e3ba660038b959000e9ffa7ffd8ea197ff6b6fa6ffd8f41989729ffb1d8f3bfec31e4e5f957fd840099ff6125a47fd85b49eff62ed25bfd8f549aff63e3a4bfd844e9cff63b5253fd8ffb98ff62cb243fdbb7e9f7f619a65dfd86459b7f693fa4dfd8ffa9d7f614be55fd8f0a997f618ea45fd8ba09e7f6129659fd84409a7f62da60ad2a4fecac04e3fb3f8128fed3b94c3fb176d20fec77b4fdfb17fd2f7ec2454ddfb0a35277ec7df4123d76fd840095bf6580266fd85a091bf62e827afd8ada96bf62c966afd8b6992bf615161e14b97ec2004a5fb1773317ec7dcc85fb0cd33e7ec5b4cb9fb16b3367ec792c99fb164b3a7eda3f4a9fb0a5f327ec550c89fb16753c7ec31d4b1fb1e2106185a3f6180248fd8ffa9c3f6166250fd96e6983f618d640fd84359fdf617d65f7d8bd89bdf610e24f7d8aa89ddf61982577d8ada99df63c82477d8fe09edf63d4a2c00adbec2e14d6fb1d4325bec56a4e6fb0b6929bec5dccc6fb14f321bec334cfafb1dd32ebec202cdafb1e0b26bec5caceafb09592abec748ccafb0c45049c515f6170a797d8496965f63a92697da25e925f61506717d8f41945f6b57a617d84d6905f66d0a7e7db53e979f62b526e7d85b4939f62ee6767d8a79959f619a6667d8ee9919f669c27a7d8ed9969f63aa20ab0b53ec200494fb79bd393ec334ca4fb16b3313ec792c84fb73bd3e3eda1f4b8fb0b69363ec5da498fb1da93a3ecb004a8fb0a31323ec754488fb17413c3ec32c4b0fb65090ada5a1f61002487d8a799c1f639e6507d8ee9981f62fa6407d8ed99fef613165fbd86589bef615624fbd85189def63d6a57bd8f1087852cf7b4ee523deca104f77b1cfb2ddecfe04d77b0c6b25dec286cf50973bd849694ef62a8663bd8b3a90ef617a27dbd863a976f658026dbd844e936f63aa275bd85b4956f6156265bd8a79916f63ba61db2bcdec2004b37b092d34dec26cc937b177338dec32c4a37b0ab130dec2da4837b1d513f5ec7c74bd7b089d375ec76a49d7b08813b5ec2b4cad7b16d3335ec7acc8d7b094b3d5ec31d414615abd84009aaf615964abd8ae59caf619a652bd8be998af6136642bd8bb99f2f617a65cbd86589b2f615624cbd8ea89d2f6110254bd8b10992f657060b68a25ec5d74f17b553d2c5ec763cd17b60bd245ec750ce17b15a9285ededd4c4b960bdb0ae902f6c4ba7f3db39e97cf619a66f3d84d993cf62ee6773d865895cf63c720b68b39ec24b48e7b08d33d9ec2b2cb67b09ad359ed2574967b1f73399ec53cca67b16d3319ec774c867b164b3e9ec76ccba7b1db5369ec32c49a7b1d513a9ec77445801553d851c994f6f47a453daa6e9e4f62ed2593d8bb99a4f63ee6493d8a799c4f619a6513d8b69984f63ba6413d8f159f8f62c965e3d8ed99b8f62e564e3d8eda9d8f61962563db12e998f63aa2463daf7485d0af47b092d2d1ec5474d47b4c3d251ec334ce47b1e4b291edb0f4c47b1543211ec31d4f87b625d2e1ec2274f6e96c3dbc1e8297a987b092d3a1ec5dcca87b152b321ec2da4887b1f1d312e5e0f61002583d85c29a0f6125a483d8b599c0f63be6503db96e980f6c4ba403d85919ff7614865fdd8f8e9bf763a3a4fdd86229df7616d257dd8fb999f7611e647dd8a799ef762da65bdd84e99af763ba64bdd8b259cf76116653dd8ed998f76136a43dd86589f776154a5ddd85189b77610424ddd85f29d7767a1255dd8ac8997762d3245dd848f9e77619c259dd8ffb9a7762a9a49dd8fbe9c7762cb251dd86429877695ba41dd9f959fb763bda5edd8bfe9bb762c0e4edd8f039db76175656dd8fd599b76702246dd8b9d9eb76108e5add84c69ab76cdc23e20a56ed2e749dc972dd8b9594b763e5662dd8ee990b762fa67cdd8a799737617666cdd85b493376196274dd8ed4828c2a9bb092d326eded7489bb5f5d3c6ec26b4b1bb09ed346ec26d491bb0a4b386ec592ca1bb0cd3306ec5b4c81bb1e2b3faec74ac8eb95f5d85659bd762d964f5d86699dd762da6575d8a9599d761256475d8ba198972f6bb092d2daedf574d6bb09ad25aec2b2ce6bb6ee929aec334cc6bb1d5121aec26cc15617d5d84969757613da6d5d849493576136a755d8525955762c96655d8669915762da6795d9600965762b66695d85e8832c292bb5a5d04005c576125a515d8476914a2c2bb080120aec24b4fcbb152b2f2ec5cacdcbb0cd3272ec774cecbb08d32b2ec2b2cccbb14f3232ec26b4f4bb36852d2ec2da4d4bb1769252ec26a4c881725d8f4194976b8ba625d8491909762a467c5d95428da12b8bb092d362ec54ac98bb172b3a2ec334ca8bb1dd3322ec2b2c88bb14f33c2ec26b4b0bb3685368a5a17610f23af6a42ec59c4e0bb0879282ec2014c0bb1625202ec2464ff3b0a8539f257e7614d66f9d84ed858929f3b17333bcec22ccaf3b0cd333cec274c8f3b08ab3dcec2cacdb895b9d947c9ae7619a608aaa5ced4a54e73b49d529ced58b4c73b0a6d21cec59b4fb3b151d2ecec56b4db3b566926cedfab4eb3b686d2acec29c4cb3b167122cec7e8cf33b6f1d2ccec75e4d33b177924cec5f1ce33b162f28cec25c4c33b174f20cec28d4fd3b5f1d2f4ec21dcdd3b429d274ec581ced3b15072b4ec2eaccd3b0a6b234ec206cf53b09872d4ec5decd53b17e3254ec5834e53b1d2f294ed82a4c53b1f933fb650a76170a7c9d8ffe9727669666c9d85de9327613ee749d8a88952761532649d8ef99127617e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1765064a5984e180246138b389e84e2f265a138bf19a84e157a4a1384019c84e2c0e52138f039884e120e421385d59f04e3f565c1386359b04e3b564c13840d9d04e3c765413847d9904e2a3644138b9d9e04e2c76581385049a04e2eda481385c69c04e842a501385d29804e964640138f209ff8e3b2a5fe38f6a9bf8e10c20c94a7f1def8cefc715792bf1c7b3ccfc717cf39f151f8e2a220a98bdf1d4f8cb7c7092f35f1c7f7c97c70cbf39f1c2f94ee4553e38b3898f8e170a43e385f29f78ecac65de384b69b78e147a4de38b1e9d78e3c7a55e38af19978e3bc645e385379e78e2dbe59e38ed69a78e10da49e39bea9c78ece4651e38b039878e3c0e41e38a839fb8e17565ee38fd59bb8e14d64ee3840d9db8e3fb656e3845d99b8e2a3646e385ed9eb8e2e765ae384ed9ab8e2ef64ae3b4719cb8e2c4a52e3a9fc98b8e9ac642e38ffa9f38e14125ce38aaf9b38ec9c64ce38b8f9d38efac254e3862c853dac9c71f4d2271c7754f1c71fd52c71c5c442bc968e38b389238e3e8a70e3bdb19438e2abe60e3bfb19038ea6c60a08bfb1c59c4bec70b8537b1c7a149ec70a493bb1c583caec7436333b1c21648ec77d610b8f5ed8e2ce25b638ffa9ad8ea6c64b638b169cd8e14920a08a9b1c5634c6c74215136050d8e2ce27d639a609758e3faa6d638424828229ac716713ab1c5634aac70c890aaa5958e2ce24563ba319e58e3ef25963847c9a58e19ae496384a79c58e2a9e516384e79858ebcc64e62a0b1c2b6cfcc7775904ed5798e170a6e63862c831da9cc70cc93b31c5894acc70adb3331c276c8cc70bab3d31c29acb4c708fb3531c541c94c708033931c7ff4a4c708bd3131c5db484c70ccf3e31c5474b8c7157d3631c77d498c750e10fa75d18e2ce25463bb919918e3e1a446384469e18e3c6e58638bd79a18ee0c648639a3a87f32e0c70b852831d018cc0c70c590bbb5018e2ce27fa38b7a97e8e973a6fa3848693e8e3e1a77a3844695e8e191a67a38ed791e8e3be27ba38ffa96e8e2cbe6ba3beb092e8ead46151eb9d1c5d74a7472aa331d1ce68c874709d33ed1c22ccbb4715f336d1c5fcc9b470b0b3ad1c2aacab4728f932d1c29c48b470b853cd1c7e8cb34738b334d1c748c93470b2338d1cbbe4a347178530d1c5c1483471f053f51c2bc4bd4739613751c7d8c9d471ee13b51c2c649e0156a3860099a8e3d7a46a39b3a9ea8e2c0e5aa38f039aa8e2a0e4aa385d59ca8e3f5652a3853598a8e3b5642a386759f28e3d365ca3845d9b28e11f64ca385cd9d28e2e7654a38bbd9928e2aaa44a38b2a9e28e145a58a385f09a28e2b8a48a38f209c28ede4650a386749828e684240a38b0c9fc8e2afa5f238f0e85db2de471f7d2791c7c443fa97723a56e95c8e2dea4ee4b391c578c8e471de33d91cdf54b6477a853591cda1c2c0d4b23845e9cc8e174a2e58a991cd9d4c64716052191d7e742a0d7d239b3a9748e2ce26d238b039348e2a0e752385d59548e14d66523840d9148e13b679238bbd9648e2c5a69238f169248e2b1a712385049448e14926123bbdc858928247082522625f88e3b2a1654af11c58743e256e2385029388e131a3aa8bb11c79649dc956239cb29988e3c82462384309e88e11ca5a238b4a9a88e174a176ca511d088ce4470a0d2911d3b94c4470bc515715088e630a7c238b7a9708e3cb24b9cb611c5b842bd14c23a7729d08e141a4adcaa11c2e14c847092d2211ddf0cf04776432c11ca3e4d0470a532411c22ace0470aab2811c9bbcc0470cd32011c274cff8717692fe1c292cdf871ecb27e1d0904136977c3840095f0e170a67c3849691f0e3f467bc3854196f0e3d066bc3844192f0e135a73c3856594f0e3d9663c38ae590f0e19a67dc384e99770e2fa66dc38b999370e12e675c38bb99570e3a1665c385259170e2a5679c384399670e155669c385e99270e16d271c38bb49470e638661c3947c9070e3ec67ec3b28197b0e3a466ec38b4993b0e140276c3861095b0e2e8a66c38e9491b0e3dd21590bd61c2004b5870a713561c2e149587092d3961c7e8ca5870bff3161c5ffc85871fff3e61c2434b987150d3661c743499870b0d3a61c5c34a98708a73261c2a9c89870c973c61c58dcb18709cf3461c2ebc918708df3861c2b7ca18716df3061c577c81870bdf3fa1c5f7cbe87157137a1c2dc49e871e633ba1c27bcae871f5333a1c74d48e87457d3da1c3324b6872b8335a1da00c96876c4339a1da40ca6870b4531a1dd90c86870a833ea1c26b4ba870acb36a1c5b2c9a8715cb3aa1c334caa8716d332a1c5f4c8a8717733ca1c292cb287152b34a1c252c9287092b38a1c2f4ca2870b6930a1c5da482871d233f21d940cbc8717433721c58849c870921053a5d90e125a564385919990e2a5646438e959e90e2e565a4386699a90e2da64a438ee99c90e159652438b259890e29e6424384d69f10e136a5c4384f685da2d8870b852621c24b4e88768032a21da40cc8871d8f2221c31e4f08743832c21c5dccd0871f732421c53cce0870cd32821c5b4cc0871dd32021c202cff070acb2fc1c2accdf07160b27c1c592cef07172b2bc1c5564cf0709ad23c1c2a0cf70709b52dc1c76d4d7070b2325c1c27b4e70715a529c1c3344c7070a45046c50e0e10027d8384969760e16d26d838bb49360ead06758386699560e11a665838eb99160e3c96798385659660e3c56698384d69260eb882718385419460e13da618384349060e136a7e838b1097a0e12426e838b2593a0e14ea76838b699fd72ad0708013341c7ffc8d071e333d41c5cccb5070cb33541c292c950774833941c26d4a5071db53141c5d0485077a033e41c3344b9070c213641c20a4990709e10ac85d20e1002548384969920e17fe448385419e20e3d06588384d69a20e2d9648838ae59c20e2da650838be99820e2f16408384a59fc0e14565f0385e99bc0eca064f038fe09dc0e140257038b5499c0e2c42470384909ec0e18425b0386689ac0e14fa4b03853a9cc0e172253038b6a98c0e14be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f23260a5002e2ce27ff38fa497fce16920a08b7f9c7b149fe715c52b625dfce8d820b68abf9d59a4cfe75d733df951fce3d7a35fcbdf9c59c4b7e717ff35f9d3a6497e71d1f39f9c55f4a7e71ffd31f9c581c87e71e073ef9c241cbbe70bab36f9c7eac9be70c6b3af9c206cabe71e9b32f9c216c8be708bb3cf9c261cb3e70b9b34f9c741c93e70a8738f9c5f8ca3e7089330f9c7af483e74cf33f79d3bccbde757733779c7d14c9654ef385c29dbce2ffe56f3859f99bce2f7246f38bae9ebce4dde5af38bb49abce3f924af3a1799cbce2a0a52f38fa298bce158a7972a179c59c4f9e765112e79c2824d9e71f492991533ce2ce274f38bff953ce2d7264f38f62913ce18f278f384bc963ce171e68f3859f923ce2eba70f3a419943ce4dde60f38607903ce46227f738bb497dce19526f738fe493dce4b827773b9f285462aee7167133b9c7d0c8ee715a33db9d2a54b6e70c4335b9c5b3496e70a0939b9c3014a6e71f490b1258dce3f4208c6a1b9c7e8411ed7d7385d5855aabae70adb36b9c276c9ae70bab3ab9c29acaae7098732b9c541c6d5145738b7a93a62f2e70b852cb9c5ffcd2e7080324b9c581ce2e71e0728b9c2eacc2e71fab20b9c206cfce709872f39c546cdce70bdb2739c5cecece70be52b39dc964cce717ff2339c7ddcf4e716712d39c2e14d4e717ff2539c5ee4e4e7175d2939da1ccc4e70a092139d11ccf8e717e32e39dba14d8e708932639c2614e8e70b8f2a39c303cc8e745612419511ce171a7873bb19961ce2fc22ca0b439c29c490e70b853839c7e8ca0e717ff3039c262480e70a853fd9c7a14bf67158537d9c2e3c9f670c0f3bd9c5f8caf670aa933d9c7f8c8f6723113dd9c5dccb76708f335d9c334c976709d339d9c5ecca76708ab31d9c2c2c876731c33ed9c2bc4bb6728f936d9c7d8c9b6717453ad9c250cab671ef91661596cef48a1e88a2d9d1354f36749052cd9d6dd4d36745d324d9c200ce367160728d9c781cc3670bab20d9c7eacfd671dab2f59c206cdd671e9b2759c5aeced671dbb2b59c23eccd6717072359c546cf5670b9b2d59c5cecd56708472559c5db4e5671f6d2959db74cc5675b332159c2e94f9674cb32e59d52ccd96778b30bf1532ce2ffe74b3ae298797aa96716713259c2614896715851efe5e2ce2ce258b384719a2cea16648b385049c2ce171a2f40a859c3004c16716712059c2a14fe671e852f99c2924de6717892799c2f0cee670ce92b99c2464ce670be12399c7904f6671f653e1956cce18026b338b3892cce170a73338bff94cce87a66333bde990cceefa67d33ae19974ce11c66d338fbb934ce2f7275338bae954ceac6665338f20914ceec6679338504964ce150a69338f42924ce171e71338607944ce15526133a419904ce46227e338529978ce12866e338a79938ce7b121d22bb19c2e34842956338b38998ce15ca4633a5199e8ce14125a3385c69a8ce4cba1f12a519c59c4e4670a852919c2924c46717892119c2f0cf8671f35057a570ce170a6c338bff930ce2fc67433b742950ce1126643384c2910ce171e78338607960ce137268338fbb920ce2eba70338554940ce462260338bb9900ce29e67fd3937797f4e19a66fd38ee993f4e3a864d52bbe9c5ffc8ac157d3863899f4e2f6247d3859087902f7a7092d2de9c5ffcd7a71d1f25e9db984e7a709ad29e9c9c14c7a74561271c50f4e2ffe7dd38f2f9774e2bea75d2b6e9c2e149ba717ff392c5d74e2ffe55d3a8e99974efac21d1ea2e9c22f4f3a70abd2ce9c5db4d3a717e324e9c23ece3a7179320da5474e170a61d38bff9074e10067ed38b0397b4e3c0e6ed385d593b4e3f5676d38ed595b4e103666d38f4d91b4e11767ad38f3d96b4e11f66ad38a8d92b4e173672d38b9d94b4e108e62d38bb690b4ee0a67cd38b389734e2ffe6cd3a2a99334e3eee74d38bae9534e8ea664d385049134ed1a678d38bf19634e130a2dfcb469c300491a716713869c238ca1a70b8d3069c7b3481a742153fa9c7c4cbea71e4137a9c28749ea722213ba9c7834aea71d5533a9c5c2418e147538bff9ed4e150a5b538f429ad4e171e4b5386079cd4e16865353855498d4e462243538bb99f54e29e65d5386699b54e3ba64d5384559d54e2e56379eaaa9c2924caa70849041a5154e2ce279538bff9654e177a69538bc99254e3efa71538bf19454e181e615386749054edca67e5385049794e171a317eb729c5ffc9ca70a853b29c2e3caca70b433329c7ddc8ca70aa93d29c5d74b4a723113529dc62494a717733929dce8ca4a70cd33129c2bcc84a71df33e29c7da411315c53b4299b14ef1264c53a8299d14e2b0a54538b7a9914e2fc64453855e9e14e6786585390118200ad0a70b852429c5ffce0a717b90fbb5414e180260538b389014e2ffe7f93bc4997e4e150a6f938f4293e4e14927793842495e4e2b0a679385c791e4e181e7b938bf196e4e16866b93855e92e4e100673938b0394e4e3c0e639385d590e4e3f567d938ed59764e3d366d938f1d9364e11767593847d9564e173665938b9d9164e13f6799384239664e19d269938bb69264e174a7193bd499464ead2661938b2a9064e12aa7e9385ea97a4e12266e938bb293a4e123a769384e087902ad2709193349c58648d271f952f115ea4e2ffe5a938eca9aa4e3a3e4a938b2a9ca4e12aa52938a8898a4e1226429386709f24e2b3e5c93848e9b24e2e524c938fbb9d24e2e1e549394919924e3d064493a7ce85642f12716712c49d984cd1271ffd2449c581ce1271e072849c241cc1270bab2049c7eacfe270c6b2f89c76acde27081b2789c7a6cee271e3b2b89c22ecce271e7b2389c23ecf627151b2d89c2e6cd627173b2589c58ece6270a092989c5db4c62708bd2189c2e94fa2771132e89c2614da271f932689c33a4ea2759132a89dd84cca271d952289c5954f2270a8904aa5644e180269138f209244e3bc20918b889c3004a22717e33089c7b3482270b8d3f09c5954bc2742153709c76549c271e413b09c8884ac27) (ReplayFast.packedGroup 6 0x99b10555b7ae2c0e4deb92558781aebd70b852af5c7e8ccbd70a5d22f5c55a4f3d744d52cf5c2264d3d717e324f5c7c14864171eb8bb4947ae3eda61eb8bb9907ae6e0a09acbf75c5d442b3d5eeb84009bbae14e24eeb85c29dbae125a56eb8fd199bae2ffe46eb8a8e9ebae2b5a5aebb1e59abae14ba4aeb84ce9cbae3eba52eb8f4e98bae153a42eb859f9f3ae99925ceb8e8f9b3ae98d64ceb98e19d3aef8d654eb9cd1993ae573e44ebbd659e3ae13a658eb8f399a3ae2de648eb8af99c3ae161650eb8555983ae11d240eb947c9fdae3a465f6b85919bdae92d64f6b8bb49ddae2ee6576b8e7999dae4dde476b86699edae2fa65b6b85499adae2d264b6b84699cdae1596536b84c598dae2e8a436b84d69f5ae2bf25d6b85769b5ae2dda4d6b85789d5ae2bd2556bb611995ae3c2a456b8a8a9e5ae1322596b84409a5ae3c421d88a4b5c2004e2d7092d28b5c7ffcc2d70a2920b5c30a4fcd709ad2f35c2b2cdcd715cb2735c334cecd717d32b35c5dccccd7170b2335c322cf4d70bd32d35c2da4d4d708812535c2484e4d71e152935c7694c4d70cb52135c5ad4a8457c6b8f2c971ae3d7a6c6bb795961aa98d7092d3a35c21cca8d736c33235d353488d709d33c35c7bb47245586b86009a1ae2ce2486b8bff9c1aedd56506b8629981ae3b8a406b8aa99feae3ca65fab8bf19beae130e4fab8ac39deae3b0e57ab85c399eae2f0e47ab85d59eeae3f565bab86359aeae14d64bab8f359ceae3b3653ab865d98eae10d643ab8acd9f6ae3c365dab86749b6ae12324dab8b0c9d6ae8fe655ab85f0996ae3f9245ab85049e6ae3c8259ab8bb49a6ae2e2249ab8a799c6ae4dde51ab841a986ae3ba641ab85669faae2e565eab96038797add5717fd2755c581ced571e072b55c2eaccd571fab2355c76acf557081b2d55c7a6cd557085b2555c22ece55709872955c2e6cc5570ce92155dd2acf95717692e55c7f24d95716192655c7d14a12174ab85c2952ae2ffe64ab8bb9912ae29e678ab9377962ae19a668ab8ee9922ae14a670ab8565942ae115660ab8b95902ae3a467f2b859197caebe8a159eb795c29c49e5716713b95c2e14ae57092d3395c7e8c8e57622b3d95c5ff4b65716073595c781c96570bab3995c7eaca657081b3195c216c86570b9b3e95c9704ba570a093695c58249a5716053a95c5f84aa5715193295c7f248a5717693c95cdb0cb25717733495c7dcc925708f33895c53cca25726ef3095c2bc482570cd33f15c5b4cbc5709d33715c774c9c5708633b15c294cac5708853315c2b2c8c5708ab3d15c542cb4570b0b3515c5cac945717453915c26b4a4575a990ffc588ae1802422b8b389f0ae2ffe5c2b86299b0ae2d8a4c2b8ee29d0ae2aa6542b8f29990ae2fc6442b84c39e0ae2b0e582b8ec39a0ae2f0e482b85d59c0ae3f56502b8635980ae3cd6402b8ecd9ff2e18b65fcb84359bf2e3c364fcb92e09df2e2f3257cb850499f2e3e2247cb8bf09ef2e3c825bcb8a8c9af2e16524bcb8b879cf2e2b3e53cbae2e97312c7976acb3ee550f2edfe67e4abee5c7964bb971ebd36e5c2ff49b9716073ae5c2eacab97098732e5ddb2c8b9715533ce5c794c2fc559cb84969a72e2f6649cb84399c72e19a651cb84e99872e2ee641cb86459fb2e3d965ecb84d69bb2e8d824ecbb4a485da2ed976ff3366555b2e2ce266cb9be091b2e189217d4bd65dce8cb597232318e15ab2e2ffe4acb8abe9cb2e3a3e52cbbaa598b2edcc246c0a165c21acf997163b19e55732e1686725cb665c5ffc9997698b3a65d4e2ca9977e4b3265c2cfc8997175d3c65dd52cb1971ffd3465c581c91971e073865c541ca1970bab3065c7eac81970a6b3fa5c206cbe97085b37a5c2e6c9e9709db3ba5d6d2cae971d1f33a5c7af48e9717ff3da5d1584d6155b4b84969ad2e2ffe4b4bb7309cd2e146a534b84d698d2ec7c2434b8f149f52e80165d4b8f5e9b52e2e1e4d4b8b3c9d42aea9717ff2aa5c55f4ca971d7d22a5c747cf2970c0f2ca5db984d2970a3524a5c5444e29773c128a5c274cc29708b320a5c21cce4c97e4b84bc9792e2ffe6e4bbde29392ebf8a764b855e9592e1006664b8b039192e3c0e7a4b84839692e2a0e6a4b85d59292e3f56724b86359492e14d6624b8ed59092e10367c4b846d9712e11766c4b8f3d9312e2a36744b8b9d9512e150e644b9bc69112e13b6784b85d19612e2f3a684b85619212e2d86704b8f2f9412e2b3e604b8f7a9012e8c927f8b8e8f97e2e80166f8b860093e2e2ce2778b8b1295e2ee716678b850491e2e3d9a7b8b8ec296e2eec666b8b841a92e2e3e221e40b9c5d554c2ce1538b85c298e2e2ffe438b8b5c9f62e2f725d8b8f5c9b62e2b724d8b859f9d62e171e558b8b879962ebf8a458bb8509e62e157a598bac2982a1ad3170b8524c5c5ffce31716f528c5d5fccc31708e320c5c2af4fd1708032f45c581cdd171e072745c241ced1715072b45c2eaccd171fab2345c31acf5170a6b2d45c76acd517081b2545c7a6ce517085b2945c236cc51708bb2145c57ecf917151b2e45c2e6cd917173b2645c211ce9170a872a45c276cc9177f0b2245c5ae4f11717b92c45c7ae4d11715b92445c2cfce1170b8f2845c5c3cc11716c32045c760c2b457f0b8bff97c2eca166f0b859f93c2e2eba770ba66495c2e3a3e670b8abe9ac2a8e1726ef3d85c3174b6170ca905b45ac2e2ffe4b0ba0059cc2eea16530b863c98c2e171e430bb0ae9f42e99e65d0b85c29b42e14a64d0b84a18748aea1716252a85c5414f2e5650b86009142e2ce2790b8bff9642e9d32690b84bc9242e3a3e710b8abe9442e8016610b8b129042e88167e0b84c49782e3d0a6e0b85429382e1492760b84249582e181e660b86749182e171e7a0b841a9682e15526a0b8b729282e3c82720b84a09482e9816620b8eb49082e2ee67c0bba059702e19a66c0b8bd98c70a98171fc90b0c5d02e1002540b8bb99902e87aa3d10a205c3004f01716712c05c2824d0170b8d2405dd8cce0171f132805c7904c017)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41fb8bb99fbee29e65efb86699bbee3ba64efb84559dbee2e5656fb8e9199bee164646fb8b219ebee2e065afb8fb19abee123a4afb86419cbee2e52170ea97dc2474c5f70b830b8750bee117a7cfb855e973ee2eda6cfba8da85f8a99f70ac522d95d3ee130e54fb8ec3993ee175644fb86359e3ee2c0e58fb8e7d9a3ee50820bfca47dc2ce412d170fb8bff943ee17ca60fb8574903ee3cb27f7b8f5e97deefab66f7b98e193dee86b6777ba99d95deed4f6677baabd91dee15967b7bb73096dee19a66b7b8e8f92dee2ee6737b85be94dee3efa637b8bb490deef7367d7b852e975ee89aa6d7b9b3a935ee2fc6757b8f029b7aaaaf7092d32bdc5ffc8af709ad3cbdd1b04b2f71f6d34bdc5da492f7176d38bdc5dcca2f708f330bdc73ec82f70cd33f3dc274cbcf70c6b373dc234c9cf71d873b3ddd484acf71d1f333dc2df48cf71f7d3d3dc5f8cb4f71e0539f55a9ee10024a7b85389c9ee2ce2527b8496989ee2ffe427bacdd9f1ee135a5c7ba3609b1ee3eda4c7b8bb49d1ee2eda547b8bb9991ee3ee6447b84799e1ee11f6587b8e7d9a1ee19a6487b8b699c1ee13a6507b85d5981ee18d6407b84699feee3fa65fbb84599beee3b364fbb850d9deee133657bb8ec399eeeea4247bb8e8f9eeee16fa5bbb8fbe9aeee2fc64bbb86079ceee19d253bb8f0298eee8fe643bb848c9f6ee14125dbb86709b6ee13124dbb8ac89d6ee15e255bb8508996ee110245bb84d29e6eefdd61f40acddc2004d3770c0124ddc59c4e37717ff28ddc2b2cc37715cb20dddb984fd770cd32f5dc5f4cdd771d1f275dc5dcced770bd32b5dc2df4cd771f7d235dc5da4f5771d692d5dc303cd5770a5d255dc5d74e5770ca9295dc5aa4c5770aa9215dc2cfcf97708812e5dc2e3cd9770b53265dc2504e9770a792a5dc200cc97744d5225dc581cf1771e072c5dc5f8cd1770bab245dc7eace1771e05285dc76acc177081b205dc7a6cfe770a5b2f9dc756cde7708fb279dc2e6cee771e412b9dc33a4ce77176d239dd1fccf67717292d9dc2824d6771d59259dc5cc4e6770a850b9c54cee1802633b8b3890cee125a7d3b8bff974eed3b66d3b8b03934ee3c0e753b8483954eefdb6653b85d5914ee3f56793b8635964ee3b56693b840d924ee3d36713b842d944ee3fb6613b845d904ee11f67e3b84c3978ee3dd66e3b85cd938ee2e76763b8423958ee17d6663b8543918ee2eda7a3b8fb6968ee2e526a3b8ff6928ee2c3a723b8f94948ee3c3a623b84d6908ee3c827c3b8565970eedcc26c3b8669930ee3a3e743b8bb9950ee2ed2643b8eb4910ee2eba783b8654960ee167e683b85a9920eefbb6703b8607940ee19d2603b8554900ee171e7fdb853c97f6e2f466fdb8ad193f6e198677db8bf195f6e3c0a67db8f8991f6e8fe67bdb848c96f6e3f2a6bdb850492f6e13a273dbab6594f6e2e6263dba00590f6e3e421db0beedc59c4bbb71f1136edc97049bb717993aedc7664abb70a0932edc26148bb717e93cedc5f8cb3b70b8d0eaa5a76e125a49db8bfe9c76e17fa51db85a99876e14ba41dbb8f58fcaafdb708012f6dc29c4ddb71671276dc24b4edb717ff2b6dc581ccdb71e07236dc2eacf5b71fab2d6dc206cd5b708fb256dc2e6ce5b7176d296dd626cc5b71f6d216dc2824f9b709ad2e6dc2624d9b70acb266dc5b2ce9b709cb2a6dc572cc9b76e61226dc2bc4f1b70cd32c6dc5b4cd1b71dd3246dc5f4ce1b71d1f286dc5cccc1b71773206dc282cfeb70b332fadc302cdeb70bd327add2e6ceeb71d692badc7464ceb716a923adc2aa4f6b76deb2dadc2204d6b7155925adc2be4e6b7080529adc5c3cc6b70b510fac50d6e3f92495abeadc2004bab717b336adc21cc9ab759cb3aadc334caab709d332adc5dcc8ab71ecb3cadd1b04b2b738f134adc248416d1495b84969c56e9136515ba32d9856e135a415b8fb69f96e2eda5e5b847d9b96e17564e5b8b039d96e2ffa565b85fe9996e16a63f2aa32dc2004f4b716712d2dc5ffcd4b70acb252dc5b2ce4b71ecb292dc572cc4b76e61212dc334cf8b716d32e2dc274cd8b717d3262dc747ce8b717332a2dc5dccc8b70b33222dc2f4cf0b74b9b2c2dc7464d0b77b9b242dc5ff4e0b71607282ddb7acc0b70bab202dc2014ff3716052fcdc206cdf37170f27cdc2824ef3716292bcdc2624cf37088123cdc5aa446117b9b8ee296e6e2aa66b9b8f299286a973717ff39cdc303ca7374d9b31cdc2d4c87370b3f3ecdc5d74bb37231136cdc32a4de554d9b8b389d66e2ffa559b8b039966e3c0e459b85d59e66e3f56599b8ed59a66e1036499b858d9c66e10b6519b8fed9866e1176419b84c39fa6e148e5e9b85cd9ba6eb1364e9b85049da6e1312569b844899a6e3d0a469b92e09ea6e99365a9b8a8c9aa6e2b8a4a9b8f029ca6e2fc6529b8b6698a6e106a429b84299f26e2c925c9b94d09b26e2eea15e4a64dc3004e9370ce12a4dc2f84c9371591224dc7904f1371fc10e885626e2c0a689b8bf08546291370bbd384ddac6ca1370acb304dc5b2c81371ecb3f8dc334cbe3716d3378dc274c9e3717333b8dc742cae370bf3338dc21cc8e3716f33d8dc2aacb6371f69228d5ac6e125a4b1b8bff9cc6e135a531ba36098c6e3eda431b84f69f46ec8225d1b8bb69b46ee7d64d1b8fbe9d46e3a3e551bbc309946e146a1514a28dc5ffcf2370acb2c8dc5b2cd23715cb248ddb984e2370cd3288dc5b4cc23717d3208dc747cfc3717732f0dc322cdc37152b270dc222cec370bd32b0dc2df4cc371f7d230dc303cf437621b2d0dc7714d4371553250dc5f8ce4370987290dcc63c170d621b84009086e14e27c1b85c29706e3f466c1b8bff9306eebd6741b85b49506e2d52641bbd019106e1102781b8f0a9606e2a82681b8b149206e3aca701b8ac89406e2e1e601b8f089006e2e327feb840297fae15e26febb6f593fae100677ebb9f595fae626e67eb859f91fae51f27beb8e9196fae3c866beb8ba292fae17f21f62b9f5c23eca7d71cfb31f5c2eac87d70c6b3ef5c766cbbd7) (ReplayFast.packedGroup 6 0x6ce7afb39339ee14274e784439539e190e64e785d59139e3f5678e7a7b39639e13f668e78fb69239e170670e784d69439e2cca60e78b0a9039e154a7f678b9482472becf16f537b3d38e48ae54f6784969dd9e2ffe57678b5d99d9e3b764767847d9ed9e2eda5b678a8e9ad9e2d864b6784d69cd9e8ae65367b85098d9e150e436786359f59e120e5d67ad339b59e181e4d678a889d59e172255678b999959e1166456786699e59e13a6596784699a59e2e964967ab339c59ef82251678bff9859e3cbe416785fa9f99e16625e678b529b99e3e6a4e678b0a9d99e18ca1cf4ab33c2004cccf09152333c5454f4cf1e653e905699e2cb26a678ebe877f294cf50673933c7964a4cf36753133d219c84cf16073e33c54744cf15c6785389b19e17fe4c6785699d19e3da654678b699919e13a6446785f99e19e1456586784399a19e18fa514ca433c200ce0cf76cb36225419e2ce260678ad69019e17067fa78f2c97e9e10066fa7a0b193e9e89aa77a78b0395e9e3c0e67a7848391e9e17567ba78fd596e9e18d66ba7840d92e9e108e73a7854394e9e801663a78ad190e9e19867da78bf19769e140a6da78f899369e2c4a75a785c69569e150a0a08b2d3c20048b4f08d33cd3c77ccb34f2e8504405a69eb28e49a785c29c69e2ffe51a785f29869ee4b256a6a0d3c560c2fc57ea7846997a9e3da66ea7866993a9e13a676a78b9997042ad4f08b13353c25e48d4f5dc73d53c5474c54d5aa78b999aa9e19a64aa78ac59ca9e171652a7a56282352c54f08012153c29c4f94f17ff2e53c7ffcd94f1f772653c2574e94f42272a53d549cc94f0c352253c78d4f14f1d1f2c53db984d14f78612453d4994e14f16652853d38e4c14f09d32053c5854fe4f15332f93c22ccde4f08732793dd484ee4f2eb32b93c5e44ce4f08d32393c574cf64f1d412d93c334cd64f1dd32593c2784e64f09732993c5dccc64f0a0b2193c5c2cfa4f0c0b2e93c7824da4f15092693ddfccea4f50210bb45549e2ffe65278f2c9149e89aa7927baa39649e2eda6927845e9249e1006712784839449e18d6612785439049e2f467e2785d19789e2b066e27850e9389e2b3e76278bf19589e118666278f2f9189e3dea7a27a71c9689e830e1d1eb513c29c4944f0b853913c7e8ca44f0bff3113c7ffcd60d42278bff9f09e2dea5c2784069b09e9c724c278f2f9d09e3a3e542784b29909e3c6a44278f2c9e09e2ffe5827a26a9a09e6c7248278b039c09e17565027847d9809e2eda4027845e9ff1e830e5fc78f0e9bf1e930e4fc786459df1e2d1657c784c599f1e19a647c784e99ef1e2fa65bc78e999af1e15964bc784599cf1e39e653c7bbf998f1e3d5243c786079f71e3efa4d9aaee3c5ffcdb8f59c726e3c5bd4eb8f45732ae3c747ccb8f1e3522e3c7ddcf38f5eeb387d5671e14e269c784969271e2ffe71c78fbb9471efe8e61c7861a9071e3c6a7ec78e8f97b1edcc26ec7bc3093b1ea4ca76c784d695b1e8d8266c784e991b1e11667ac7843996b1eea426ac78bc892b1e172272c7846994b1e2ba662c7848890b1e19a67cc78ee99731e15e26cc78bb99331e149674c785a59531e189664c78f049131e3a1278c78bb49631ee2ba68c784f69231e2c2a70c78a8a9431e14ca60c78b9a9031e2f6a0bf4bfa3c7964be8f754737a3ddd1c9e8f15ad21e55dd1e2ffe5747b87d99d1e89aa47478bb69ed1e117a5b4784019ad1e120e4b4786359cd1e150e534785d198d1e2f4643478ac19f51e2b3e5d478bf19b51e3dea4d4784618797aea8f08fb2aa3d6094ca8f0bab22a3c2af4f28f160704015651e1002694785c29251e125a71478bff9451e3c92614784a49051e2a927e478aa29791e63866e478bd99391e10e6764786699591e13a666478bb99191e19167a478f699691e3d966a47a7c39291e135a72478fb69491e3eee6247bead9091e16ba7c47a4ae9711e16d26c478bb49311e71e274478b7a9511e171e6447ae209111e12427847a8e09611e13da6847b2089211e181e70478b879411e2c2a60478b2c9011e190a7f87861a97e1efc966f87a0b19a1729f0f17ff3bc3c5474af0f1f7733c3c20048f0f092d3dc3c5ffcb70f46c135c3ddfcc970f176939c3c56a4a70f1ea931c3c2274870f1da93ec3d4704bb0f0b8f36c3c303c9b0f23813ac3c7964ab0f170f32c3c32148b0f17413cc3da174b30f161534c3c30d482c549878bff9c61e154a51878f0a9861e12ba1f76a0c3d3a1cfd0f0b692f43d221cdd0f5c0b0bb953a1e180276878bff95a1e195266878ad491a1e3d527a8785c796a1e181e6a87864292a1e2cb272878fbe94a1e100662878b0390a1e3c0e7c8785d59721e3f566c878ed59321e10b6748785cd9521e2e7664878b3d9121e13f678878bcc9621e3e226887a6fd87902910f0b693843c5dcca10f1f733043c23cc810f1cf33f83c334cbe0f16d33783c274c9e0f17d33b83c234cae0f1d333383c582c8e0f08b33d83c262cb60f1e592a835ac1e18524b078b709cc1e2b2253078f0898c1e15e243078afc9f41e17d25d0784f49b41e3a7a4d0784099d41e16321744aa83d2414ca0f44d52283c200cf20f16072c83c781cd20f09072483c2eace20f1fab2883c31acc20f1dab2083c206cfc0f085b2f03c22ecdc0f17072703c2e6cec0f173b2b03c59eccc0f09fb2303c2a1cf40f08012d03c3004d40f17ff2503d37ece40f1e412903c7f04c40f08812103df7ecf80f7ffb2e03da01cd80f091d2603db7ace80f17032a03c2e0cc80f0af92203c567cf00f170f2c03c234415b168078bff9201e12f27007a2709401e101a60078acf9001e52621e5ebffdc3004bff71d1937fdc7df49ff74d9b3bfdc5874aff77ddb33fdc31a48ff716a13dfdc5c84b7f729a135fdd002c97f7097939fdc21c4a7f715a331fdc564c87f715750fe15f7ee2ffe5dfb8fe49b7ee2c5252faa6fdc7ca4ebf70be12afdc2474cbf7589b22fdc7554f3f715830bc6567ee2ee669fbadce947ea93f7170f38fdd002cd0b951fb8fd1987ee2ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbab27bbc7eaceeef08fb2bbbc2e6cceef176d23bbc5474f6ef76cb2dbbc30d4d6ef1e3525bbc747ce6ef6e6129bbdcf04c6ef7661278b50dde125a7d778bff975de2b5a6d778fb6935de117a7577b7db955de3a3e65778f1a915de3efa7977ba1b965de920a69778401925deab6e71778b03945de3c0e617785d5905de3f567e77840d979de10b66e7785cd939de13f67677b43b959de195266779188919de2ee67a778479969de19a66a7784e9929de3a6672778bd9949de159662778459909de63867c7784d6971de18026c77a6cd931de3c3a74778f94951deb3f664778f20911de2dea78778b50961de80160870b43bc300490ef1671383bc9704a0ef1799303bc282480ef1f113fdbd626cbf6f1f290f205bede10024fb784969dede3ffe57b7851a99ededcc247b7bc309eedee7825bb7b1f09aede135a4bb784e99cede2cca53b7a71c98ede10e643b78b0a9f6de3bea5db798e19b6de2e824db7ba909d6de86c21da4aadbc59c4cb6f17ff22dbc77f4f36f16072cdbc781cd36f090724dbc541ce36f0bab28dbc7eacc36f0c6b20dbc29acfd6f081b2f5bc5a6cdd6f085b275bc78eced6f09872b5bc291ccd6f0b9b235bc5cecf56f09fb2d5bc2dacd56f09db255bd6cdce56f50b7295bc30d4c56f1e35215bc747cf96f6e612e5bdcf04d96f63e1265bc274ce96f1fc92a5bc22ccc96f0873225bd626cf16f31c32c5bc2824d16f0b91245bc7a14e16f08110bcc542de180260b78b38902de3d227f37ba1b97cde2f326f378e9093cde14c27737856095cdeb1ea6737ac4d91cde3b2a7b3792e082822b66f0801359bc3004966f092d399bc5ffca66f1e91319bc32a4866f17213e9bc8c44ba6f0a61369bc25a49a6f17733a9bc23ccaa6f14f3329bc25048a6f0ac13c9bc5b04b26f400b349bc3214926f0cd3389bc274ca26f1dd3309bc2474826f16253f1bc234cbc6f17b3371bc2b2c9c6f08ab3b1bc22ccac6f172b331bc5c0c8c6f15133d1bc2204b46f31c3351bc26b4946f28f9391bc5f8ca46f3d09311bc788c846f1d1f3e1bc290cb86f1543361bc214c986f0ccd0f2f5d0de2a0a54378fa2933eac86f68370bb6510de1046783785a9960dec5326036b41bc7af4b4cd483784009c0de2f42503785d082202c06f1671201bc2e14ffaf17ff2febde79cdfaf0a5d27ebcc4dcefaf0add2bebc23eccfaf14fb23ebc73ecf7af1f772debc2eacd7af1fab25ebc31ace7af0c5929ebc226cc7af1d9b21ebc2b6cfbaf0b3b2eebc581cdbaf1f8726ebc316cebaf16472aebc286ccbaf099b22ebc54ecf3af1d872cebdb35cd3af1e4924ebc7914e3af31c328ebc5eccc3af087320ebc25e4fdaf0cd32f6bc274cddaf1773276bc7b4cedaf1ecb2b6bc2da4cdaf1769236bc7f24f5af51c12d6bd7104d5af170f256bc303ce5af1659296bc7af4c5af0805216bd626cf9af16252e6bc7a1414116cd784bc9335ef12e74d78f2c9535e125a64d78bff9135e972e78d78a969635ec6ae68d7861a9235e3c6a70d78b7e9435e3a3e60d7b7309035e2cca7f57a8f397d5e181e6f57864293d5ea92e7757a93295d5e13a66757845991d5eea427b5785c896d5e11a66b57840892d5e19a673578bcc94d5e2ee65b0ab1abc2e1486af1fa33eabc5ffcbaaf405736abd715c9aaf1d1f3aabdb79caaaf0c0f32abc7aa48aaf0b693cabc5dccb2af1f7334abc23cc92af0cd338abc5b4ca2af09d330abc5ecc82af0af33f2bc77ccbcaf08ab372bc27cc9caf1fcb3b2bc22ccacaf0b0b332bc7af48caf17fd3d2bc2ef4b4af0b7d352bc5f8c94af1fe3392bc7d8ca4af1f05312bd969c84af08993e2bda89c3ed15c5785aa9b15e146a4c57b7309d15ef0c254578b329915ee78244578eca9e15e2c2a585784e99a15e154a485784599c15e2f22505786709815e3d7a0954a02bc2e14ff2f17ff2fcbc56e4df2f170f27cbd002cef2f4d972bcbc747ccf2f0a3523cbc5994f72f51e72dcbc303cd72f0c852a4b52e5e170a73978bff94e5ed92e6397867490e5e9d2e7d978adc9765e2e1e6d97a0059ba5a9b2f16713acbd465cab2f0abd32cbc73f48b2f17e33ccbc330cb32f168534cbc214c932f162538cbc5b34a3e151978b389865e2ffa419785be9fa5e2fc65e978ec19769add2f1ebd242e53a5e180276978bff95a5e9e2e66978e8f91a5e3c6a7a978f5e96a5e2ffa6a9785be92a5e2fc672978f0294a5e123262978b0c90a5e13827c9784549725e8016485cb64bc5ffc992f0c853a4bdfc5ca92f0b85324bc5ffc892f15b924fd5e25e170a58978bff9a25e171e48978f5c9c25e8c2e50978f2c9825eea2e409786079fc5e9e2e5f178e8f9bc5e3c6a6de6a78bc24b4ee2f0a352b8bdb984ce2f73c1238bc26b4f62f09d32d8bc22ccd62f7521258bc5e44e62f08d3298bc3384c62f0cd3218bc7af4fa2f17732e8bc5da4da2f1fc9268bd90442a31751785c29545e2ffe65178e829145e1552791785b49645e2ee6691784799245e19a6711784e99445e11a6611785799045e3be67e17ba909785e3a3e6e178f1a9385e4582761785de9585e11326617857487da28c2f092d3d0bc5ffcb42f152d350bc56a4942f0b69390bc5dcca42f1f73310bc23cc842f0cd33e0bc5b4cb82f09d3360bc234c982f17b33a0bc2bcca82f1df3320bc782c882f09f33c0bc7f2cb02f08b3340bc2c2c902f7521380bc747ca02f1e35300bc7964802f17ff3ff3dbf9cbfcf6de706075bf9e170a4fe78e829df9eb7ce57e78fb499f9e3d7a47e7844c9ef9e177a17fcadf3c2004d7cf092d25f3da89ce7cf65a729f3c2204c7cf1d1d21f3c2844fbcf1d392ef3c5f4472c16de78fbe88b029bcf08013af3c2454abcf151532f3c28848bcf1d4104405e79e170a59e7b4d39a79e2d7249e78b229c79e3c8a7ee6a8f3c5444c3cf1fbd20f3d6a9c17217ee785c297b9e2ffe6ee78fbb93b9e177276e78f5c95b9e2b7266e785c791b9e2e1e7ae78f5e96b9e125a6ae78bff92b9e94ce72e7861a94b9e3c6a62e78e8f90b9edcc27ce7bc309739e8d82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x696f8bff925be1952716f8f54945bed0ee0c0eb0b7c5dcc82df14f33f37c334cbcdf1dd33737c2b2c9cdf08ab3b37c5cacacdf28f929a7599be442a0c00a337db74cf4df6aaf2d37c2974d4df17ff2537c7ddce4df426f2937d7bacc4df4e39387d509be125a7c6fb307971be2a5a4648b637c5ffc98df6baf3a37d7baca8df0b693237dc3ec88df0ca93c37c56a4b0df1ea93437c2e3c90df0c0f3837c7df4a0df0c853037c7af480df17fd3fd7c581cbf5f1e0737d7c2eac9f5f1fab3bd7c76acaf5f081b33d7c216c8f5f08fb3dd7c2e6cb75f68770bb65aebe2ee64baf8a799cebe19a653af8ee998ebe159643af84559f6be2e5655aeaed7c54ac555d6daf8f5e936be100a1518bad7c7af42a3155af947c99bb2cb5f1ebd2c4d516be19d247f2bcd7c29c4b35f0b8534d7c748c935f774f38d7c54aca35f1ef91250586be180241af8b389fabe10e25eaf86389babe2a624eaf8f1899abaed5f1d312b57c24c4cd5f1e412357c2b4414117aaf8fb196abe3e0609acb557dbd3c955f62993957c5ffca55f652f3157cc70c855f17b33e57c21ccb95f0cd33657c274c995f17733a57c7b4ca95f1ecb3257d74bc895f58af3c57cda143eed58afa5979a2be809e48afa2e59c2be130e50af85d5982be2c0e40af8bff9fcbe3eee5f2f8bff9bcbe6d864f2f85b49dcbeb882572f8f5e99cbe181e472f85fe9ecbe3efa5b2f8e8f9acbe146a5264a597c5ffce65f16792997c7ddcc65f170f2197cdb0cfa5f51c105b4574be2ffe6d2f861a934be3c6a752f8e8f954bea4ca1f76b297c5ffc8a5f7dcf3c97c7f14b25f08c53497dd8bc925f0c353897c78d4a25f7acf3097c747c825f6e613f17c59e4bc5f1f773717c5c3c9c5f673933075d8becd9e562f8bff998be8ac2462f8bff9e8be3eee5a2faf759a8be89aa4a2fb87d9c8be9c72522f8e8f988be6c72422f8b039f0be3c0e5c2fa07b9b0be17564c2f8fd59d0be117a542f8ed5990be1036442f842d9e0be1736582fa0179a0be4622482f86549c0be3d52502f8607980be3efa6876a017c5ffcff9f17732fe7c53ccdf9f0cd327e7c774cef9f0acb2be7c22accf9f172b23e7ca3e4f79f0b232de7c748cd79f1d4325e7d5d14e79f0b8f29e7c21e42e1d63cf860090f3eac4642cabee7d013cbb9f0c5336e7c77149b9f45cb3ae7c261cab9f1d8732e7c2e1c8b9f17873ce7c2eacb39f0c6b34e7c29ac939f1e6b38e7c766ca39f0b3b30e7c7bec839f16073f67c21acbd9f1cfb3767c566c9d9f1d3b3b67c786cad9f5acf3367c5ffc8d9f175d0fbb5eb3e2ffe434ead67c24b4d59f17ff2567ddf4ce59f44cf2967c30d4c59f1e352167c747cf99f6e612e67de184d99f50812667d38e4e99f15152a67c2c8cc99f16ed04d65133e2ffe78cf8fbb9633ebdd668cfafa79233e2eda70cf8e8f9433e117a60cf85fe9033e3efa7f4f86749753abe9f5c57278b5bd3e184a4f4f85e29013aee9f0b852ba7c5d14ce9f1d0b23a7c2c2cf69f0cd32da7c274cd69f0acb25a7c22ace69f0b2b29a7c2c8cc69f57450e9150d3e3c6a7d4faf308747aba9f080136a7c30049a9f0a713aa7c59c4aa9f092d32a7c5ffc8a9f504f3ca7c56b4b29f1f6d34a7c22f4929f0bfd38a7dee6ca29f47f330a7c2464829f1fc93f27c7874bc9f1f293727c5ca49c9f0a093b27c3384ac9f36c33327c5da48c9f59bb3d27c7904b49f170f3527c2624949f31c33927c5dcca49f1f733127c23cc849f09ad3e27c7f04b89f0af13627c334c989f16d33a27c274ca89f51fb3227c234c889f1fd33c27c22ccb09f08813427c5e44909f0b513827c7f943e81504f8bb69813e2a3a63caa027c7964df1d7f8f8f6897e3e2da22ac4b7c7c2e149f1f17ff3bc7db74caf1f43f733c7c303c8f1f460f3dc7c56b4b71f1f6d35c7c22f4971f1f7739c7c5ee4a71f71f731c7c581c871f1e073ec7c241cbb1f150736c7c2eac9b1f1fab3ac7c31acab1f0a6b32c7c76ac8b1f081b3cc7c2c6cb31f1e9b34c7c22ec931f098738c7c2e6ca31f0beb30c7c276c831f0ce93f47d983cbd1f17ff3747c7e849d1f175d3b47dd0dcad1f6fb73347c747c8d1f0c013d47c59c4b51f400b3547c5894951f0af93947d523ca51f16053147c7814851f0a093e47c5f8cb91f16cd3647c2df4991f588f3a47c8884bf6d548fb7879923e3f92448f8f029e23e2fc6588f86009a23e2ce2488f8b029c23e3c32508f85049823e17c2408f8b669fc3e3c825f0f8b188d982de1f0a712787c59c4ee1f0b852b87c7e8cce1f17ff2387cdb0cf61f17692d87cc70cd61f17732587c23cce61f14f32987c334cc61f09d32187c774cfa1f08ab2e87c2c2cda1f172b2687ca3e4ea1f17452a87c7c14ca1f1d052287c5c14f21f1f632c87c2e3cd21f0af12487c7f8ce21f16092887c5f8cc21f0a092087c2df4fc1f16cd2f07c78c4dc1f38112707c21c4ec1f0a432b07c5bd43a45660f8bff9fbda8c1f1ebd3d07d703cb41f0b853507c5ffc941f1f773907c5ee4a41f1fa13107dab2c841f175d3e07d03dc3bf95c0f85c29b03e2ffe4c0f8bb69d03e11f6540f8a7d9903e39f6440f85d59e03e3f56580f86359a03e15b6480f8b039c03e140e500f850d9803e1006400f8efe9ffde186a5ff78f1a9bfde29fa4ff78bc99dfde3a3e57f7a00599fde2c4a47f78fbb9efde2f725bf78fd09afde2eba4bf7b7db9cfdedcc253f7b20898f82c7ef1df5286250fde170a7df78bff977de3a326df78fbb937de2f7275f7ab7b957de3b5665f78b35917de175679f78f35967de2c0e69f78b7d927dec86e71f78bff947de3eda61f7845e907de10067ef78f1a97bde3a3e6ef78fd093bde2eba6fb6bb7bd135485f556f785f299bde3f4246f78bae9ebde86ee5af7a07b9abde3d7a4af78bff9cbde100652f7ad3398bde186a42f78f1a9f3de2eda5cf78e8f9b3de11f64cf78e7d9d3dedcc254f7b1f0993dedf6e44f785d59e3de18d658f78fe49a3dec82248f7856d9c3de143650f7a005983de94c21624a07bc5ffcfeef16072fbbc781cdeef) (ReplayFast.packedGroup 6 0x7722a03fc7e84ff7f63732fdfc7d9ccd896fbfbc9f93efe132a77bfb49f95efec67e67bfb99f91efeb37e7bbf85d596efe2af66bbf8b0392efe2ffa73bf845e94efe2f2a63bf8eee90efe145a7dbf8b4e976fe158a6dbfbd42936fe183675bf8f0d956fe3f5665bf8f35916fe2c8e79bf8bc389982b37f1dab34dfc206c937f0b1b38dfc7a6ca37f170730dfc261c837f0a473f5fdea14bd7f17e3375fd4afc9d7f169d3b5fce044ad7f1585335fdf57c8d7f6b5f11605eafe170a5abf8fb39aafe13ce4abf86739cafe2f724832a95fc7774c57f08bd215fc5ff4f97f1e072e5fdc07cd97f6b5f265fc7eace97f1f952a5fdf57cc97f0b9b225fc5614f17f4f3f0429562fe170a68bf8463922fe3a4e70bf862c942fe2f7260bfb5d7902fe46227f3f865497cfed0ee6f3f8674878629e7f0c013b9fc7fd4ae7f17c3339fc78c48e7f16493d9fc5c44b67f0891359fc7904967f0ce929065ccfe3f5a533f8b3687772c67f0bfb219fc7fecfa7f0bab2e9fc31acda7f081b269fc2decea7f09072a9fdea14ca7f0a2d229fc5e542ff9793fa89f964fecabe2740b49fc2af4927f098d389fdad7c2ff9513fb11f984feec7e413f8bfe9f8fe2c0e5e3fb5af9b8fe17564e3f84c688d82ec7f08bd2b1fc2af4cc7f17e3231fc261cf47f15872d1fc2eacd47f1fab251fc2fece47f0cbb291fcc41c3bb9623f8471908fed07e7c3fb80f970fe2ffa6c3f845e930fee3be743f85d5950fe1036643f845d910fef50a783f9883960febbbe2dccb41fdaf7c907f08bd381fc5ff4a07f1607301fc541c807f6b5f3fefc2eacbfbf0a6b37efc56349fbf081b3befc22ecafbf177b33efd9b7c8fbf1dd53defd0d8cb7bf1d751c085af7ee3be4bdfa6ef9cf7e175653df9a6098f7e117643df85bd9f77e620e5ddf86359b77e3ff61ddca6efc59c4ebbf71df2aefc2eaccbbf081b22efc7f6cf3bf08bb2cefc2824d3bf158524efcdf04702171df85fd9477e2c0e61df8eee9077e2cda7edf988397b7e15766edf999093b7e14d676df8ac295b7e3c8e39e6b36fc59c48dbf081b3d6fc7f6cb5bf08bb356fc282495bf310732715cb7e180252df85c298b7e2e4a42df8f929f37e114a5cdf8bd69b37e14da4cdf8b3b9d37e3bba54df862c9937e17f644df8bfd9e37e3ff658dfbf269a37e175648df8fd59c37e18d650df86579837e117640df84c39fd7e2e765f5f84839bd7eaebe4f5f855e9dd7e39fa3cc0abafc5954cebf17fd23afc263454717b5f8f5e85952b6bf65af05045ad7e2c0e4b5f8a839cd7e1756535f853598d7e1036435f8bbd9557afabf16712eafc5634dabf179526afc2824eabf6b230bfe5557ef50a0a2cb2afc7af48abf08bb3cafc8e942ff9595f847d9a57e1756495f8eed9c57e167676eea8afd4f8cc2bf080320afc5f1453817e5f86009797e15026e5f84329397e3d7a4924bb2fc3004acbf1671332fc2d848cbf08e10aaa5e97e170a5a5f84bb9a97e146a4a5fa82f9c97e3a8a525f8b229897e9812425f84969f17e3f465c5f85329b17e122a4c5fb2da9d17e1916545f8e919917e1646445f86699e17e2a86585f8f219a17e1596485f84559eabae0bf1f030fb15417e9c724a08b02fc25dc80bf0be53fcfc28d4bf3f772337cfc7e649f3f78613bcfdb984e4e9579fbdde99e7ee03e479fb64f9ee7e130e5b9f8bc39ae7e17564b9f8f359ce7e2af6539f8f0d98e7ef50a439f9e0a9f67e603a5d9f8b169b67e169a4d9f8f5e9d67e2aae559fa94f9967eb33e459fa7729e67e3f32549eaccfc2e14d33f092d24cfc2974e33f097728cfc2a74c33f157720cfc75dcfd3f176d2f4fc77d4dd3f0a35274fdbc7ced3f0a652b4fc7db4cd3f1d45234fc5914f53f65b52d4fc2454d53f1d23254fc322ce53f154320f554a7e2bfa629f8bfe90a7e14ba7c9f84bb9727e3f32509eb64fd8fbc993f561f3a4fdfc7c6ce9549fb132825dac93f1671224fc2e24f13f171115485627e1802689f8b389227eec66709f8b8495f4aa13f6f1f0abb5827e2bfa409fb0f888082fe3f0a5d2f8fc7af49e3d6f1f8efa98c7a9e3f1557258f5dc7e603a571f8ebd99c7e3f56471f85cd90052f63f098d2d8fc5f8cd63f1f353d7752c7e5082731f8f2c90c7aa63f154d0fba58c7e9c7270e0a18fc5ff4fa3f0a9d2e8fc5db4da3f17ed268fd247cea3f0b7d2a8fc5f8cca3f098d228fc5954f23f09d52c8fcb184d23f7a85388f5247ec03e0976b88fc78b4a23f1655308fc55ec823f0bab3f0fc78ecbc3f1d95370fc27549c3f39433b0fc7814411d561f85c29987e3f32461f842c9e87e9dca5a1f8f5e9a87e2ffa4a1f854e9c87e1992521faa0f9887e16ae421f8bbe9f07e2fc65c1f84c69b07e3c0a4c1f8f169d07e54d6581eaa0fc5db4c83f0bb7220fc2fb4f03f177d2b775607e1802681f8ae49207e17921618b80fc581ca03f414515805807e125a401fb7309ffbe19925fef95809bfbed7de4fef8bfe9dfbe153a57ef8bb699fbe3eda47ef84d69efbe9c725bef8efa855dad7df08bd25f7cfcace7df151d29f7dc3842aed63ef859d90fbe2e767def85d5977be3f566def840d937be3af675efbd428d802abdf08d332f7c7b4c8bdf0bd33cf7c334cb3df09d334f7c5f4c93df152b38f7c2aaca3df15cb2ad7587be3d0641efa8e09fbbe15965eef8f659bbbe19a64eef84e9976baeddf58ef060055bbe2fc666ef84c691bbe3c0a326abd77c3004b5df1d4d3577c264c95df1f753977c53d4a5df1ea104f258bbe2fc642ef8b4e9f3be3d3a5cef8ea687dd2d9df4c232677ca104e9df1cfb2a77c31acc9df0a1b2277dea14f1df0a0d1fc0563be2caa68ef8aaa923be2b820864b877c74842c9150ef8bff983be2c7e40ef8a9f9fdbe2d4e5f6f854b9bdbe126e4f6f8ae79ddbe3f5e576f843799dbe11be476fa21b9edbe167e5b6fb14c9adbed0a64b6fbbe99cdbedba6536fb55798dbe14ba436f8fbb9f5beeade5d6f8acf9b5bed8de4d6fa3378747aeadf092d2ab7c5ffccadf1e3522b7d983cf2df1d1f2cb7c54b49991)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb4185cda2d0619d2f3418bb6acd063fda4014e9a0c59c526831f4d71a0c275546830a0961a0c24150683bd417ea0d657c2ed9bd418bf6b75067c429d418b2abb506188ead41853587ceb9a83098746a0c761dea8317875aa0d1355aa830bab4aa0c31adca831e6b52a0c55ed8a831f8742a0c73edf2831e1b5ca0c5db5b2837a854ca0d09c47c41e9419b1caa5063c0ac9418b03a25063c0ef141b5afac5061756d1418fd5a45063e9ae14184eaa850617b6c1418b9da0506108efe419aacaf907120276eeef20c30053c8370ff7720c73f55c830add6720f09051c8331377b20c57256c830bc96b20c58352c8386417320c5f8d4c8339436320f7e042f0d864184c6be907d482ba4185d5b690610369a41bd429dc7bd4831ddb5520c2ced9483157b4520c7e1de483a2415920c28b5a4831fcd4920c5715c4830aa30f896890613aa76eee120c23ed04831cfb7e20deef578830bab6e20c31ad38830aa37620c55ed58831f876620c286d18831d877a20dea15688317e36a20c2635288342710f89791061802a4418b38b1107de028441d020be1063f02b8418b30b61062ec298418470ba1062a8ea84184b3b2106e1fe8841989bbc10629f6b0418fd5b410619769041bc7fb81062a9a2740d020f52058083f1814020c76ddff03ef815fc0dc07c4581df818f35a7e063c367a84f7c0c33255f031ff567c0e26051f03693f7bc0d44fd6f03c5816bc0ef6052f03633f73c0c2ead4f030b1b63c0c5c1d0f0309877dc0c5f8d77031ebd6dc0c5ff537031e0775c0dad7d57031fab65c0df57d17031f9579c0c2e6d6703158569c0ce0452703169d71c0c5f0d47031ddd61c0c78c507031fed7ec0ea6042c91bd818b03b7607cb029d818562bb606f50aad81860db36063c368d818fd5bd6063cd6b5818b23b56062f0e95819cf385f8bcb03157b52c0c581cca7dc5818f4da16062b36f98185d5ae60614d6d9818abda66062c0ee9818b0d954fb53031e1964c0c224419d189818fa6b6803e3030c0158c0c7d75a3030add48c0f6205c303313750c0c7725830317c940c0c7a05fd030b815f40e7a05bd039f010bfe67a06157aee818b06aba062ce2ce818f48a3a061992f681980eada065b9ad6818abda5a0618d6e68185d5a9a0616d6c6818af5a1a0617d6fa818badaea061876da818583a6a06150eea81840daaa061176ca8184c3a2a0614c2f2818bf1aca062e9ad28184bca4a066022e2818638a8a07d902c2818af2a0a06106afc8185c4af2063e62dc818661a72062d0a1f38f640c59c5590308c36640c24c519031da37a40c2825690316d10621752063ffa9481b80fb92062c1aa4818f33b12062cae70fec240c7bddf10315575c40cc4ddb10308fb4c40c53edd1031cfb5440deef591030bab4440c7eade1030c6b5840c228da10316074840c591dc1031d875040c5ff581030abd4040c5f8dfe03174d5f80cce85be031585042967c062c1a701ef780c208d5e0350ff6780c21351e031f4d7b80c55356e03174d6b80dabfd2e03bb017380c29754e03175d6380d41fd0e031f677d80c231c54f1bb01e980b6c063f429b018fb3bac06118eab01ed009c3fb96031fa34580c748de6030b235980c790ce0bdd3018b38a4c071802e301e080a8c06168ec3018f5ea0c07b402fd018bfeaf406898add01a2c8a74062c0eed018f03ab4062b9acd0185d5a34063f56f501840dad406130ed5018a8da54061736e50185eda94062e76c5018423a14061412f9018bf1ae406cb5ed9018bf0a64062c0ae9019d10aa4065942c9018eaaa2406143a1f12f880c5ccd620308b36880c334d220309d37080c22ad42030b2b1bcf70406cffe70fec080c2005fc030a715f00c2e15bc031fa34f00df7fddc0337235700db7fd9c031e434700c274dec0326ef5b00c57cdac030aab4b00c5da5cc031f635300d25ad8c031df94300c304df4031e615d00c55843bd1da018b38a68063d7aea018bfeaa8062c0eca018f03a2806e03ef20185d5ac8063f56d20185e6a48062b9ae201840da88062a36c20185cda080617b6fc018b9daf0061412dc01b2d7a70062fc2ec018b02ab0063fdacc019d108b283180308017a00c29c5680316716a00c2e15280308517200c314548031f676200c2c5d08030c597c00c5ee5700380016c00c550d30031e437400c9bbd500317696400c7f2510031ebd7800c5ff5600316076800c781d20030bab7000c7ead4003081b6000c2e6cb6bd80018b3a9fffe3c965fff84a59bffe19a64fff8b699dffe2a5657ff86558de7acfff75ff1b6051ffe170a7bff8fd196ffe16166bff85558ea2297ff092d39ffc7e8ca7ff088331ffc2a0c87ff34850fb15f7fe573e5dffa49c8dc8adbff2b9f26ffceabc6e4575ff8b38957fe157a65ff84c6917fe2ffa79ff8b03967fe3c0e69ff8a83927fee03e71ff85d5947fe3f5661ff8535907fe179a7eff840d97bfe2a366eff85ed93bfe2e7676ff842395bfe2ef666ff850491bfe84e27affbb1996bfe7c425872b57fc300495ff1671397fc5984a5ff1761317fc238485ff15473e7fdc3fcb9ff78ff367fc7eac99ff173b3a7fc561ca9ff17e3327fc2af489ff098d3b2f5e3fe107658ff865d9a3feefaa48ff8f4e85f52e1ff66c5256e543fe2ce260ffb7df903fe3ffa7f7f8b0397dfe3c0e6f7f8a8393dfe1756777f8fd595dfe14d6677f8ed591dfe10367b7f858d96dfe2d366b7f8f4d92dfe10b6737f852d94dfe3ab6637f8fed90dfe11767d7f847d975fe2e0e6d7f84c3935fe148e757f85cd955fe13f6657f8bbd915fe4e82797f9a60965fed27e697fb80f925fed6be717fbd42945fe1412617f8bf1905fe2b0a7e7f8449979fe10a66e7f9be0939fe2f2a767f8fca959fe172a667f85c2919fe80fe7a7fa83f969fe18b26a7f8bdc929fe2eba727fb23f949fe95ba627f8eb3909fe2a2e7c7fb5d7971fe46226c7f8654931fe4b82747fbd5f951fe4352720cb23fc2d1c88ff1d273c3fdaebcb0ff1769343fc7f2490ff58bf383fda1b42ed9507f8fb3981fe118e) (ReplayFast.packedGroup 6 0x284122626a5863a626560e4b0c59c512c30a1b78b0c2ded62c31e2d68b0c58b522c3158d3884785862fc6a161840db05863a9a31e0c0b0c2eadfcc30c6b5f30c55edbcc31d874f30c78b5dcc3162d5730c26359cc31d4d0bf16398617fef6618ba9ad9863ea615beeb30cc4dc5a999661866eb99863dba176cd330ca104c79dc66185ffa19863ffefa61859aae9862a6a1feeed30c24b534c3cb011d807a9863cb2f060d530c786d94c332a94530c79ade4c3098d5930c5e1c2fc5d2618fd1a49863a46e2618591a89863c862b20e130c58359c4182618bb6bf18611f6bc618e7db718617569c618635bb1863bb6ac61859db31862af68c618ec3bd1862fc6b46184c6b5187be8276eeca30c322dc8c35d530f456918614e2c4618bffa11863ffef86185daae186136ad861848487a3330c3160d7430c5d7411dda861b478b218641f2886184a48dcc3e0c3d1c15830e7e85a0c363734830d0dcdc0c361455030f7e8580c30a0d4030e9685ff431fa15fd0c2ddd3d41dfa18fd08255b3f43080177d0c24b55f439da167d0c7b251f4317577bd0c30dd6f431d376bd0c2add2f430b8573d0c255d4f430c5963d0c58350f430b857dd0c7e8d774315b76dd0c5ee53743175d75d0c8c455743177365d0c53cd17430cd379d0c774d674308ab69d0c5cad274328f971d0c2c8d47431d2361d0ef68507431e437ed0f76843ec5bda18ffa87f5bbb43088305eb67686170aeda1ccd0ab68618b2cda185bba368610eef5a1847bad6863eced5a18463a56874a42e5a1e790a7a834b43080162d0c29c50b4317017cd0c5dc573431f716cd0c7e5dc88199a1cb50ba68611eea9a18400b268614e289a1f0d0bc6877d42b1a18b80b46862ee291a18fb8bac83c343080150d0c29c583431d0140d0c23c5fd430cf163906fa8616eedea1843bb3a833d4370ff7750e12055d430a776b5073a8614ee8ea18506bda86e1feb6a1c240b5a8615eeef00cb50c2005cd430b855350c24b58d43f7214350c2495f54315255d50c7f1db54317e74d50c593dd54315af5550c31bd95431d6f4550c7805e54309015950c2cb5a54308ad4950e9485c54308ef5150c5ee585430a0d4150dc3fdf9430a5d5e50c7855b9430c8b4e50c2a2dd943168b5650c7a2d9943098b4650c334de94316d35a50c274da9431dd34a50c5f4dc94317b35250c75cd89431df34250c22adf14315735c50c22cdb1430b0b4c50c5cadd1431cf35450cc70d914328f94450c8c45e14317695850c748da1430b234850f0285c1431d295050c7a0c155dc0a185c2a0287de42ff218434afc865df2df218b82a7c862e323960f790c250d5e43163923ff73c8706428f21ef10ae483ee430a715b90fec85ae43cb214b90c23c5ce430cf15390c269d8e4308674390c2f95c881fb218538aec862ee2db218fb8a6c863d2eeb218fcbaac86141ae440e590f8c8516430a5d7990c583566430a0d6990dc3fd2643175d055f78c870442a321d290b0c870a4283218f5ebf4862ffabd218b03b74863c0e9d2185d5bb4863f56ad21840db3486130e8d218a8dbd4861936b52185cdb5486108e9521bd42b9487278287c0d290c30358a43b881387f61487bc42f9218506a048372431ebd6c90c5ff5324374fb7490c581d52431e076490dad7d12430bab7890c7ead62430bcd6890c206d2243151b7090c326d42430b9b6090c211d0f818121b87fbf8863d7abe21c4c09c4fbbc43098d4f10c5735dc4317cd5710fd8858b81ce218fd1a38862ec68ac0fb10c7af56c4317fd6b10c581d2c431e077310c541d4c430bab6310c7ead0c430a6b7d10c76ad7443081b6d10c2c6d34431e9b7510c22ed544308fb6510c261d14430b9b7910c5ded64430ce96910c5f8d2443a2c17110c5615444338116110cd88498458221f2e0bf0872b82bc21855fb70863d7a9c218bfebb0862c0eac218f03b30862a0e8c2185d5bd0863f56b4218535b50863b569421840db90861636a4218f4db10863fb68421845dbe086130eb8218a8db60861936982185cdba086108ea8218bbdb2086f50a8821c3e0bc086131ab0218ae6b40878b829021c9e0b80862fc6a0218ecfb008619d280218ac2bff074582bfc19c08b7f063f929fc18521bbf062ed2afc18a79b3f063ba68fc18b95bdf06141ab7c18a91b5f066f8297c18f41b9f063f2aa7c18f87b1f06100a0918c3e0c59c5f7836b5f5de0c7d35b783174d4de0c2825d78317e355e0d96bd9783160545e0c5f85e7831f1359e0c5875a7833a2132d964f06131ae3c18ae6a8f078b82c3c18448a0f063d0afdc18600af7061636ddc18b4da770610b6edc1845dab7067022cdc18b24a37064b82f5c1841aad7063d42d5c18fce923eb2b830823343879706170aa5c18bdc9a1c38b83167142e0c5635f38315cd5ce0df57db3830a094ce0cce85d383332154e0c775593834a8544e0c2c54a27df1c1845eac7067e5676f6e8e0c2df52383157d70e0c7df54383e4c160e0c5f8d038309877f60c561d7d831d876f60c2e1d3d8317877760d13555d830bab6760c7ead1d830c6b7b60c29ad6d831e6b6b60c73f52d831d9b7360c55ed4d83171b6360c32ed0d83086b7d60c73ed7583159b6d60c786d3583176d7560c33a555837a856560c7fb545818ac185c2bcb06187eb2c18f4fb4b062f727ac2c960c5da5c58361ef05b468b061802c2c18b38a0b06cb5efcc18f0caf3062c32dcc185f0a73061412ecc18fa2ab3063c82ccc18fa6a33062e22f4c18516ad3062c92d4c18fcaa53063d420bd4f260c2af54983098d6260f35050983f0c17c60cd8e57183e9416c60c581d31836b5f7460c2ead518309d56460c23ed11834b230bb67c3073e82b0c1bd42b43074e8290c19420b83062e2aa0c1847db0306175680c1859dbfd062af6bf418b2ab7d0613aa0a2ccfa0c206dde830a1b57a0c2ead9e830c6b47a0c2cedee831cfb5ba0c5db5ae8317ed4ba0cb185ce8309d50b2a69d06f50ac741e9a0a1d06145afb418abdaed063af6db4185d5a6d063f56eb418f4daad0611f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea96328c5aa50ca35c417d28ce3c574a30acb6d28c274d34a30cd37528c2aad54a3152b6528ca3e5a4c18a518b38bc9462db6b25184bdb49462c4a925184c2b89463d0aa2518504b0946139aaa60c128c796df8a3095b5e28c556db8a30bab4e28c7eadd8a30c6b5628c206d98a30c074628c261de8a316db5a28c781da8a31d1b4a28c5895c8a317fd5228c8e0d88a317930a7e611461206f8518581ae146175ad8518636a614610bee8518eeeaa146abdec851b5d7a21462ff6f0519188ac1462ed2d0518fd5a41463f92e051b0f7a814612b6c0518547a0146100a1fd8ffc8c2e157f23f1916fc8c2db53f230c0377c8c240d5f230b0367c8c278d1f230c677bc8c599d6f230a576bc8c5f7d2f2308bf73c8c31b54f2316f763c8c31650f23ed917dc8c5bd57723160d6dc8ca90d37230bbf75c8c217d572317b965c8daebd172355ef79c8c8c456723176969c8c7f25272361ef71c8c2a3d4723167961c8cd9d5072308057ec8c781d7b23da910fec7764610029d919d51a0403db23cd9156c8c7964fa45cd918b38a364612f2f59185dfad6466cead5918b03a56462a0ee59185d5a964614d6c591840da16462ef6f9918b16ae6463c5ad9918ac6a66461412e9918fa6aa646169ac991864fa2646fac2175ef8c8c59c563230b8568c8faa4523231f7970c8c73e5432309cf60c8c7f3d0323092f7f48c31dd7d230c596f48c8bd53d2316b97748c2f155d2309796748c2cbd1d23175d7b48c7af56d2336756b48c781d2d231fab7348c2e6d4d2316196348c7f250d2317697d48c333d75231df535d776a463f56095acd48d38e48c91ea91c948aaa46128eca918acba2a46ec46f2918b7aaca46141ad2918f2c9c3fb25230be57148c7965c921a291861fb0a479c4282918efa87a7bf9230b555e48c28d4e2e9dc91980ea72462af6ec918ebdab2461756cc918fd5a32461176f49184c3ad2462e76d491f6b0a524672863cc0f248e1245492308276248c59bcee45849185c2be2463f46b891f048b62463ac6989184d3ba2463b4ea8918b9bb224611ee8891862cbc2479622b0918b7ab424688e29091f53082c7bc12308015048c29c581230b854048ddc8dfe23507f5f88c5985be231e614f88c2585de230cf15788c2d1d9e2308674788c3165ee23cb115b88c5bd5ae23160d4b88c7fd5ce23e5615388e92058e2317274388c28d5f62317b95d88c5d75b6230a654d88c7645d6237e095588c550de201cb11b80f8d9d316231da17988d0dcda621b31185e29c313a6231fa14988c239dc623a6e15188c3325862317774188c2ffdfa2316775e88ee585ba231fff4e88c79ddda230c775688c2ffd9a2316f74688c53ddea230cc75a88c555daa230b774a88c2bddca2308c75288c73dd8a23be114288d20ddf2231d355c88c5835b22308d34c88c2b4dd2231ed35488c2f4d92231ef74488c334de22316d35888c274da22317d34888ca9e5c2230c8b5088c54ad8223094b4088c2aadfc2315cb63b06f84618eede118aaba78463ffeee118f3bab84617fece11c608a384772c2f61185ffad84639eed6118e9aa58462deee61185c2a984629eec61185bba184615eefa118463ae8465b9ada11c208a6846906eea118635aa84611a6ca118f69a284617a6f2118435ac84617d6d2118669a484613a6e2118be9a884610e2c2118638a08462a56fc118555af0462b96dc118abba70476ac2ec118bdbab046527acc118edc98fdb18230bff7a08c2f1568231fc56a08c5bdd282314f77208c231d48231cf76208c74d4b589841185ffbe0461036b811850db60463c36981185d5ba04618d6a8118f35b20463bd688118abdbc0462c0eb0118443b404610d690118e7db80462f0ea011e9f0b0047dfc2801185e2bff862deebfe18a7bb7f8639ee9fe18e9a92a13dfc30bff57f0eef859fc33fd547f0edf8439edf7e1846185f8b6fc31d356bf0c58b52fc31e2d73f0cdf554fc31ef763f0c26350fc317e37df0c564c1745bbe18abbb6f862dee9be1857bbaf86170aabe1c9f0b2f86118e8be184a2bcf86906eb3e1953cbd583a7c30bff5cb064f8610e2e3e18638a8f862aeec3e18463a0f861742fde18bd0af78654f2dde18efaa77872bc2ede18e9aab7866faacde1d4f0a37862a56f5e18463ad78619a6d5e18469920db2bc30c0172f0c2e154bc30bff62f0c5e9d0bc336417cf0fd58573c31db96cf0c26e533c30c8f74f0e5584109da9e18e9ab27862c5a89e18f16bc786603ab1e18463b4786131a91e184bbb8786906ea1e18bf1b0786146a81e18469bfb8615a6bee18f69b7b8617a69ee18ea6bbb8619a6aee18b69b3b8613a68ee18be9bdb863aeeb6e18645b5b86129696e18555b9b862b96f360d370c2ffd8dc31fff4370c2975f5c316f75d70c79ddb5c314f74d70c59ddd5c317775570c31dd95c30cc74570c555de5c30b775970c2bdda5c308c74970c73ddc5c348375170c7d4d85c31d354170c3325f9c308d35e70c2b4db9c31ed34e70c2f4dd9c30cd35670c5b4d99c309d34670c5f4de9c30c8b5a70c54ada9c3094b4a70c2aadc9c315cb5270f1d8589c37bbd4270cb735f1c331375c70c31adb1c31ef74c70c21add1c30beb5470ca3e591c3f7614470c206de1c31e1b5870c2eada1c31e6b4870c55edc1c317875070cc07581c3162d4070c78b5fec309775fb0c2635bec30a354fb0c55dddec317e357b0c77d59ec31d4d47b0fcd843aedf761ebb0add87eac21576ebb0c2e152ec316b973b0c26e54ec361af0fdb71d862dea87618b06bed863feabb618f7bb6d863aee9b618abbbad8651f2ab61c5b0b2d87d4c20976c5b0c28d5e6c3092d59b0c7e8da6c30a6549b0c3055c6c316a551b0c26b586c3154341b0c588dfac308835eb0c32d5bac31f634eb0c313418e9ed61855eab586131a1654e6b0c57d51ac30b430e917d5863bea55eedab0c3005aac37f8f0b38655863da23318f2b0fa984124da561f53082a7b8ac3da610e916158611f6f96185d5877ab72c31f530e7b76586147a99618b1e85ff3d2c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc718ffda31c62ebef4718635b258368e3e8716a38c77d43a2d94718aa6b91c770e2a4718eeeb11c6117a84719047be1c6728617fcdc38c5a75b0e3157d4c38da4fc7021e871d6d8aa1c710e2c8718efa82c9b10e3701f7838cb73560e30c6b6838c21ad20e30beb7038c7fed40e3733f6038c77d500e315f57fd8c5abd7f63169f6fd8c79653f6387b177d8c7b155f631ebd67d8c5ff51f630a9d7bd8c77756f631f6d6bd8c2fb52f636fb773d8c587d4f63394363d8c263464d587b18600beec62ce2bbb18638b6ec610e29bb18498baec63a62abb19e0ab2ec63c828bb1b1f7bcec615a2b3b18f60b4ec6178293b18504b8ec61036a3b18b0db0ec6175683b18535bf6c63d7abdb18abdb76c63a769db184aabb6c6603a1d94d6d8c30059b6316dd46d8c2375eb631e595ad8e06c5ab632dcd4ad8fdac5cb630c6b52d8c57258b631e8142d8c27adf3630beb5cd8c7af5b363f1b14cd8d607dd36365af54d8c7b159363080544d8c274418e1f1b18ecdac6c61736d1b185d5a46c63f56e1b1840da86c6130ec1b18ebd8d80303630c017f58c7e057d6308416f58c2c9d3d6328417758c27d55d6308fb6758c73ed1d6381610f937dac61802b6b1bddeb5ac65b9a96b18bb6b9ac618d6a6b18b92b1ac63e4a86b18b1d82253f5631df506676eac63fda08a8ed58c59c53563d4b17558c7de5556314f96558c54bd15630ae37958c796565630ccf6958d57bd25636baf7158c2da5456317696158c7f25056361ef7e58c543d796316796e58cd065396316db7658c7b6d59631fab6658c31ad1963095b7a58ced0d69630bed0fec752c6180294b18b38b92c75e62a4b18528b12c62ca284b1852bbe2c63de2b8b184f8b62c6176298b18ef5ba2c617d6a8b185d5b22c618d688b1840dbc2c6130eb0b185bdb42c62c5a90b18f16b82c6131aa0b1d298b02c62fc680b18ba68e503fe63e4415f98c2a75be6339434f98cf8843bb9ef318b2c9b79b5e630be56798e94c51e63d7317b98e37456e631679422875cc618029731fc98b9cc78a62a731e998b1cc65b9a87318635becc610d6bb3185f5b6cc63ff69b31b99fbacc63cb2ab31ed18b2cc7aba28b318b3cbccc610e2b331d4b0831c3a6630b274998c549dc66355ef5198daebd8663154d4198c2da5fa6317695e98c58b5ba6361ef4e98c55edda631ec75698c2ead9a6316794698c22edea6325195a98c9d05aa6315c74a98c7df5ca630aa90563694c69c724cc8e298fe4c50a631e5964987e4c61802b9318b92b64c63e4a99318452ba4c6144ea931ee48832bb9263d1314498c2c9de2631f275898e3d442a4dd13196e6a44c618d6e1318435a84c617d6c1318ffda04c6e67efe31ed18af8c62c3ede318f0fa78c7aba2ee31aaf7ab8c6d75ece318b3ca38c6100af63185b4ad8c62ed2d6318438a58c618e2e631d328a98c62da2c631dab0a18c62feefa31860dae8c63f568a50ed18fbc0534630a9d7518ce50d54630b7d6518c73f5146382617918c263564630bed2377748c611ce92318b7bb88c62ceea231863bb08c6198e823185bb95e7bf8630b855e18c5bd5b8630a0d4e18c5835d8631ff55618fa0c598631f994618c3165e8631ef75a18c239da86316f74a18c59ddc8630c775218c331d886315574218c2dddf0630af75c18c231db0637a5f4c18c2d55e0c1e8318400aa0c614e2c83185c2a20c76fa2f0318b30ac0c63cc2d03184b0a40c619e2e03184a3a80c6168ec03185e3a00c6104effd18433aff4618cedfd18463a7f47cac2efd18f33abf462e4ecfd1851aa3f4614caf7d18bdca6c436fa3092d6be8e27452fa3c26173e8f7b454fa316b963e8c2f150fa316797de8c31e577a3cbd16de8c24bd37a31f2d75e8c76fd57a34cc96e6872f47a7a28bd18597bcf46199eb3d1f2e88543ba7a3bdd149e8c33bdc7a3096751e8c76dd87a31e5741e8c2efdfba3fc9152b06f7471ba2ddd1d6e8a7747f922edd1dae8b57435ba31d1766e8f97443dcd8dd1842fbd747cba20a8edae8dcb7d8ba1d5d18b0fa5746161ee5d1aaf7a9746d75e92c0e2e8fd3450ba31f7d7ce8f1d4573a3f0616ce8c2c9d33a30ac774e8c571d53a36baf64e8c2aa416d189d18f7bbc74611ceb1d18b7bb47462cee91d1863bb8746198ea1d18aabb074616ee81d1857bbfb47f922bed1f5309e97bbda30b854f68f0985dda3f2d15768c24bd9da30b2f4768c333deda316cf5b68c5ee5ada3fc914b68d57bdcda36baf5368c7d3d8da30b694368c5da5f5a30ca95d68e9945b5a315f74d68c5965d5a31f7d5568cd06595a338c14568d698415b5f2d1fe48acb47b9a2d2d1fe68a4b4619dee2d184b3a8b463b6ec2d18f2ba0b46177ea560fe68c2e1579a317b95a687734618069cd18533bb34618aeacd18f5bb33462ede8cd1f5308227be9a372df77806d3461802d4d18b38a534708a2e4d1c068a934614a2c4d18b28a13462e2ef8d18e8bae346122ed8d18ed8a6346abdee8d1b5d7aa3463cb2c8d18f5ea234617d6f0d19188ac3462ed2d0d18635a43474ca2e0d18483a834615cec0d18fbe85ff301a30c017fa8f1d457ea3d3516fa8c21053ea30b2777a8c7c9d5ea3152767a8c79651ea355ef7ba8daebd6ea3e4416ba8c8c452ea3176973a8c7df54ea3a651056371d46180287518b20bed462faebb51841bb6d463bae9b518f2cbad46abdeab51b5d7b2d47c8828b519188bcd462ed2b351d3288f903a6a3167149a8c7965c6a372df51a8fc18586a3161f41a8c787dfaa355ef5ea8daebdbaa323114ea8c5da5daa30ca956a8c7f259aa361ef46a8c2c3deaa308055aa8e9945aaa317f74aa8ea545caa31fab52a8c5b6d8aa3097b42a8c75edf2a38a515ca8c5895b2a316f14ca8cd305d2a3098504e66a5461802c9518b38a25462f56f151860dac5462a36d15185cda45462b0ee151b6d7a8546cb5ec15191c1a054617c2fe518504af9462c4ade518f20a79461622ee51856dab9462c62ce5185d5a394612d6f651842dad9463fb6d6518ad0a59462f32e6518ece87b934ca3) (ReplayFast.packedGroup 6 0x1f9f6824c77d5209315237024c54ad40931d2b6024c5cad00930cd37fc4c5b4d7f131dd36fc4c234d3f13164b77c4c7d2d5f1314f367c4e91851f130b697bc4c7a956f1308816bc4c26a52f130c4f73c4c31e4c35da789a664b1e263bea1f9ec3c4c2005f7130a715dc4c2e15b713092d4dc4fdc25d713166155c4c79859713096145c4c7585e7130cf159c4c251da7130b4749c4c2f1dc713082751c4c319d87131d7141c4c231dfb137bbd5ec4cb735bb130c594ec4ca105db13313756c4c31ad9b131e6746c4c21adeb130beb5ac4c7fedab131f074ac4c5ee5cb13928952c4c78b58b13157b42c4c75edf3130bab5cc4c7eadb313081b4cc4c211dd313d68954c4c28d593131d9144c4c5ccde31308b358c4c334da31309d348c4c2b2dc31308f350c4c2da58313176940c4eba25fd1316795f44c31e5bd1316c74f44ca0fc138dee898ad4826b35d13eb716744c21c51d1317277b44c749d6d131ef5554475a26124e96898e93b9a263beaa689b5d7b1a2616d28689cd44bea27d6e2ba898438b6a2755121726cd44c2f15d5131ec57f986aa2618e2ca89b0d7a2a276ac2f28984e3aca262d8ed2898ad49732b251316717144c56354513098d6144c749d05131df57e44f7c257913157b6e44c2ead3913081b7644c261d59130a096644c5f8d191315857a44c224d691308cd6a44e6225291309277244ce50d49136fbf6244ce04509130bc57c44c5a757113eb716c44d86bc2f8598898bffba226146aa8898ec8b22262e6688898459bc226f96ab089f880b422619a6908984e9b82261196a0898565b0226115680898595bfc263c9abf09947cb6983be13162d4f84cc075de13084d5784c249d9e130a354784df2d43b21f7098600adc262ce2d70985c2a5c2746e2e709f284a9c263f02c7098420a1c263fe2fb098553aec262ccedb098663a6c2612ceeb09989baac2618b2cb0984eea2c263ebaf309847dacc2629f6d3098e7da4c261756e3098fd5a8c2618d6c3098abda0c261076fd09865daf4263b0edd098b16a74263c5aed0984c6ab426164ecd098bf1a34263a9af50985c9ad4263e4ed509bbeaa54263dea5dd4f284e24254a130cd76284c553d0a13152f7c84c2cbd721331376c84c25e5321308fb7484c2ead52130adb6484c7964683189098b38bc427cc12b1098481b44262a069109852bb8426177ea10984bcb04263b4681098443bf826150ebe098f43b782617569e098635bb8263cd6ae09840db382616f68e098ff5bd8262c5ab6098f16b582610e296098fc488053cc130c015304c59c58c13ca094304c3105f4130a415d04c2945b41316514d04c795dd4130bb15504e1584626dca09b80fa2826f77af20996e6ac82618d6d2098435a482617d6e2098beda88261376c2098bdda08263ff6fc098583af026150edc09c604a702613baec098b6eab02611bacc098edbbdac318130c017a04c59c568130b856a04e0025281317257204c229548130baf6204c59dd08130cef7c04fe4c570130c596c04c25e5301308717404e40255013158d6404c2635101316af7804e6a4560131ef56804f2fc4135d90098f16b80263af6a0098fd5b00262e767b5ec004c3005ffe30b855ff8e7bc5bfe316374ff8c7a05dfe31fad57f8c555d9fe31db747f8c3165efe309795bf8c31c5afe308714bf8c7965cfe3167153f8ef7c58fe3158d43f8c2635f7e317d75df8ecfc5b7e31dd74df8e6a45d7e31ef555f8c20dd97e3093145f8c2825e7e33c1570b06cfc62ce2d3f1980ea4fc78be2e3f18abda8fc63deac3f185d5a0fc6106efdf1840d955837be31e2d6ef8c55ed3be31d7b76f8c2ead5be31fab66f8c206d1be31e3b7af8c261d6be3173b6af8fc7c52be3f9f172f8c20dd4be3def162f8e81050be30b7d6f207e7c62ce2b9f18498b67c610ca99f18504ba7c62e12a9f18eaab27c6157a89f1f64085f8be3e3167158f8c775da3e31d9548f8efbc5c3e3083750f8c24c583e3086540f8c2825fde317090f2a6fbc6bbaadef18f7a85f5b3de30b857778cc4dd5de30c3f6778c7bdd1de30c597b78c79656de3d0f16b78c2a7d2de30a357378db9854de3dcf16378c78b50de3157b7d78c75ed75e30bab6d78c7ead35e3081b7578c78ed55e3173b6578c765515e3a2f17978c274d65e373c16978c5ae525e31eb97178d86bc149da2f18459b0bc610e682f198e1bf3c62f22bcf1867099c63b9e3158d4e78c2635d9e31f355678c317d99e39a914678c7bd5e9e31f5f5a78e13c5a9e30bab4a78c55edc9e3162d5278c2d3589e31d4d13f6613c62ce2f8f1840dae3c6130ed8f18523a63c61412e8f1f5b8aa3c62fc6c8f185a6a23c754e2f0f18462ac3c6132639e6e878c59c521e30b557078cc07541e3157b6078c75ed01e30bab7fb8c7ead7ee3081b6fb8c261d3ee30a4777b8c211d5ee30c5f67b8f1dc51ee3158d7bb8c26356ee30a096bb8c5f8d2ee3394373b8c7d354ee315851cf371dc7e6e287718f7abedc63ebebb71f5b8b6dc6118a9b718f62a51c3d6e30c0155b8c59c596e30c7145b8ddabc10e1f371ff98acdc74082d3718f62a4dc63e8ae37185be8cc5346e30b8561b8c208d06e3d2317eb8c31657ae317b96eb8f0a45eae19d71845ebb5c6157aad718bb6b35c62fc68d718ba6ae1c3eae30c015ab8c59c5aae3dab14ab8feac5cae3b47152b8c75b58ae30b6d42b8c540df2e31d035cb8c599db2e30a574cb8c2eb5d2e30c6d54b8fb1c592e3085f44b8c27d5e2e3175f58b8f2585a2e30c6b48b8c21adc2e30beb50b8c58ed82e317bb40b8e71c5fce31ebd5f38f09c5bce308954f38c7d95dce31e415738e29c59ce3158d4738ea9c5ece30a095b38c206dace3161b4b38c2eadcce30a6b5338c2ced8ce3157b4338c74edf4e3162d5d38c7655b4e30b754d38c2555d4e31ec105d86a9c6169aca718498853d314e31e2d7938c55ed64e31d7b6938c2ead24e31fab7138c78ed44e3173b3f11709c6180282718bd2bf1c63a2abc718f20b71c63a621cf4ce38c2d94a63dec718eeeab1c62bea))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x914e3d4cc4dd0f5387297dd4c2e15775385a96dd4c76fd375317b952d47aea61802aba98b38b2ea63d228ba98bfebcea6153ab3a99f95b4ea62fda93a9c538b8ea62b1aa3a984c6b0ea62fc683a985c9bf6a62f26bda98b16b76a62af69da985d5bb6a61036ada9858db36a63c768da98504bd6a63b2ab5a984aab56a6118295a98530b96a62c6270eed2d4c227d8b53c7895298616a7b952f9a98b5cae6a6178ad9a98462a66a63d8ae9a98b3caa6a79552c9a9c354a26a76552f1a984c3ac6a62b0ed1a99e0aa46a61756e1a98fd5a86a62af6c1a98503a06a62c5afea98466afaa6169adea9d354a7aa7e552eea98f5eabaa62ffacea9854ea3aa67e56f6a98fb6adaa6df6ed6a98f0fa5aa7aba2e6a98f7a8587b4d5322c16354c2a7429f986a9980ebeaa6dbcebaa98abdb6aa617569aa98f4dbaaa6130eaaa9ceb8882ab95530c014554c2b057561f2a9e05482a7b65531ebd6954c5ff525530a9d7154cfcad45531fed6154c5fb505538a717e54c2635795332ab0bf1772a7d6529ca9c394bb2a6153eaca9b730b32a791528ca98f5ebd2a63cb2d4a8da54c5a147da1d4a98496a52a62ffae4a9854ea92a67e56c4a98fb6a12a62fdaf8a984d6ae2a714e2d8a9862fa62a69c72e8a9bd8faa2a63dea1f5ee454c261d11533c157854c2ead6153157b6854c58b521530b4d7054c7d7d41539509062f702a62cb280a98f9abfca618bebf29cd48b7ca63dea9f298fafbbca71e52af2984c3b3ca69b8a3c14c794e9ca5ee5317fd5b94c2a75ae533f2b4b94dec7dce5317ed453869ca6157ac729b177bc7030e53301d7d94c55ed76530bab6d94c7a6d3653ef3171947aca6170aab298bdcb2ca782528b29ce94bcca6603ab3298abdb4ca6175693298f4db8ca619d2a3298f2cbfb2386530a094194dd8cdfa53589f16506f4a62fc6dd298ba68e0433a531e597694c7af55a5317fd6694c2a751a533f2b7a94c7db56a531fed6a94c5fb52a536fb77294e29c54a5317f76294c26350a53161f7c94fd58572531df56c94f574532536baf7494c201552530b696494c5da5125332ab7894cf35d6253a6516894c5f8d2253162d7094c787d42530b4d1e0a704a62cb28129b6f3bf8a63d7abe298bfeb78a6153a9e298bbebb8a67e56ae298fb6b38a62fda8e29b7dbbd8a714e2b6298b0fb58a6131a96298efab98a62fc6a629eae8b18a6130e86299e0abe8a6100aba2985d5b68a63d0a55c4cd14c3005d4531e914be46a8a61802ca298f48a28a62deaf2298506ac8a62c1ad2298ffaa48a62b62e22984d8a88a76f92c229fe48a08a7b9a2fc29c614af0a63d02dc2985c0a70a6e67eec298530ab0a6100ecc298f3587dab18530b857a14e95856853ea616a14c5ee52853d5d17214c787d4853161f6214c9d25085308057c14daebd70531e596c14c7af530530b697414c5da550531fc96414e9945105317f77814f3f2560530a9d6814c5ff5205316077014c781d405315076014c2ead00531fab7fe4c29ad7f93081b6fe4c261d3f93151b77e4c276d5f9323830b1273f267e568fc9c128bdf2617da0c38dbe4c79649845d7c9852e9288b2f931e8173e4c2e0414c1a7c985c2b1f26125a87c98fd1bef26195abbc98eb1b6f26134e9bc98ed3baf262b2eabc98b9bb2f263f9e8bc98b37bcf26117eb3c98e96b4f2611ee93c9862cb8f276122a3c9b80fb0f26f77a83c996e6bf727e362bdc98635b772610d69dc98b1dbb7274cc2adc9cae4b372614ba8dc98baebd7270922b5c9855fb5726178a2d4ccae4f1725cb930abf52e4cc4dc6ce9c5c985c2a17261046f9c98bdcae7266cead9c98f2ca67275d92e9c9858faa726603ac9c98abda27261756f1c98f4dac726130ed1c9c0e4a47263efae1c98bfea8726157ac1c992a0a75c303930ce97f64c7af57d9317fd6f64c2a753d9339437764ecd047e55aec9851ab3b26f0c28ec9db64bdb263bea1d9edb64c5455ad9309154b64c2995cd931e655364c767d8d9308014364c29c5f5931fff5d64c7a95b59308814d64c234dd5931ed35564c574d95930cd34564c274de5931dd35964c78cda59317334964c25cdc59317735164c292d859308734164c312df99317695e64cc70db99317354e64c5e45d9937ea75664c278599931d294664c7d45e9931d095a64c7a0c3b69d4c985c2a53263f46e4c9ffc8a932614bac4c9e524a13263ac6f8c984d3ae3263b4ed8c98acba63262e6ee8c98fe7aa3262cdec8c9845fa232611eef0c9862cac3276122d0c985c2a4326e03ee0c9bddea83265b9ac0c9f8d8a03265082ff49989bafd2618d6df49855fa7d2610d6ef4985f5abd262f72cf49fca4a3d26163ef749851aadd26f0c2d749c5a4a5d263b3ee7498efaa9d27dc92c749848aa1d261036fb498f0daed2614cadb4985d5a6d263cd6eb4984afaad262af6cb498bc3a79831693080179a4c2f1566931ec569a4c59e526930c7971a4c7c3d4693178f61a4fb525069379097ea4c5dcd7a9308f36ea4c334d3a9309d328307b52611a6ad498f69b352619a68d4984e9bd5262e66b5498bb9b552610e695498bb4b95266386a5498fe4b15262f22854986709d6bbf293301d5ca4c55edb2931d7b4ca4c2eadd2931fab54a4c206d9293098744a4c211de2931d9f58a4c77d5a293ee4948a4c2f15c29308c550a4c7b1582939d7140a4c5ff5fc930a9d5f24ce50dbc933f2b4f24c26347c41ee498400ab927d6e2ce498638a392610e2f649b0d7ad92612bed649dab0a59262f1ee64985a1a99263e1ec6498f41a19262a46fa498a95ae9262e56da498669a69263ba6ea498469aa92629e67908e524c200514930b857924c24b564931fa36924ff0c5249387897124c300d44930a036124c580d04931e037e24c258d789308676e24c299d38930c577624c7add5893092f6624c5dbd18931f2d7a24c318d68930af76a24deef528932dcd7224c3165489331376224c31ad08931dbf7c24c21ad70930beb6c24c5ee53093a7897424c227d5093301d6424c55ed10930bab7824c206d6093) (ReplayFast.packedGroup 6 0x164d66ccc20c51b331e937accc25d56b330b1d0b3e756662f229599a6f382e43cb330b2352ccc748d8b33154325ff61666170af9998fffae6672932d99984f7a666617dee999840faa666183ec9998b13a26663c4ef1998b0bac66613aed19985a7a46663e5ee1998f3ba866618b2c199d74ca06662deafe998b06afa6655eede99850fa7a662ddeee999c47994835d330b85674cc7ffd1d332cf77b4cc30d56d330b356b4cc24d52d330aef734cdb9854d3346c1634cd7c850d334f217d4cc287d753316b96d4cc7ae5353315b9754cc263d55331d0f654cf526515333137794cc27f5653308fb694cc73ed25330bab714cc31ad45331deb614cc2b6d053308877e4cc761d7933ec996e4cc7bbd393344612eea7b2663d86ac998598b3267b4d28c998bd8bd2663b06b4998eec8d463a9331e592130652661002e4998538a9266170ac4998e9aa1267a992f899d3e4ae2678a32d8998b30a62663cc2e89984b0aa2663ac2c8998678a2266128ef09985a3ac266178ed0998413a426610cee0998633a82663ae2c0998463a026618b2ff19de8cafc66e03edf19bddea7c665b9aef19f8d8abc6618d6cf198435a3c662c76f719d330adc67ce32d7198f33a5c6612f2d660f38cc2e154e330823638cc5ee50e33175d7d8ccd9d5763387296d8cc249d36330a35758cc764556331733658cc22cd16330cd3798cc274d66330acb698cc22ad26330b2b718cca3e54633fd190e9370c663cb283198f5ebaea3fa331df533766f466170add198b7aa74662c1aed198ffaab467cac2cd198f33a34662e4ef5198e93ad466146ad5198bdca54662ebae519cc44a946614a6425ee28cc2e150a33ce197c8cc7e6572330c596c8cc239d323316f7748cc59dd52330c77648cc331d12331557788cc2ddd62330af7688cf7865223316f5708cc583542334c23608cc7bdd02330a5d7f0cde97d7c330b557530778675dd29e19a772bb866f77aae19989b87bdb9c330c01470cc59c5ec338fe95b0cc7e05ac3308414b0cc2d85cc331f61530cc7fc58c330aa7430cc299df43316675d0cc2a05b43315814d0cc331dd433c419550cdd88d94331e91450cc2975e433c219590cc259da4333137490cc2775c43308fb510cdf5cc14c1c2198f48a086617cafc198530af0662ad6dc1985b5a70661756ec198635ab066130ecc1985bda30662c5af4198f16ad066131ad4198593a50662fc6e419b78fa90662e9a1526e20cc2e1508331e917c0cc5bd570330a0d6c0cc583530330a61740cc259d50330b27640cc75ad1033175d780cc5ee560336baf680cc7ead203355ef700cc2da540331769600cc2e6d00330bdb7ff4c5ced7fd361ef6ff4c7b1d3fd37e5f77f4c20155fd308bd67f4c796412318fe98600bdfa75bd2b7e9860bb5fa62a9e97e98fb7b9fa61302a7e98bc0b1fa62f5a87e98536befa7a7d2bbe9cdf4b6fa62deab7c8cdf4c7a45d7d32dcd55f4d3b9597d30c6b45f4c2f15e7d30b6b59f4cab8c14c1d3e98f48a4fa7fbd2e3e996e6a8fa618d6c3e985b5a0fa617ca0a60fef4c7a457bd30a0d6ef4c58353bd30a6176f4eb0a43bb9ade98b38b37a763d28de98fbcbd7a629f2b5e98e7cb57a619ae95e984e7b97a6125ea5e98a97b17a615c685e9863bbe7a7bd22b9e9852eb67a7721299e985c2ba7a6165ea9e98bdcb27a63cb289e98667bc7a63beab2b0d8f4feba5a3d308e748f4c5bddc3d3155750f4c2ddd83d30af740f4f3ba5fdd37bbd5f74ebba5bdd31ef74f74c25e5ddd33137149e6bba61046d230e774c2e151dd316f57b74c58356dd31ff56b74c56c52dd389d17374c7bdd4dd31d776374c55dd0dd30a5d54307eba785d2bae9864bb6ba62c6e9ae98befbaba795d2aae98b7ab098395d37bbd4574e8ba5e5d34ee55974c2f15a5d3e2e94974cb534187de2e98411b0a4345d33137514870ba6180282e98b38bf3a63d22bce9d6b4b73a618829ce98528bb3a62ca2ace98f28b33a618ae8ce9852bbd3a62d02b4e98ec0b53a7b6d294e9bb11b93a7aed2a4e98bd8b13a6178a84e98f62be3a62cf2b8e98f5eb63a741d298e98530ba3a65082a8e9847db23a639f688e985d5bc3a618d6b0e9844db43a62af690e98b03b83a63b0e8f68d074c55ad81d31d6b4074c2dadfed30bab5fb4c7eadbed30c6b4fb4c261dded30c9b57b4c2ded9ed3090747b4f2aa5eed31e2d5bb4ff2a42ff9d7698f48a5da63bd6e7698bf5a9da61756c7698535a1da611f6fb698bb5aeda650820a60edb4c2e1536d31e9175b4c5bd556d30a0d65b4c583516d315b179b4c298566d31e5769b4c745d26d3175d71b4c75ad46d317b961b4daebd06d3add17eb4c7ead7ad317696eb4c256d3ad31fc976b4c20142fb1ad6985c2b35a710d28d6985b6bd5a61806b5698481b55a62a0695698581b95a6175aa5698636b15a7fcd285698b7abe5a6141ab9698b06b65a62b62996984d8ba5a65486a96985dfb25a610be89698bdcbc5a6d75eb169c6e8b45a62ed291698fe4b85a708a2a169841cb05a66cea816994d28256bfcd316715f34e89a5bcd30c9f4f34e69a5dcd3da695734e19a59cd3c6694734cd9d5ecd316075b34c541dacd30bab4b34c29adccd3081b5334c5deda4d1c66985f2877730cd316717d34c2fed74d3ca690ffd769a612f21da2cd34c59c5d4d308875534c2a1d94d30bab4534c31ade4d3081b5934c2deda4d3162d4934c78b5c4d31f4d100a689a7c8d2c269852ea09a718d2fc6985dfaf1a612f2dc698ed1a71a6150eec698635ab1a792c2cc69e43485d7b18d30b857a34c208d68d317b96a34c2f9528d3ec715298791a75b22a4698b5cb11a612f284698b3cbe1a6177eb8698547b61a62eba9869851aba1a6dcc2a869b39c9bedb90d39509042f621a7af92f069d514ac1a6e03ed069bddea41a65b9ae069f8d8a81a618d6c06985b5a01a61536ffa9861dafea61376dfa98bdda7ea617cad7a8f7d4c73f55f53177d67d4cdd0514e18fa98f2cbdea63d7ab7a9a00abe1c3af539a294bd4f1ea46309e7a98f7aa9ea614ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b9d49cbc6e612cab1b98aa1b46e616d291b98bb4b86e728c24bd4d0dcc59c583730bff40dcc7ffdfd73ceb95f5cc3025bd730b4f4f5cc20bddd730a2f575cc7d4d1731ceb9f79ca3ae63ea6f6b9ef9cadae71c72d6b9e1eca5ae75272e6b98bb4a9ae63f92c6b9e45ca1ae7b572fab98b71aeae63dc68798ed5cc7ffd35738ab9755cc57bd557317ef655cc275cca418ab98e9abcae7f972b2b9f85cb4ae70f3292b985e2b8ae63d8aa2b9851eb0ae6127a82b9b530b6583f97316715e5cc7c35b973088d4e5cc3235d973151f565cc332599731ebd465cc7965e9730a2d5a5cd457da973157b4a5cc75edc9730b7b525cc2ead89731fab425cc31adf17308bb5c5cc5cedb1731ffb4c5ccc41dd1731655545cc5fb43bb9c8b98fffa22e7f7321e26f85cc7ffd61738799685cc76b52173086d705cc5fbd41731d35605cc79650173d9617f9cd3f8d7e735ddf048377ce629ee9f398bbba1e63de730bff579cc7ffd9e7309bf479cc7e9dee730cb75b9cc777dae731f3f4b9cc7fbdce731f1f539cc73dd8e730801439cc2e15f6731fa35d9ce38e5b673c3d94d9ce08e5d673a939559cc2da596731769459cf7645e673e939599cc2b2da67316cb499cc7b2dc6730cd3519cc5b4d867309d3419cc5ccdfa7309735e9cc742dba73152b4e9cc2dcdda730aab569cca3e59a731f63469cf3585ea731d235a9cf2c05aa730b234a9cc550dca730c83529cc284d8a731d29429cc5d15f2730a015c9cc5505b27308694c9cc5c642b21e9398664a24e352731773649cd6e752fb189398496bc4e617feb13985b4b44e62ed29139fdacb84e6b882a139a8e0b04e63c1e81398647bf8e62cf2be398402b78e7ac729e398642bb8e6109eae39a4aeb38e6b6fa09acc71ccc70dec7371895b1cc550cfab5d6398b12a58e615b6e6398b6da98e61756c6398fd5a18e63b56fa39840dae8e61636da39852da68e62a36ea3984adbdf63547308d3651cc7b4d14730bd3791cc334d647309d3691cc5f4d2473152b711cc2aad447315cb611cca3e58ac182398629bf0e62d8abc398ee2b70e63f8a9c398512bb0e612a6ac398ea9b30e62fc68c3984c3bd0e62b0eb4398ec3b50e62f0e943985d5b90e63f56a4398635b10e63cd68439848dbe0e63cb6b8398b8db60e610d698398b2dba0e63c36a839cbecb20e616d288398bb4bc0e7bfb2b0398469b40e63da6903985e9b80e619a6a03984e9b00e62fa680398a95bff661556bfd98ae5b1583bfb30bff4fecfdf65dfb30acb57ecc334d9fb3152b47ecf96642f3df7d985ffadf66b882d7d9fdec8783b2fb314f373ecc9bbd4fb31dd363ecc550d0fb3172b0e917ef662ce2bbd985ffb6f6616d29bd98bb4baf663f92abd9a8e0b2f66191e8bd9f66cbcf661412b3d98fa6b4f66112293d98b24b8f6759b2a3d9dab08da8387b3167141ecc2e15fbb30bff5eecc5ffdbbb31fff4eecc224ddbb30a5356ecc790d9bb3288946ecfc405ebb394615aecc748dabb3152b4aecc74adcbb30b2b52ecc5cad8bb30cd342ecc5b4df3b309d35cecc774db3b308d34cecc74cdd3b317b354ecc202d93b31e4b44ecc2b2de3b30c2b58ecc26ada3b3157348ecc2c2dc3b314f350ecf566583b30c3540ecf1d65fdb316c55f6cc7715bdb30c254f6cc2895ddb3f4d9576cc26fd9db31fa7476cc5e5dedb30a2f5b6cc777dadb31f3f4b6cc24fdcdb31fef536cc73dd8db31f1f436cc754df5b30b695d6cc5da5b5b317e34d6cd7105d5b351c1556cc261d95b31587456cc5e1de5b3f399596cc783da5b30c8f496cc2eadc5b31fab516cc79ad85b3084f416cc246df9b3171b5e6cc786db9b3acd94e6cc2825d9b3158d1e816b3663e9accd98448a33663c621648fa6cc5ffd69b31fff6a6cc7d4d29b31553726cc78fd49b31d3f626cc7a9d09b316977c6cc54dd71b31dcf6c6cc21bd31b30cdf746cc77bd51b31d1f646cdaabd11b31f77786cc5f8d61b30afd686cc7bf521b30b69706cc5da541b35eeb606cc261d01b315877facc761d7eb317876facc32a53eb35c4177accfcad5eb30bab67acc7ead1eb30c6b7bacc79ad6eb30c0f6bacc766d2eb30c5b73acc21ad4eb31e1b343b71d6756b287598f2cbed6617febb598e7bb6d6616d29b598bb4bad66b8822e30d5acc59c596b30bff45acc5ffde6b3a35959acc3025a6b31dcf49acc20bdc6b38799051768d6617fec3598bffa0d663ffefd59caacaf5662bdedd598ef7a75662fdeed598ff7ab566183ecd598f13a35662c2ef55984ebad5663e5ed559b290879db2ab3080172acc2ffd4ab317ff62acfee650ab39e597cacc78fd72b3093f6cacc74fd32b3169774acc54dd52b3086f64acc337d12b36aaf78acc7ddd62b35eeb68accfcad22b30b6970acc5da542b370fb60acc7db502b3dd917f2cd47057cb309656f2cdf1043a519e5985ffbb9671cb2ae59ffccb3966137e8258c72cc2ffdecb3093d5b2cc578dacb31d974b2cc7cfdccb314f7532cf65858cb30b69432cc5da5f4b316075d2cc781db4b315074d2cc3325d4b35c41552cd470594b30bab452cc7eade4b30a6b592cfce65a4b3088f492cc206dc4b30b9b512cc276d84b36e970fc7609662ce2fc5985ffaf167ff32dc598bcba71663bbeec598e7bab1663e3ecc5985b4a31662ed2f4598664ad1663f92d459ae20a5166a382e459f9cca91663c1ec4598647a1166109ef8598642ae1662cf2d859b42ea6166662ae859856daa1662db6c85985d5a21663f56f059840dac166130ed05985cda41662fc6e05984c6a81663b7ac0598516a0166b1364c70ffcce1e657f3316716fccc7c353f33088d77ccc5ddd5f33151f67ccc2da51f3317697bccc33256f335c416bccc28b52f33080f73ccc5ded4f331ebd63ccc7df47d8187998664a1663f73316715dccc2ffdb73317ff4dccc2025d7331ea755ccc2e9d97331fa745ccc33252931f3998538ace66170ad3998582a4e662e8ae399cecca8e6615e2c399bcd7a0e662a12fd9984acaf6662b22dd999244824e33b33092d76ccc2ffd5b33) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb655342c77558d0b08bb4342ccc85f50b0bab5d42c5d246c85da859beaa6a16ce46e7b8f542c7d4caf3daa8585ffb2a162ffe8a85e082bca16127eb2858e7bb4a172e0a9285eb82b8a1616caa285e442b0a16144a828584a9bf2163aa6bc858bf1b7216130e9c858ac3bb2163b0eac8585d5b32163f568c858635bd2161476b4858abdb52161976948585ddb92161376a4858e7db12163e2a8485b8bcbe216105ab88585cab62162eda98858f9aba2163baaa8858acea71c3910ba0854442cb735e10b0c6b5842c21ada10b163b4842c26edc10b17bb5b8268216f50ac0858ba4a02161036ff05860dafc161436df0593d0a7c161756ef058fd5abc1618d6cf05851da3c161776f70584ddadc171a0a0a94eb82c5d75e0099705852eb9c172a0aa7058ad6b1c162fda8705cb7cbec17d7f2bb0585eeb6c1616ca9b05fe82bac16f50aab058ba4b2c1610368b05860dbcc161436b30593d0b4c16175693058fd5b8c1618d6a305851db0c161776830584ddb3413fa0b2dcd5e82c31adba0b086b4e82c58edda0b09bb5682c5eed9a0b08954682c3005ea0b1f355a82c23d5aa0b0b211052654172df2e505bddea9417d7f2c5058bb6a14162fbaf9058b4eae417620ad905bd42a64161836e905850daa4163f56c9058635a24161776f10584dda8413620b2dcd6882c31ad220b09bb7082c5eed420b1f354e38704162ffe8105d602bf817940abe05db02b78163eee9e05af75bb8162edaae058e7db381618d68e058ec3bd8168b96cd78db02c7d4dac0b701f4b02deef5cc0b176d5302c33958c0b157d4302c5a75f40bda055d02c20944581da0596e6a681618d6ea0584ddaa8162f7622b2e502daabd140b1f537902dc07d640b7bbd6902d3b95240b176d7102c2095440b0cc56102c55f5040b301d7e02c57f5780b157b6e02c2af5380b0bab7602d827c46c1ac05845eb3017a80a8c05852ebd016d55eb4058fa9a1013a80be8054a02c7d4dc80b701f5202e6015880bb8054202d3b95f00b082518c26e0163fdad8059890b31e3300b165960687a016d55ea8058b6ebc013900b1da14402f4c44c531f00585ffac0162ffed0058fffa4017c0f2e005dc7ca8016137ec0058fd3a00162f2efff9865baffe6145edff98ab7a7fe63bbeeff98f9fabfe6127ecff98ff7a3fe63abef7f98f8fadfe62c6ad7f98aa6a5fe63feae7f9cb7ca9fe6f77ac7f98e7ba1fe728f2fbf9e5fcaefe7d7f2dbf985eea6fe62b5a17dcf5fcc2fed57f34145433472fe617fe8bf98bcfbcfe6d75eb3f98bb4b4fe616d293f98fe4b8fe6c3dea3f98664b0fe6191e83f9980ebf7e65b9abdf98b3cb77e62af69df98ebdbb7e618d6adf985d5b37e63f568df98435bd7e617d6b5f98b2db57e62ab695f984ddb97e62f76a5f98efdb17e6103685f9858dbe7e6130eb9f98a8db67e6108e99f98f9aba7e7fdf2a9f98bb6b27e62ce289f98402bc7e62b7ab1f9f66cb47e6dc4691f98504b87e62fc6a1f98498b07e6c93e81f98ac285923fdf3151d5f7cc3395bdf3f6f94f7cc23d5ddf317e3577ced5859df30b31477cc78146d41f6f98449adbe61386d6f9847e91c2b2df30bff737cc7f154df30a25637cc254d0df31d537d7cea98575f317e36d7cc261d35f31587757cc761d55f30bab657cc7ead15f30c6b797cc77ad65f3157b697cc2eed25f3086b717cc26ed45f3179f617cd57bd05f31cf77e7cc300579f316716e7cc2ffd39f3082d767cc563559f3179f667cc7cd519f30a097a7cdaebd69f317696a7cc2da529f361ef727cc24c549f30c8f627cc23d509f317b17c7cc2b94cac1b8f98bffb63e63ffe98f9c9bcba3e62d8aa8f98612b23e63ca688f98fa9bc3e62aa6b0f98f1fb43e63a7e90f98f53b83e62d2ea0f98a9bb03e63b9e80f98437bfde619bebf798ef7b7de63a3e9f79b557bbde62fc6af798f1ab3de63dfa8f79857ebdde6130eb7798ac3b5de63b0e97798bc3b9de61756a7798fd5b1de618d687798f35bede63b36bb79862db6de610d69b798f0dbade63eeeab79af75b2de6e1f68b799f95bcde6d2deb37985b4b4de6d75e159ec9bcc5ffdc6f31fff51bce35e586f31e3f41bcc74fdfaf31ea75ebcc5a5dbaf315374ebcc773ddaf30cdf56bcc77bd9af31e592877635e62ce2f5798fffad5e79cf2d5798f86a55e6111ae5798646a95e63c6ec5798bd7a15e613bef979841fae5e62bded9798b2fa65e62a3ee9798e9aaa5e63feac9798fe6a25e62af6f1798ebdac5e62ef6d17985d5a45e63f56e1798535a85e61176c179847da05e62e76fe798a83af9e6767ede798bb6a79e6117aee798b2aab9e62fda3674e73cfd9e51cf316e343cc7d9e7acf2b6798ecba1e63acf31fff4b3ce29e5ccf317ef533cc789d8cf309d7433cc2d3df4f31f2f5d3cc79ddb4f30aef4d3ce3ee5d4f35cc1553cc24d594f3388f1c3b629e63a6af279c3ccac9e62abed2798b8fa49e62a9ae2798f2ca89e7b2c2c2798a83a09e614d6fc798bbdaf1e61992dc798ffa858b338f30a9d0bb67b1e61676ac799cbc98fbb98f3081b463cc7a6de8f37a855a3cc33a5a8f3f1b147d4651e6125ae4798469a91e63da6c47985e9a11e619a6f87984e9ae1e62fa6d8798bb9a61e62a56e8798555aa1e62b96c87985b4a21e651f2f0798e91ac1e61646d0798f8ea41e6e2ba09acf03cc24b540f30a35603cdb98500f378617fdcd38e57f7315156fdcc26b53f73566777dcc5bb55f7308d367dcdbbbc3da58fb98fff85bbbef73d9615bdcc7fd5af73154d4bdcc3325cf735d610a8369ee62ce2c7b985ffa1ee62ffefbb98fffaeee75472dbb9a41ba6ee6fac2ebb9e9dcaaee62fe2cbb98b0ba2ee62d2ef3b98ecbacee75d721796e9dcc2ffd277317ff71dcc7ffd47739db961dcc7cbd077317af7edcc21bd7b731e6f6edcebae42add9db98400bb6e617feadb98bffb36e63ffe8db9d0dcbd6e63c7eb5b9849fb56e63a7e95b98f53b96e62a6ea5b98ee7b16e619be85b98ef7be6e63a3eb9b98f1ab66e63eee99b9c71cba6e6bdd6a9b9e1ecb26e6e1f6) (ReplayFast.packedGroup 6 0x6cb916e67d29617feb4a58bffb5297de4a94a58653b92962d4ea4a58ad3b12962f4e84a5c588be2963ea6b8a58463b6296170a98a58496ba29618b2a8a58baeb22973e4a88a5948cbc2962e66b0a58459b4297e20290a58669b829613a6a0a58565b0296115680a58479bfc961656bf25947cb7c9760f20b68cf92c79250b31ef2585c2abc9617fecf258bffa3c963ffef725e402adc97c84ad725d192a5c963c7ee725849fa9c963a7ec7258f53a1c962d2efb258a9baec963b9edb258437a6c9619beeb258ef7aac963a3ecb25e992a2c97fd0af325b7a7acc96e4b272aee992c2e15264b17ff7192dc965cc49a32585c2b0c9617fe83258fffbf4975c4abd258fe2b7496144a9d258fa9bb49612a6ad258ea9b3496137e8d258fd3bd4962f2eb525865bb5496145e95258ab7b94963bbea5258f9fb14963fde85258f8fbe4962fc6b92584c3b64963b0e99258bc3ba4961756a9258635b24963cd689258ef5bc49610d6b1258f0db4497c24a9125e322b9893c24bc6615092c2835824b0b854092c2ffdfc4b1cf75f12c3165bc4bee254f12c29746785ee25ca3ca35135c4b0b856712c2ffd1c4ba6257b12c7c7d6c4b1cf76b12c31652c4b0be57312d79853989a625cd12b18964c86862585c2be8963ffeba2585f2b689669e69cc4cd12c74d5d44bac255512c2e15944b0be54512ef095e44b9cc55912c3165a44b16f74912c59ddc44b0cc75112c31dd844b17774112c239df84b7a5f75426f096170adc258a7ba709618b29cc4f612fb5842fc5ac25852eb3097f5728c259de2bd0966486b4258baeb5097a4629425863b9817bc84b0bff5212c5ffd884b1fff4212c2d55f04ba8255c12c789db04b1ea74c12c7e9dd04b1f537dcc6a09617fec8258bffa20963ffef025ebe2ac0962bded0258ef7a40962fdee0258ff7a8096183ec0258b0ba009613aeffc585a7aff163e5edfc5849aa7f163ea6efc5967babf16141acfc59321a3f16170af7c58fffadf1669e6e2c4ebe2c59c52f8b0bff73e2c5ffd4f8bbf4563e2e6f150f8b17f17de2c5a5d778b1d976de2e67142f2d9bc58600baf1617feabc58bffb2f17cb8a8bc58b92bcf16114ab3c58aa7b4f162f5e93c58437b8f163cdea3c58ab7b0f163ede83c58fa9bf717eb8abdc58f2cb77163d7a9dc58506bb716e03eadc5f63cb3717f2628dc5e32095d7beb8b0b855ae2c59ddab8b2bc54ae2c3165c589e5c585ffa97162ffec5c5f4e2a17163c6ef9c58a9bae7163e6ed9c5865ba67163ea68798f4e2c2ffd538becc564e2efb15138b09bf78e2c28bd638b1ddf68e2ebd15238b0b8570e2c2ffd438bc64560e2c2ffd038b0a0d7f62cf2c53989bec58b38b7b163ea69ec5d962bbb163e1aaec58446b3b16191a8ec585f1bdb1613beb6c5841fb5b163be296c5e562b9b163cb2a6c58f5eb1b16ad4686c59420beb1611f6bac585d5b6b1616769ac58abdbab162caaaac58b8a87f33958b0b854562cef15e58b606371626cb17258ad2c58417a1e63258b8e79516278b174f728d78d162ebd15858bea614162f7315f98b32435e62c28353989dcc5aa7182e13398ba7b978027b31617feacc58bffb33163c7e8cc5849fbd3163a7eb4c58ee7b531619be94c5d862b931614baa4c5c262b1316184acd78c262c2e15f18b17ff5c62d43bdb18b0afd4c62c7bf5d18b45cb5462dd3ed918b1f774462c3165e18ba7b95c7c6c316170ad0c58bffa4316de9ee0c5b557a831610b2c0c58607a03163efaff458f5eb66137e8b0bff6fa2c5ffd3e8b163577a2c78d4127daf4585ffb3d173b0a8f45ebc2bdd17fc8ab7458fe2b5d16184a97458512b9d17328aa7458fa9b1d1612a687458ea9bed163abebb458bf1b6d16130e9b458ec3bad162f0eab4585d5b2d1618d68b458f35bcd163bd6b345851db4d1610d693458e7db8d163c36a345fea2b0d16c79e83459158be513fa8b0b855ea2c2ffdba8b0a5d4ea2ea8e5da8bf94556a2c73dd9a8b0c5946a2c2ffdea8b666f5aa2f9515aa8b0c8f4aa2e97442f3de5458600a95176ac2c5458f68a15166b960870fca2c2e15728b0bff6ca2f19154f71994585c2ba51617fea9458bffb2516127e89458f2fbc517dc8ab145857eb45163dfa9145a2e5b851614baa145ba7db05163eee8145862ca9ee3fc8b0bff5f22c5ffdbc8b8e454f22f35e4127dee4585c2ab916d55ece45862cbe6131c8b0b857b22c2ffd6c8bbb856b22deef52c8bd2457322c757d4c8b86456322c316439ed8645f922be9161992ba4585ffb69165b9a9a458635ba91610d6aa458b1db2916c79e8a459e58a9ee3e48b0a5d5922c2f954f71d245d222a49163cb2e245a772a8916cf7ac245e622a0916f50afc45ec22af1161036dc458471a711616faec45b11fab1161756bd80e622db79d188b301d7a22c55ed688b0bab6a22f31e5288b1ebd7222c7fb54089a4458fa6b11162e9a84459b3abe1163cb2b845e022b61162b8a9845bd42ba1161036a8458f0db2116175688458f35bc1163f0eb0458bc3b41162fc69045855eb81173c92a0459c1c85ff3808b16714022db79dff0bf1b15fc2cc075bf0b3c154fc2c55eddf0b17e357c2c2ead9f0b081b47c2c7a6def0b1e055bc2d16bc1411d78585ffa5e162ffee7858f9fa9e163c7ec7858fa9a1e17770afb858f2cb6583770b16716dc2c581d370b150775c2f8e15570b0bab65c2c29ad170b1f4d79c2c206d670b177b69c2c2825270b7a851ab278e162c0ea3858a83b0e16175683858535bf6161036bd858bbdb7616f50a162ccec2c2e15db0b0bff56c2c5ffd9b0b087546c2e2615eb0b1f995ac2c3165ab0bc5854ac2c7cfdcb0b1e3f52c2c7d4def71c58585ffa161639eef9858bffae617d50a1f76ecc2c2ff5330b160774c2c2ead530b098764c2d172ca1dd898585ffbc6162ffeb185df42b46162a9a91858f1fb8616127ea185b557b061614ba8185f802bfa175c0a2840df42c2ffdbd0b17ff4f42eaa15dd0b163d5742c78f59d0b1f3f4742c78fded0b1f535b42f6a15ad0b0a5d4b42fc015cd0b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f15504ac7965812b4ee5404ac5bd57e29ff158b7aaf8637e2b1e596f8adb3bce1fd9f15852ebbc57ddcaaf1585f2b3c574fca8f15df0cbdc562e9eb715851ab5c56180297158b38b9c56170aa715843bb1c5618b287158bdcbec56b502bb1584e9b6c5611669b158bf9bac563cb2ab15f90ab2c562c0e8b158f03bcc56120eb3158a83b4c56175693158fd5b8c5618d6a3158535b0c563b568315840dbf4561636bd158f1db745611f69d1584c3bb45617b6ad158b9db34563ff68d158bbdbd456f50ab5158ecab54563d7a9515ce0ab9457222aa5158bf6b1457dac2851584aabe4562caab9158bf1b645619c299158ac6ba4562b9aa9158ec8b2456141289158408bc4562b0ab115ac7ab4456658a1648c88ac2e15c22b092d508ac5db5822b151d408ae2855fc2b17e35f0ad43b5bc2b0acf4f0ac2995dc2b65b5570ac24559c2b0c8b470ac262dec2b0cd35b0ac5f4dac2b08d34b0ac75cdcc2b0acb530ac73cd8c2b09ad430ac5da5f42b0b695d0adc80db42b715d4d0ad7105d42b0869550ac2c8d942b0b451e8462856131a76eef90af5055642b08fb690ac73ed242b0bab710ac31ad442b0b3b610ac2fed042b153b7e0ac761d782b1d956e0ac8b05382b0bbd760ac2a75582b47e3660ac7775182b09f77a0ac5fb5682b177d761275056170a94158496b90563d7aa4158bfeb1056177a8415854ebe0568fc6b8158bb6b605613ee98158fb6ba0562fdaa8158bbeb2057802a8815e7f2bc05619c2b0158bc8b4056168a90158ffab8056159ea01585329ea7b802b0b3b400ac7cedffcb0bab5ff2c29adbfcb09874ff2c311ddfcb17e357f2c78153c91cfe58eaaa3f9612aaf7e584c6adf963b2ad7e58bf1a5f963a76e7e5853582e1b4fcb0b8563f2deef50fcb701f7df2c21dd77cb0c596df2c5ee537cb1e5975f2fd79557cb1e4965f2c2b1517cb15c579f2dea1567cb081b69f2c306d27cb1e1b71f2c2ead47cb1fab61f2c79ad07cb1f877ef2c591d7bcb17876ef2efb953bcb17e376f2ce25d5bcb174f66f2c28d51bcb684d11607d797988ab5e58ba7b5796146a95e5ad40b979613a6a5e58bf9b17963b1685e58fc5be796958ab9e59160b6796177a99e5854eba7962edaa9e58bf6b27968fc689e584fbbc797df52b1e584c3b4796175691e58abdb87962c5aa1e5c332b0796109a81e58567bfb9614ca1754df72c2af5bdcb9e494f72e71e42ff9eee58efa8233b5dcb08016772c24b51dcb0bff7b72c5ffd6dcb1fff6b72f69952dcb1e257372c24954dcb15256372c7f1d0dcb0c277d72c5f9d75cb08176d72c5b5d35cb094f7572c5cbd55cb1daf6572c7ebd15cb0a6f7972c25bd65cb0b6f6972c780525cb09017172c2cb545cb08ad6172c7d4d05cb1d357e72f639579cb16f56e72d96a539cb0b857672c7fd559cb0aaf6672c7abd19cbd4e57a72e539569cb17b9053b7539730c20a76ca72c7855c9cb0c8b5272c7a2d89cb0cd34272c774df1cb08ab5c72c5cad94a1d8e585c2a6396f77ae8e5f63caa396e03ec8e5b2d4a239614eef0e5862cac3962f72d0e58664a43965b9ae0e5f8d8a839618d6c0e58435a039616d6ff6585f5afd962c76df65d330a7d962ebaef65d1b2abd963d5ecf65c332a3d97d2caf7658abdadd96178ad7658462a5d963d8ae765863ca9d961756c765bb91a1d963d1efb658f4daed96130edb658523a6d97c2caeb658fd1aad963c2acb65ca30a2d961916f36584a1acd96612ed3658669a4d962fc6e365845590c8346cb1fa361b2c57d506cb1e157eb2e85957acb94616eb2c322d3acb0a8b76b2c7a2d5acb098b66b2c790d1acb0cd37ab2c5b4d6acb1dd36ab2c5f4d2acb08ab72b2c55cd4acb172b62b2c73cd0acb28f97cb2c7d8d72cb17696cb2c2c8d32cb0c830e947a5970ccaa9658abdb259617568965840dbc596130eb165f5b8b45966cea9165c394b0c63c2cb1df50557685963c2ac1658645a05962d16fe6584c5af99728c2de658669a799613a6ee658be9ab9962f66ce658eb9a39963be6f6658455ad9961166d6658585a599639e6e66598e1a999651f2c665e05088c430ccb162d7d32c78b574cb0b4d47527699617fe9a658bffba9963ffeaa65ccd2b29963f228a658aa3bc9963aceb2658ef3b49963fce9265850bb8996112ea265854bb0996132e826585cbbf19610aebc658fa9b71963a6a9c65d632bb1963f421f66d632c2e1598cb1f674632c3165e8cb17b95a32ed695a8cbf8654a32f6695c8cb175d5232c28d588cbf3a54232c7fd4162df865bddeae197d8f2d865b80fa6197ab4ae8658baeaa1961992c86596e6a2197e362f0658635ac19616d6d06585f5a41962eb6e065861da81961376c0658bdda01963cb2ffa59b3aafe97674adfa58a8ba7e963e6aefa5b5d7abe9616d2cfa58654a3e970e52f7a58f0bade96146ad7a5f9d2a5e96162ee7a5d794a9e971e52c7a58673a1e961552fba584f3aee961662dba58438a6e97d752eba5855eaae96117acba58bf1a2e9769523f2af9d2c29950b49b3a58496b4e9618f293a58b3cb8e9613cea3a58b73b0e96c2de83a58bb4bf69616d2bda58f14b76962b529da584d6bb696b8baada58f65b369613a68da58555bd696e68a1516dad2c77d42a2dd5a59420a56976622e5a5e2d2a9696104a8ca4e2d2fa584634985a5848abe69684beb9a5adce8322bb34bea610f0b66696170ae9a5e402aa697a34ac9a58b7aa2697e94af1a58bdcac697034a2aa8e8d2c2e15234b17ff70d2eba95434b17b960d2c7ddd034b0bff7f52c73dd7d4b1f536f9c77a962ce29ea58f86bba96111a1fccd752fd2959d4be6a56b5263a96131af6a58ac6ada9717e21670eb52c2ffd2d4b1df50bcf79a96efa6a6a58fffb1a963ea686a5d652bea962bc6baa58ef1b6a96174e9aa58ecbbaa962fdeaaa58e9ab2a97f70a8aa58b03bca961756b2a5840db4a96f50a92a5e152b8a962abea2a584fa82e7b854b16714152c581df94b15075e52f8e15b94b0bab4e52c29add94b0b4d11b26b2970f32cca58efa8267b194b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b358b58bacd62d4a4e66d59ac59c5966b0b85459ac24b5e66b0bff599ac5c0da66bbc35499adea15c66ba835519ac7c7d866b0a35419adb985fa6b46c15e9af04d5ba6b0ba34e9ac221dda6b0a87569ac2ead9a6b0c6b469ac5aedea6b1dbb5a9ac23edaa6b09874a9ac2dedca6b1f35529aea9c58a6b0a09429ac5635f26b0c2d5c9ac7535b26b17e34c9ac560dd26b1d83549ac5db5926b0c8f449ac5475e26b15b9589ac26b5a26b1e29489ac5da5c26b1773509acb6cdfa91c1358538a04d6170afe3585ffaf8d63d86de358427a78d63d72ee35a932ab8d613a6ce358459a38d610e6f63598e1ad8d64cb2d6359e84a58d62f22e63585c8a98d611a6c6358ae9a18d61222fa358669ae8d63ba6da358578a68d62ee6ea358525aa8d61896ca358f04a28d63a12f235bbf9ac8d62ed2d2358b9aa48d62b52e235bd01a88d62f6a179ee11aed755046b7bbd7e1ae57541745bc35840db70d614369c358f0dbb0d61756ac358635b30d63cd68c358443bd0d639f6b4358bc3b50d70baa0ba2ca1ae90d5c86b0cc95c1a690d617fec4358bd1a10d76baaf835dfa2a60d3706b0bff6c1aea0d5306b1f1f741ae54242f3da835dfa2b20d62ce28835daeabc0d7e362b03596e6b40d6603a9035bddeb80d7d8f2a03585d1b00d618d680358abdbff563af6bfd58fbdb7f5610d69fd585f5bbf562fb6afd585d5b3f563f568fd58f35bdf561036b7d5858db5f563d3697d5845db9f56130ea7d58a8db1f562bb687d5e9eabef562edabbd59bc6b6f563e869bd58bcebaf56dc22abd58bf1b2f562c4a8bd584c6bcf563c26b3d5b9c5b0ca3a7ab167149eac560dc7ab0a1d51eac587587ab081d41eac5f8dfbab15935eeac264dbbab1d934eeac5895dbab356d56eac28259bab649f46ead623debabfdc106746d756110ed5d5a66282a1b2bab866572eac9d0d0ba9a5d585ffb17563dea179ec2eac2b0df3ab08c35cead069c2ed9d9d58600a67562f46e9d58443aa756190ec9d58543a27561756f1d58fd5ac75618d6d1d5840da47563fb6e1d58b5da87563b76c1d584c3a0756108efed585bdafb563e6aded5e76aa7b562fc6eed58461abb563a9a4aeee76ac59c51dab098d7b6ac26f56dab0c2d6b6ac7c4d2dab0b4d736ac24141411a6d585c2b1b576caa86d5ed6abeb5618b2bad58fb3b7953b5ab1fff4d6af0955d5ab84d5556ac7f7595ab0a3d456ac58f5e5ab15e3596ac778da5ab15a7496ac2e9dc5ab0997516ac765d85ab17cf416ac29bdf9ab0cbf5e6ac5fbdb9ab16bf4e6ac53ddd9ab1d35566aed35599ab160d466ae1e15e9ab94d50b8f6d356104ad4d5baaf9ea1329abc4d5726ac557d49abc2a57dc2713572a120b9ec26afa355f1ab1d675c6ac235db1ab16d74c6ac78dd0f31e8d5d86aaa3563dc6c8d5842ba23563c5ef0d585b7a1e6361ab1fff686ae035521ab15ef706ac285d41ab1d4f606ac5cbd0f3180d5e12abfd563a6abf55d0aab7d5716aa9f558fc8bbd562a8eaf558ef3b3d563fce8f55844bbdd562caeb755bddeb5d56626e9755a091b9d565b9aa7558635b1d56160e87558543bed565a9abb5585e2b6d563cf29b55b7acbad568b22ab55b8b0b2d562b5a4264c5aaf0955e6abbd5559aac7895a6ab1fc749aac309dc6ab081751aac253d86ab1daf41aac31bdfaabd25504776f55784aadd55d6aaa75563a5eed55851fa1e635aaba55566aafa5551aab15797aaac5f1d6aab0be76aaac793d2aab1ecf72aac2f3da4a9a5558b30b1556128e855585e3be556104eb9558653b6556e03e9955bddea9723d2ab879954aac5ebd92abdea544aac55ede2ab177b58aac2eada2ab0a6b48aac23edc2ab150752e46855784aac155ff2aa05562c1a0a3eff2af09557cab51c9772a7795614ee9e55843bb7ce3dcabc255572ad42a59cabc255472ae1e65ecab160d04776d9563ffed655e12aa5956121ae6558453a9956154ec6558f8ba1956192efa558b1bae956139eda5585d7a695615beea558b6faa9562fbeca5584f7a2956187ef2558e9aac9562c1ad255bddea4956626ee255a772a8956104ad5c8e12ac7e8d04ab17ff7e2ac208d78ab94556e2ac5d8d38ab1f17762ac30dd58ab15af662ac237d18ab8b117a2ac2e1568ab0b776a2ac3165852194558400b9156125aa45585ffb11562ffe84558fffbe157c32ab8558f80b6156159298558b64ba1563d92a8558ea3b21562e8e88558ab3bc15616ceb0558babb41563eae9055856bb81563daea055851bb0156126e80558e9bbfe56166ebf95845bb7e56156e9f958b5bbbe562c02af958b96b3e563ea68f958e9abde57e72ab795bddeb5e56e03e9795efd0b9e566ceaa79585c2b1e565082879584abbee5618b2bb958bdcb6e563cb29b95d5cabae563bea0bd6d5cafda55972b15d745cac28d5db29f3958b7aace57fe2ad3958aeba4e56146ae395efd0a8e56170ac395fecaa0e5618b20956fecac2e157b2b9d956ecac5ee412ad9d9584abbb6563ffead958eb4b36562eba8d958bb9bd6563ee6b5958479b565629e695958e79b965619a6a5958b69b165613a685958ee9be6562fa6b9958bd9b6656115699958f85ba6562e56a99584c5b265663868995947cbc6561646b195a940b46562a2a9195844187693c32b092d50cac7e8d832b0bff40cac5ffdfd2bca955f4ac2ab5bd2b1fdd4f4ac2d8ddd2b1e97574ac7b7d9d2b173f474af72542c7df695dd4aada56f50ad695ec22a5a561036e6958471a9a5616fac6958ba6a1a561756fa95dec0944fb752bf1b16d4adb79d352b301d754ae0725552b57710abd72a56125a8a958fd1bca5617feb2958bffb4a57392a92958f56b8a562ac6a2958fcbb0a563fbe8295865fbf2563d7ebc958a9fb7257162299c4ce4ac29c5d92b1fa3564ac2ffd992b17ff464ac7ffde92baee55a4ac55e5a92b1d794a4ac5de5c92b1dc7524ac5f1d892b15e7424ac2f9df12b08d75c4ac593db12b1e4f4c4ac753dd12b1ecf544ac573d912b17cf444ac30bde12b1e2f584ac7d4da12b1d35484ad8515c12b) (ReplayFast.packedGroup 6 0xcb74186c30bdfa1b0a2f5e86c55bdba1b15df4e86c2f95da1bcb755686c29759a1b17234686c2fb5ea1b16a35a86f1915aa1b0bff4a86c73ddca1ba8f55286c5db58a1b151d4286c2a75f21b099d5c86c7a75b21b0cc94c86c2e15d21b0bff5486ed035921b0acb4486c572de21b6e615886c334da21b17d34886c7c7dc21b17735086c2f4d821bbf454086cc075fc1b2dcd5f06c55edbc1b0c6b4f06c2eaddc1b165b5706c556d9c1b175b4706c2c1dec1b081b5b06c22edac1b09874b06e6835cc1b15b95306c7ae58c1b0c8f4306c213df41b1d835d06ef4a5b41b16850bf1668361002ea0d85ffaa8362ed2ca0d85b4a28363f92f20dce06ac8363b06d20d8647a48363ab2e20d8b14a88361102c20d84d4a08362d52fc0d8427af0363c1edc0d864287ce3381b16717606ef4a5581b17e36606c310d181b738b7a06ca5e47d41b40d8496b503617fe940d84d6b90362f3ea40d8400b1036170a840d85ffbe0362d4ab80dc8fab60363e3e980ddfa2ba036603aa80df63cb20365b9a880d8abdbc03618d6b00d85d5b403610d6900d85f5b80362fb6a00d84ddb00362f76800d840dbffd61176bff584c3b7fd63e6a9ff5a98fbbfd63abeaff58f7ab3fd71bea8ff58bb9bdfd63ee6b7f58e79b5fd619a697f58b69b9fd62fa6a7f58469b1fd63b9687f584c5befd63c2abbf58ab2b6fd611029bf584a0bafd61252abf58432b2fd62bda8bf58a9ebcfd7c7eab3f58adcb4fd6191e93f58ec1af7d3c7eb0bff51faef7d587eb1fe341fac760dfbeba1b506476f7d62ce2ddf5ba38a77d62fc6edf5b9c5ab7d63f26cdf59ab6828231beb16717afac2e156beb0bff6afafadd52beb0c8f72fac760d4beb747162fac5f8d0beb15057cfadce2d73eb08936cfac261533eb168574fac282553eb1e0f64fac213d13eb160978fac7ae563eb495d68fac2aa4b8cd91f585c2b87d617fea1f5851ab07d6f0c281f5f09abfbd72a12bef58b0ab7bd7d6ea9ef58eafbbbd63ccaaef58647b3bd745ea8ef58f5cbdbd6109eb6f58598b5bd7f5ea96f58bd8b9bd63bd6a6f585d5b1bd62d7686f58edd97483f5eb16715d7ac5b45b5eb15d94d7ac32e5d5eb0b5b557ac7d6d95eb1fab457ac79ade5eb0c1b597ac7aeda5eb1fbb497ac2825c5eb1f35553868bd61002c2f58538a0bd63ffefcf5a932af3d62ed2dcf584e9a73d61452ecf58494ab3d62a66ccf58459a33d610e6f4f58440ad3d66386d4f58469a53d62ba6e4f58bc8a93d619a6c4f58ee9a13d613c2f8f58525ae3d61896d8f58f04a63d63a12e8f58b9a85ed351eb092d647ac2ffd11eb08fb787ac53ed61eb1cfb687ac2bed21eb7bbd707ac2ead41eb1fab607ac31ad01eb0a6b7fbaefd157eeb0bfb6fbac2eed3eeb1d8777bac56ed5eeb1f1f67bac57751eeb6e617bbaf84d56eeb151d6bbac7a752eeb09ad73bafadd54eeb0c8f63bac760d0eeb179f7dbac7cd576eb17e36dbae542536eb5cef0eaf7add6170aab758adc9b45396eb0b8545bac24b5e6eb0bff59baeaad5a6ebc87549bac30d5c6ebbf4551bac7c7d86eb2b7141bac3165faeb78615ebadb985baeb46c14ebaf84d5daebe57556bac5ae59aeb1e7946bac29e5eaeb17695abac2da5aaeb0c8f4abaca0fc109de57585ffa95d7156ac57584e2a15d7cceaf975e73aae5d611f6d9758e7da65d61756e9758635aa5d6110ec9758ec3a25d61746f175e8baac5d7d06a1d5ee8bac2e1522eb092d70bac2ffd42eb1ec360bac230d02eb084f7f3ac5f8d7ceb1eb96f3ac760d3ceb1769773ac2da55ceb283f0647739d617fe8e758bb6bd9d62f3eb675ca84b59d63abe9675de1ab29d3cceb0b85533ac24b58ceb0bff433ac7db5f4eb0b835d3ac26b5b4eb0c8f4d3ac56e5d4eb0b69553ac7aa45c61ca758600a29d62ce2f2758496ac9d62a3ad2758561a49d6135ae27585d1a89d62d4ac2758443a09d6190efc758f43af1d62c2adc7585d5a71d63f56ec758f35ab1d618cacc758ed5a31d62d76f4758eddad1d62a36d4758ff5a51d63e6ae475d538a91d7d6e2c4758fbaa11d639eaf8758504ae1d61642d8758b58a61d63b9ae8758f20aa1d611821e88e43aed75510eb7bbd783afb1e560eb2dcd683ac31ad20eb086b703ac2fad40eb0c3b603affed500ebc25535a27fed6170abfb5862cb7ed612f29fb58600bbed62ce2afb585ffb3ed7156a8fb585d1bded7846ab7b58662b5ed62f3e97b58eafb9ed63deaa7b5ca84b1ed63e3e87b5980ebeed62af6bbb585d5b6ed610369bb5858dbaed61176abb584c3b2ed73b6a8bb58ac1bced6143ab3b5840eb4ed62fc693b58ba6b8ed64c7aa3b59ab6b0ed6141283b5b24fbf6d62c92bdb5841ab76d63d422ed0cedac2005db6b0b8556dac24b59b6b0bff46daf0955eb6b176d5adacde35ab6b151d4adac5b0dcb6b747152dac213d8b6b1fe342dac760df36b1eb95cdac323db36b7d5b4cdacc70dd36b289d54dae86d5936b09ad44dac2b2de36b15cb58dac334da36b17d348dac5dcdc36b0bd33c84686d61002c1b585c2a06d617fefeb58fffafad62d4adeb58f14a7ad62ed2eeb58bb9abad63ee6ceb58e79a3ad619a6f6b58b69adad62fa6d6b58469a5ad62c16e6b58ee5a9ad63f96c6b584c5a1ad62bdafab58f0aaead62e7adab58ab2a6ad62df2eab5ac0382203556b17c5655ac2095156b0b85795ac2ffd656b1cf7695ac3165256b0bff715ac2f95456b160d615ae50d5056b1d5f7e5aeacd5796b17a36e5ac221d396b0c87765ac2a1d596b1e87665aed755196b0bab7a5ac7ead696b0c6b6a5ac79ad296b0c35725aefd15496b1dab625ac206d096b16bb7c5ac76ed716b08fb6c5ac261d316b151b745ac211d516b0b7b645ac7fad116b1f1f785adea15616b7861685adb985216b46c1705ae02d5416b0ac3605af67542ed980b58b38bfcd6125abf3585ffb7cd62f3e9f358f9abbcd7d6e2af35d538b3cd614128f358ac6bdcd6185ab7358ea6b5cd62fc697358482b9cd79daaa7358f89b1cd62eda8735842abecd62a3abb358f44b6cd6135a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1feb52a6dea158a9bd94d42a6c757df29ba5d55ca6d775439edd94d85ffa653639eee94da360a02d3529b0cc964a6c2ffd129b1cf778a6d1b05629b814d68a6f0535229b169d70a6c2b0d429ba4350eaf705376c9a176cc0a6c2e15fc9b092d5f26c2ffdbc9b1f6d4f26c26b5dc9bf64d5726c7b0d9c9b084f4726c7ae4b249f64d85ffa29336c9b0bff6b26c23ed2c9b1cfb7326c2ead4c9b0c6b6326c55ed0c9b0bfb7d26c221d749b1f876d26c286d349b1d877526c5e8d549b15dd6526ec935149b1d5f7926f9ea42f3db24de76abdf83a49b0b854926c2ffdc49b7bbd5126fb1e5849bb5d54126e3e35f89bc6455e26c2ffdb89b0be54e26c25e5d89b17a35626c768d989b169d4626c5db5e89b1ded5a26c5fb5a89b1cf74a26c3325c89b2dcd5226c31ad889b086b4226c2fadf09b0c3b5c26d9bbdb09bf78d4c26c59c5d09b0bff5426c757d909b179f4426e5425e09b1f1f5826cc075a09b157b4826c2eadc09b081b5026c22ed809b09874026c5f8dff1b15935fc6c264dbf1b356d4fc6c8885df1b0a0957c6c57959f1b649f041a63e3612f2d78cfbc6c230d6f1b42b9433275e36170a978d85ffb9e362f46a78d8ed1b1e372cc2878d8b4ebee362edabb8d8ef6b6e362fda9b8d8e7bbae3618b2ab8d8664b2e365b9a8b8d8635bce3610d6b38d84f5b4e3617d6938db377b8e3617fea38d8bcfb0e361802838d8b38bf637331abd8d980eb76362af69d8d85d5bb6361036ad8d845db3636130e8d8d8bf1bd6362b26b58d84c9b56363b26958d8438b963618e2a58d9ab6b16376ac2858d84e8be6361412b98d8640b6636c93e37e0ccc6c2ffdd31b1f1f54c6e29c5931b950944c6c5635e31b1d5f58c6eda95a31b08c348c6c2d35c31baa6175b8686362e06cc8ce0c6c2ffd031bee8d7f46c2e5d7d1b08b76f46c30bd3d1b096f45887ba363a6aae8defd0b3a37851a8e8dc946bda37351ab68de346b5a37751a968d8abcb9a363bcea68d84a7a2c438d1b1f914346c2f9df51b081745886ea36f77ada8ddaeab2a33351b1e257546c7f9d551b1e4f458872a3784aa8a8db2d4bca37791ab28d8b2bb4a363a5e8b10c946c551dc51b17c75146c309d1621c28d8eb3a0a3611aefc8d8b6ba2c43791b31376e46d048d391b2dcd7646c31ad591b0b077daa7323617fe8c8d8bffbd23784aab48dcc46b52361592948d8ba3b923616cea48d8fabb123615ae848d849bbe236116eb88d8adbb62363a6ad954cc46c5ffdd11baf0d5446efc35911ba6d54446c58fde11b153f5846c5a9da11b1ea74846c2a5dc11b16975046c54dd811b15cf4046c773dfe1b1faf55866fc3617fedf0d8f5fa7c3612deef0d8b9fb5c335e1b0bff6786c5ffd1e1bc2557b86c56fd6e1ba6d5059f75c3617fe970d8bffb9c37161aa70d849fb1c362d4e870d8f53bec36152ebb0d8b4bb6c362a6e9b0d8ae7bac363b9eab0d8437b2c3611be4436c586c2e15e61b0bff5986e9b55a61b17a74986c7e9dc61b0b975186c5e5d861b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4437059f7a737f59aa9cddf66b2737a39a89cd8fffbc7363daeb1cdff66bb333a39b0bff48e6c7ffdc39ba6d550e6ebc35839b1fef40e6c5835d999fecde12a97d237d9bc2556f66c76853d9bd6cd7766e2b355d9b8ecd6766d7d25ed998ecde12a94723ed9b65a95b66d85151621d6cd8fffa5b3617dee6cd850ba9b363daec6cd8ea7a1b362e5ed310fd66c2ffd759b08576d66c5add359b1e2f7566c2dbd559b09bf6566e2c454da98acdf666bcb363b42b2cdc166b4b37831a92cd844bb8b36146ea2cd8f67b0b363b5e8b10c166c7f75f99b09975e66c2cddb99b17cf4e66c29bda621eccd85ffab337e99acccd859ba33374daa1f3efa66c2ffd699bc2556a66ee335299b0ac97266c5d1d499b0b676266c7d5d099b0ad77c66c28ddf119b8cd85c2b633617fe98cdd36aba3375e1aa8cd8f5fb23362f4e88cd8fd3bc336172eb0cd8bcbb4336196e90cd8617b8336145ea0cd84b7b03362ade80cd8aefbfd363bbebf4d8b9fb7d37431a9f4de926bbd36186aaf4de330b3d377e8a8f4d8f8fbdd378c8ab74d8496b5d3617fe974dbc30b9d36dcc2a74df09ab1d37e69a874d8b5cbed363cf2bb4d853cb6d3639ee9b4d8647bad36109eab4da360b2d36efe68b4df5babba23e69b0bff59a6ea535a69b1da349a6c221dc69b0c8751a6c2a1d869b1e8741a6c2eadfa9b1fab5ea6c31adba9b1e6b4ea6c76adda9b081b56a6c5aed9a9b1dbb46a6c23edea9b09875aa6c546daa9b08474aa6c2dedca9b) (ReplayFast.packedGroup 3 0xa82d85ffb20b62ffe882d8fffbc0b784aab02df3e6b40b71cc2902d8b1fb80b63c7ea02d849fb00b62a7e802d8e9fbff362d4ebfcd8f53b7f36152e9fcd8b4bbbf36126eafcd8a9bb3f362b9e8fcd8ee7bdf363f5eb7cd8437b5f3611be97cd866fb6733cf9b0bff53e6c5ffd8f9bcbcd43e6f0f35f79b15795de6c779db79b1f574de6c253dd79b1dcf55e6f2b34145dcbcd85ffa2f362ffef3cd844bacf36146ed3cd8f67a4f363b5ee3cd866fa8f37959a1ddee1e6c2ffd079b17ff7ee6c7ffd7b9bc2556ee6fa7353b9b163f76e6c78fd5b9b093f66e6c54fd1b9b1d3f7ae6c5a9d6b9b1ea76ae6c2a5d2b9b169772e6c24dd4b9b153762e6c573d0b9b1faf7ce6c21bd739b08df6ce6c77bd339b)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [21, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 8 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scStep1C 10 (by decide))⟩⟩, ⟨(sz.scIncC 10 1 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 17 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125)) (b8 : f 8 = true) (b36 : f 36 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b86 : f 86 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b113 : f 113 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 73, 153, 168, 173, 193, 212, 227, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 73 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 227 ||| 2 ^ 251).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h73, h153, h168, h173, h193, h212, h227, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b76 b84 b86 b96 b106 b113 b125
