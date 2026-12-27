import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 84022336846697872777953286) (leaf 84023517546404981246148614))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782145159)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 88520954929301) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 31338833174537) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130304812884133)))) (.fork (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 131404458746027) (leaf 129968307114532419996565670))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416622097)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987412517) (leaf 33538661720085)) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996881045) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715)))))) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 93696104730989123407855654)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926681115943860034904130)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821735768226848834)))) (.fork (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (leaf 128107668906183)) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688525))) (.fork (leaf 59928820162629) (.fork (leaf 59928820162573) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 130306960662733))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 52232104534031) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 139639713815582235803861190))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178579145) (leaf 132505178546321)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 1744981))) (.fork (leaf 64327135158341) (.fork (leaf 48933972254741) (leaf 64327135043605)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 134704470319301))) (.fork (leaf 134704470319253) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 103367511432038939215151174))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 135804250415303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804250415255) (leaf 122609976631447)) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 15772442819) (leaf 15772442787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 110016824881924623630630956)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 132507192107241))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074417) (leaf 141303419347177)))) (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393817)))))) (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8255332459)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 16846315755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4260103)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276517) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4292907)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4489617) (.fork (leaf 4424085) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))) (.fork (leaf 14698266670) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38119047188) (.fork (leaf 38387613732) (leaf 38521847846))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39058980934)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 5210681) (.fork (leaf 5292669) (leaf 5374599)))) (.fork (.fork (leaf 44162933309) (.fork (leaf 5456529) (leaf 44834103871))) (.fork (leaf 5472915) (.fork (leaf 45505274433) (leaf 45639508545))))) (.fork (.fork (.fork (leaf 46310679107) (leaf 46444913219)) (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 47787254343)))) (.fork (.fork (leaf 47921488455) (.fork (leaf 48592659017) (leaf 5931723))) (.fork (leaf 5939787) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa929554cc0a4110d32a984d187bf43da53ca9848282a4a5953080104b6856942b6938a98ec685a5418021d8d17144fca62aca16409794c30042ada08d505aa857042f3a29489194c27342b9a24089694c2acc2de53529853d879ec725317eb050d8211c110e20289f14c5a545c5333711b14c2d942c812629853d879ec2fd60a1b04238221c40812c2984d887a0268530a1b0f3d490a62e8a38298eec82f643ced3029850d85b6a40530a831a208320a5f931de5044a4df262ada34b10b8c8e72475920cdd044a85e742c3935c98ec6897263cca16949ce4c3004696217191d64822542c6a17c106508590275930c010ab682f942fca3cc98b0e87aa42c8134c985a28238c3ffe15d30ee98278a41931ef1066d87b6c2fd6161b0bcd8766c644208890fd8833c25a930c010ab6832a4115229498b0e833a42c8121498fff821cc2ce61e33045987dac2e5637890f3648926180234b10b8c87da4155216409c24c7a043c421f909824c7ddc197a0b9e9fc4c235c157a16369bc4c5bc411c61fff0656822b447130c090be68278a5b130beb060d8786c2fd60a1b048d85c1c148e160710204da26127a083d0b0e4ea26400216409544c22b464113289865a8810245131e6d1e44c59b42de20c511b848294271130beb060d85fac1436158705238f1826e131e490ac48302276130c071f388286c10b632209e84c561c2ec52d09860085e6c10b617eb050d87a6c18363e0985788b826166216409b04c5fac2f3526098fff87cb42e5a32098b788238c3ffe0bcd0ee689026181209e30b7982acc15d5200985a285b243ffd2ff18ee68278a6fe335f106788d5c41762179b156085fac2b0e3c609af8c7a6c173617eb048d8211c3f0e3c609f78c30042ada34b104d0833a455e32261064a4cbc62d6a0b65064a8283469e30ce30fff876b46d4128f18ba2855b417b234b10b8c8320c3d523ab09db8c5c4c56e30c5304f14cdc62ada0a950b4a8305444c135718f78833c415e20bb11c604c5c63d3621718638833c27ce30c010f7887fec180e16070bf58286c12361e9b042d8786c19e20af1049882cc440e3088905d8859025f63156d066d85c1c43613bb1860087fec2c0e17eb048d87a6c19b61e1b057885c6463631dc10b20486c615060c831a5885c643b3a3ab1866e8587255630c010f4d8336c19e216a11a58c5d1417b20b189c58c2c4c18f928b18bf58286c3d360a7b042d82a5464421ea106784acc6152a1695064182a0c11ba159d0b0e494c618021707044385fac14360beb0bcd8566c3cf635d09d18c30043ff60c070b0385fac1436091b0f4d829ec10b61e1b1ae8480c61802084705238791c2fd60a1b048d87a6c14f60c1b052d8d7462d2a164119108f34253a317eb0b834c746180215870bc387e1c2fd6161b048d82fac12f60b9b1bc04f34617820af09668c30042b361e7b1c68c33c43d420a949868c5c1c110e17eb050d87fec108e0b871a104ad462b9a09cd11a8c3024155a09e296a8c5bc4168a1fff066482b24181131518f66889443cda0d2b069982f2c3f5608750b21831f244a31fff0f66879b43f2a224106954e1463c661f6a9428c2a0c60a31dd505ea82c327f230c010f78834c43c6223209dc8c55b45cc20ce299c8c30043de2084705238791c2fd60a1b048d87a6c18360a5b11484ba462ada1f630bb18228c154634910b0e48a4619e20af11d10859026923156d067182e7411860913042385fac3d360a7b06788243419292b118ab68338c3ffe088d1dd08c3845bc20aef0f4682c7c2ede34e1065a87d8c2ec632e1045182a8c4022161d05ce8230c2d2a0913053d8c0462fd608469008c30043ff60c070b0385fac1436091b0f4d8216c3c3628a096f0c5dbc18020cb519708fc843d361d9b0bf58586c17d6097b0b2082d942d2932e186388205419e22b81054a4d3863f0e2aa1048d831c4470130e18ba287c946442179b042d8296c2fd60a1b048d85c1c180e1e471bd04d5863ff60c070bf58286c2b0e0a4712104f98640c2156c9730c7d8c2ec608a305518244c1186161c9130c75942c393c618ab68338c3ec61763066185b0c60c339410489481863ec617630b6189b026f432041065a85dba774317450fff828cc194a3e01058f87a344a420aee9cd0c5fac5343179b19104c6862ada1f630bb185b0c768136a1847a82bd42b26092c9550c30042b0e1f870bf58246c17d6179b05cd8a2865c4216409850c3094170a0c089f90c30043de20cf1057887ec412620b311190c22242c82085b1a90c286c1835252184238ab042fd61fb10f4d833c27c43094505524b8863de20cf105788e8862c622a218fd88222264431ef10ba287b24139208889a10ca30419c524218fb185d8c198636c09810c338c3ff60c070bf58286c2e0e1587052385c0c3ec617630661883026b830ce30b838221c2fd60a1b0ffd8211c170e2b409b60c228c122526c185518587275831e7d0b0e4ab063de208470f2385fac12361e9b052d8a5027183093104444a3062ec63f411060c7d4c12253f418ab687d8c2ec608c31da0c7d742c392b418fb18cd067a82234184c98244a7a83156d0fb185d8c133a39418f918587252830889049882bc2428308e30fff87f2c3ed61df51d20c5cb413c52a41842682a52648309ad0464489061a660aca9e20c27f42c392c418bf587a6a6883156d0671879f42afa38809820c7cb41811204185418f60419052f818bd8822226f031641057882f042d292b818ecd8586c12f5238185cd833c27b0309fd0ab68338c2c3a167d0efe8244a63031dfd10c0c55f412253e818afe858725d030b45046c8c2024d03156d069e830f42c3932818ab68338c15060c8304be875f47103161d0f7e8244a61030b4504c2831a418b12f01840085bc42ffe0c6f060f8777c720123018600855b411520ca91c0049406123616069c80c7a0418120b331080c5ccc15e53e018ba28338c3fa60c3304894e8061802156d0b8c82c6411520ca905b485da47003161d1400c5904600316071000c246c3c35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa90f6e87a64154a16d30f1a4d7562e8a156d146a85c0c190622d504f68eb542dd2094505ac4eb5613ba1e0d13bc8209a45ab156d0b0e85b0c7b8a0c0d0506878d251ab1745186ac7764104d20d5842385fac2b0e3e609baacd58419c5275586718915452aa1ffb0bf58561c3ec6176306618328c122529559af8829c419e12155862887fa45cab0a730b998782a4cab1f6b188c878cc19c2087311fc8314258ab156d04748a9a248ab0847052385fac1436158706038f3e25f2b0c010f7885d142ada1e25059287c94538a15610eb082d8412ce08e704c082e04594a17c713d28fee46a2a15870bc385fac2c360d3b0b5d8211c3db617191a5888c5411d2161d0b54830e414e21d7906518bb92462b33651d0a8cf942e0535158ab687d8c2ec63c610b618211c2c3a17eb0b6e8336c69613a1586718561c3b0e17870bf58206c2c360d3b042385d6c10761edb051c8244c2e3220391582859f43f5133e58ab68c6842b0e17870bf58586c3eb61edb1a58833742ffa1ee89772c55b419c63cf90ac385e1c2fd6161b0afd8211c3db609131a58823a42c3a167d0b8182a0c3baa0bd50f51829c43e1933659e308561c3b0e17870bf58206c2c361f5b0f1d834ec3e8e175b0f6d828e42e3234b1101c8d19417fa1efd0f744d1962ada170305ac876743dd21fa90f56891e25f4b09e31c28824aa4f4b156d067187fec100e0c070bf58206c14360cdb0ac38236c12760a471a5887d8c2ec616dd06618244c19461f5305ac87ba2594b09e91b9287fec2fd60b5b0fed8561c3ec609c31c124dc966be23e610ac38761c2fd6081b069d85aec108e175b041d8b0941a4e32250651829c44c493625845a880a24c4b08f10ebc85cc41871322586718244c784b2b0504134b0962f720a39101c8e096104e28258ab6856642f321d9d0bd44bf1614161e0b0f1985ccc3ed6164b11e2cd32418493dc58ab687ffc3b5a1e7d0ace8bde2538b156d067188a1462f232210bcd8216c14b617eb050d8246c2e0e0c070f238f1843b7a0bbd0b814c3162ffe0cbf0eb3829bc127e317911a28fe14448a322091a2c30042e8a0ce3065285f4c1066091304238291c3c8e17eb050d8246c3d360c1b052d8efa2448b085b052d8286c12360c07195c4e1163ff63bb10bf58aac2408b0a1b0acd4fe167ce23ee897c2c5ffc570a09f7045e87dda570b17ff065e85af4133d3d858600855b43d361d9b0bf58586c17d61edb1a5885c646d0b1f6904748f322750b0a1b06034aa166ff20b869942cb1043ff522858ab68338c170631790fb1492163ef2098506124a21619b61e1b1124482163ffe0cad06a44bc162e8a0ca512908f802760b0a711a824ac167a0a17449982c29ec734238189e82c75f4190a17989a82c5d142b4616450ebc82a94160a0c389f02c7ffc2cda0cad13fc4981619c61ffb06038c0842fd60a1b0ac38291c2ec61f63045188d02600b0bdd19ec480161036099a9ffcc7bb43bba0c189bfcc286c110d27f98fff879b45512166c99fcc76a4177123f9840085bc4162209110f40858cc16661e330b99821cc15e60a51137cc2b8418113af98fea8eea414f532f985b282cc411e93cf98ab685d8c4af21f62927cc34cc11d538f9865a8ca24152a17e512984fde663420c8297bcc24b43ee93779865a8320a4ef317450ab6858742f52159905cc828941806247892bcc5b0c2d46161c94bcc206c3cb5317986008561c3f0e17eb048d82fac2f360b9b19108efa244f30c010f7885d443ea208f0923cc338c2e061d7d048987c8c3da53fb98b838221c2fd60a1b042382e1c78c133b98bcd8296c2fd6091b0ac38791c772139b98ab685a54152a08150ff2894c42c3a159d05414eae62d6a35291aac4cae63c8e3c60915cc55b42d2a0a950eb28d6a24973179b16848a2e62fd63170985cc89a42e1920b985988cbc411e12f3985418dce619061e7d1e204ece63de20ce30466833341a193d398ba2827643bb217d90f9282294104e1ef106718c0e4119a0acd0484832d4647332e10ef28b56414f617eb064d833ec13220834981cc203c57b1203984e185cc43ec615b90ec38206c19752bd9902c8a36267b31ddd0f7648f663b8617929eecc27543daa095d0af2497661002092b0b95878cc116616330b398214418a20ce105d087a0265b31fe505e18587279b316f105a28238c2bf21df906124a36618021ef1065a8b56465c20a7b04bd85fac2c360beb0bcd8766c45212d59865a88ea26ab316b512acc55b42d2a0a9504b28d6a242b31fff0b9a8257a5cb309130ae1820b42f253a598ab68338c3cfa157d0b0e8244c3d5a32a8922cc32b418113859851685e4a50b316290ff44c16618221f88902cc30043de217510468828242ada1fff05788266c3b360b9b040d8586c12361efb0bfd825ec3f0e2e910fab87a34132e28991a78875942c3a1fe5065a82a5249330cb51c4ccf0642ad928998b5a8972261330ce3065a88c644a62203118e887d8c68423341058148c662fca0a9504bd8586c3b3621709c8cc59cc1166172a988cc20043ed60ceb0f1985ccc10e60b33042882944122231e89e0cc5a54152a1d65120cc2f942c3938198600829ec12f617eb0b0d82fac2f361d9b1df4cd5c47c112be98400833cc15e61e330b99821cc16660c5114f4c2e8463d31fa10f40487a62f6a16649f74ce2246be20c011bf88f82275d3164b06124aba63bca17149974c7e742c3922e9840085bc412560b2b0b95878cc2e6608b30b19833cc3ee616730ab8875c414920c09056882a2470912d6999108d5a66ae23f2092b4c55b4535238a894b4c211c110e328090b4c5ffc17561d6b0fee8298a4cd31efb0bfd8d3c254d317191934c32a42c3922698b6e8587278d316f1047188ca43ffd24698ab6820d4146a1edd1a208587412ca1f549bd4c2b6c4f53081b041d4eea62fd60cfa95d4c32d44c5223a98ef282a527b5334b116d4cb5242e3135a98ff2858724b53089d063e4e6a615c20a5094d4c79ec2af60a1b048d8221c13b621b09354c21f41486) (ReplayFast.packedGroup 6 0x16cb0455879ac3fe60acb0b358782c3ad62243116185ca43d021d6d05ee82a74193a169d0688830642cc61e550f3485c842e460bad0429857524587080104b68238c3ffe0d290b6087bb43bba0c190aae8598c3e860b130ee687952568739fd0b784cd0e10020ce118414f50e12da0a510439829cc3c6617330b19822ac3c1634431121824a474871eed0eee855a41831224384b68bdf45887263d1dbe4d10e10021e81179e878a417ba2f7c9021c5b5c5f053f83951a8e5f25f070c0f050789e0e180217450bff85f9c104e17f70f0782c3c2e1e088f04878203c196a1de50bfe827644aba26810ffd8581c4cba17eb048d85a4414f61e1b1b1487c5261070ae11c018ec0c1a221e81190e89f72760708010b788238c3ffe25d915f483144181208730656878cc14da16330ef985b2c3ed61d950ee687a0413aa1ed504f182c843ca620849c01c5bc412da1fff05d08e5f43b22093312ec8afa41a660c090ba587b2c195a0a6d0eca8f76273fb1fa11cbe858cc12660b330f19834cc2e6608730f798352c1996092b0bd5878ac15e608cb0675821442e223f7d98ee830225efb0a51172a828624efb0bdd050c4edf617ba1eec95bec3004178217c105dc4f5f619c61f630bb182b0c6d81397d94f48200252fb080105d087fa47cfb092106284b9f6100216f104b6858cc19e608ab0f40830243dda0ba10f08855a442a9287d853d825ec2fd6161b05f585e6c3b363bbd99108faf2577b0beb060d85fac14361e9b042d896f664420cf09cdecc8f419c529bd8fff833dc3d1a0bf69f5ec30043de20cf1057887ec418e208890b1885902797b1fff04cb87a343ead24bd867187d8c2ec608c31b60482f62b0e39a11a704bcf61002096d13ee821cc14e61e330b99858cc11561e0b0f4087bb43c52263c989ec30043de217510468828244cd1263d84b6828642cba1fe8991ec7d4c19a60d0c9e1ec33ac69912c3d8ee882e22687b1d651f40490f63bfa0c830b8385fac3af60cfb04ca8d7726fbb0c850ecc49f76100216f105288314419c20ae10b888e4026bbb1ead0fea497763cca2ae89ceec29ec53bb1de50f8a4c77612da08e30bff87ffc179a0ae105368214441ba1e95042a82954113a0c7d0b3282b8c191a16ac906ec2d1412da08e30fff822b42daa09e3042a82954120a089d10f482e224abb2d59172e8c47252bb17eb0ffd4c5764d022d5915d48b97614f6365d98088f8024cbb080706038206c14360afb05bd826541869345d847187ffc3cda166d1bc48de74155a2ff11f4e4de762de208e30fff830242f9a1d890ac48278c10a2165304a98224414b20be91a564fa762de209f10f2487b8410a13a9d840085bc41256172b0f19822cc2c660cf30b3987a04181208e105284fc7615062f1d8fbd8206c3e0d271d8489877f411052b1d840087ffc2c661f6b0f408d32419c21e6d1c8c82942623b2ba9108ecb5643ff62e1d8bf5829ea6c3b0a5106288338447f12a1d8bfe8dde2643b2a350439488762ada0ce30b618330c7101241d867187d8c2ec631a1066187d4c180e37ed848989fb614360a469df6c56445ada29ed11f6c561c2f0e17eb0b0d82fac3ff629ac94f6c30043de21745067187d8c63421ffb04038e1142fd6081b05928272419b617070efd85c64696216a104d08f13416ea3051058682a0c119a0a9919d6898125adb366d0ffd85fac16b60cdb0ac385c643ec609c31a964d9b62ada31a10ec385e1c1036161b0f7d87b6c2e3234b1066e858742d86179d1bd68203c62f137ad8f788338c3e9a0ccd0fba4ceb6635a31a10ac385e1c2fd6161b05f58a6b63db63da898d6c30043ff617eb0b8d8336c14f608111a5885e6413420c03054a832ba695b0b450b1982ccc3c6617330625833ac47892f2d85be85c0c2e0e08870bf58286c17d63d2d8ffd85b6c7b51352d8b6187ea24a5b156d05ad8336c2e0e17190b81876743f51362d98468b3d47c9a2dcd16168203c6b1a204c9616c55b4101e318d11c68d6342fd6081b0ffd859ec3b0e161d0fb185d8c15ba1775064a832ba5b9b2f751a668bb34634217870b0d825ec51320cae9766c7fec2fd60b5b0ac387d8c2d8617a904078b33616fa1d989a66c5d14729a1ffb040385fac10361dbb058385c1c2b0e318d0efd82a943ec60b710b6182dd42efa28509ca6cc6843b0e081b11c68203a7c9b328d11268f13463421f87048d82e6c4899224d9c268f1363ff617eb0f4d8913618e208f09c26c203c6b1a338d1026c2df42e061f07040d85d6c107617a90ecc4ce36521a238d8f8d85d6c10762e8c9ac6c5b0c12fa1f63154285c0a631b171b05ad87f6c5d1b081114124da36685208869346c300416b20ca10eac4ca361802164105f58786c2fd6091b0ac38581c7cc1308d859888dd459ea24f514fa88434101e0b7d1d06830043ff627f50bf585f043fb615989486c206c3b0e3e609086c30042b82080f05be89fd4741b39f506418f9843b0e17870fc38206c2c36091b0f7d85fec12f60b9b105c832ba6feb169d062a49fd63ff617eb0f4d85bec17f6158704788d3c42c1a17629cfacf1042ad929f58ab685b0c2eca1e7d0ece825f43ec61d87040d8346c3e360a110fe04b3d62e8a34f58eec8203a49eb0c010b818203c5eea179904e0876625eeb1fdb041d85fac10361ffb0ec38c68246eb1707044385fac14361ffb1cbac2e1c7cc129758bf587a6c42eb0a7104784f9d65f2a2675047388a124ceb17450ab68338c4b6a1dbd05de8259c50ea17031c3ac7764161d28758b838221c2fd60a1b0bcd8566c5ad127b585058582c3c660d330f8585a2c10721f389adac78cc189525b5860087bc42e8a3f850ab08758416c2176104c082e042c1227551baa8d7c47f720cf1057885cc441aa3c610ac38761c170e17870bf58206c1436161b0fad878ec19f61e070fa385d6c10761efb0bfd85eec3db63235186a8f092746b1e81151ac78cc2c65323586718244c11461dfd121a4d0d63c0a0c24921ac5d142ada0ce31aea82f642e3234b10b81876742c3a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb12964c5ee3de217450ab68338c49d63d5b05ec8baec3ff20c050453820dc3e5e086f0ab7826bc2d1e39bb05b48205469620cdb04ed85fac12361e3b0ffd855ec3ab2343d064a4e6ee1802164105f585fac14f62d58975dcc06c1802156d1e5d87f243b8e2ccb15454f2ee4976255d04b38a22a497708e71c5dca1f45ab128bb86008ec247de23aea9f9dc20042ada25db1b8587a042c6609330f19834cc10e61fb313ee831441122161104248df6c5936285b17ed82af41a7a0c3d0bbb87bdc3bee0cd704bb85f1c2c3a1de50bfe832d44cb92fdb865789e6a6fb717451aed8db6c45563d5b12758c52c489634ca9aedc5ffc43b525db8bff8208478b63edb10edc2f7c7c353edb8ba28cb6c6db709a7064b87dbc3c6e2e6a996dc8aac49d63d5b060087bc42e8a0bd91f958229c106e1f2f0437855bc3c1209af0b478a26c101d235b915582a7a7ab71d771a154b56e12da08e30fff8344418a208730f1985b2c11561f6b0f768278c2dca08ad047e8575278b72c9b102d8a16a68b7080105288308410a1285b8bff8e72c133d205b9bcd832bc157a1d769bcdcc66c4f37156d04d38325c3ede1e370f4f8767c3eee089f051e82cf47515319b8ab682af41a7a0c3d0bbb87bdc3bee0cd714de85f1c3bce3a8a964dc5ffc17be16f7055e82a7a51373a01066d82b6c3db609db0bf58206c2c36091b05f587fec3df617fb0ecd855ec2c8220b9115c4c46e2e06211b8ebe8244a7c3717450bff832fc3ace1e5705db829bc143e093f04fb85e3c2e1e1ed9140dcd1ac7401301b860087bc42ada1da505d285a9c2dde0c95053d825ec2fd6161b0bcd8766c644229eb8578833c412622a209f75c55b4696217190bb48c9a275d716411575c2fac183617eb050d87a6c10b62d689275c30042ada084106208295c16ae09970ef387f9c44f21e9b04cd8766c2fd6081b0b0d87fec627a1edb0eb28d2c47cd717690b0e4b9ae3d3e1d9f0fbb8263c195e0a9f05ec8d1ac74020a0e9a35c5d1419b61edb106485fac2c3609c905f585e6c3b363ebc9dd5c34ec2d760c390abc48eae2ada17ff065f8759c3cae0bb705378287c17be093f0faf877947612287d15784aaae2af6091b04ed48aae3de20ce3046682b34171e38ab865a85ff43bca3af916ac4fcae2e8a244b1a1582f644a562ccb0600855b4577a2a8b0fe4888aa4a570c010ab687694174a16ef040f8347c3d1e0c951782879ec6ff22a1c9115c30044f062c2b845485902685717450bbb87bdc3bee0cd704bb827644ab92fcb8b78825ac3ad61e330b99833cc14e60a51062882b844b971e1106044e72e2ffe1d670f2b829bc17be09f70f9e8d62a4d970b45047187d143c0a16791e65c248c13c52ccb8fd88d32e18021ef10ab68b56414f6097b0abd85fac2c36091b0bcd8766c13b6322104448d2c415e20829049885bbc51b1314b8f7885d1419c61ff906028203c2d1e1dd90bfe8b56416b20a7b0bf5878ea48970c010ba285ffc2f021f8104b38759c11ce09a7041385f1c157a1dd912ae4f62e660a3b091c4c4d62e2ada17ff065f82edc143e093f04fb87d7c133e1e3d1d45cec242c392a8b8ba285c6441921edb04e48586c3b360cf09c45c5fac19b5288b8baf8cc145ab1208b866d85fac2d752f0b855e895726e1708010f40821842c661e3304d948c2e168a174504b68238c2ffe16f910218f3cc2d061e8304c18760c3ece087704b78247c107e0b3f045f8567c3f1e16cf0eec897cc3f42397d0b19878cc3ce60a8b04b58598c2fd20cb90f9c85814106125f39b7985844196a1de50bfe895744cba26809b79c314414e617330eb58598c45e715dd12ae4f3ce12da31231d718338415c2245319998facc125232731ab98314410e60a730f1985ccc11561e0b1d214d5ce100216f104b6824843c220c09067982bcc3c661733050582aac7ff13273840085bc4168a096d0f40858cc12660cb30f19834cc1566087305058312c12d61fb30f558314411221eed0b2487774184a0c19059c855742cc53eb38400825b46c660c51159987a042c6609330659878cc1a660ab30f398282c1516096b060587aac1062263d177187bb2566729330b784ccce100216f11ea987a047866363306288a4ce52fa1e110505830245c671e3306794d8ce10e60a730f1985ccc5cfa1e0b13be4f0ce100216f104b68238c3ffe28d315f483144181208730639829cc3c660d330b99877cc3e961e6b0ff982b2c3c161d6b0f4a85ca43ada0bdd054e832742d3a0c190b3187e543cd20d210b9182eb414a60d489469c20042de209210f088302419e61e330bf98282c2e520bdd060c4f54e2de20b450fff858cc16661e330b99821cc3b160c4b049582bcc18a20c090f248592414da0c250ee68341248a716f10ba285ffc1742397d0ec8858cc12660b330f99832cc57d21e33069985ccc11660ab30604879cc14160a8b0625825ac3ae60bf3060585d2c2b560ceb064587aac106209e512898333c3d9e0acf04a78575c2c9e1e27040b85d3c119e0d4f0eec895746a273b0913404944e168a096d04718bb8c3dda1ddd1bf1857a46826166305918588c107209e30f02822e268270b45047187e8c16721e430eae830943ca609e29bf1c2d1412da08e30fff8206412d2155d041c876c42cc617390f2187d1413c60aad06a44bb8e12da1d6d04948ee8a75c716f105a2825b411c61fff135182e843f42397d0b19824cc16660cb30f19834cc2e660ab30439879cc14160a8b0ec58312c1a960ccb049585eac12d61fb306058232c19d61eab042887a54112209f10f248592410620a6d06128773413c60d0514d18d68c3ada3ba385ee8350c10320cb90b31821e43ad135a38bff8599418fa0c5494d1c25b42fd23923059c87bb42c4616629351c200412da0a510439831cc14e61e33069985ccc2c661f4b045582b2c2cd61e0b0eb587a54448639230f7687774183215690f40878a44585392384b6832746fe931238400825b411c61fff19a18ad0c7a860a510439831cc14e61e33069985ccc2c66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb0b83822d41505392f9f1783142525f088905d885dc2425f301104894f8be3ffe08730b39878cc11660cf30b95885242cd93c2f8b838221c2fd60a1b0bcd8566c6ad1302f8f8389ea43b313fcf84168770c7bce23d893e7c20b447b13bcf9a3585c62579f0cdb056d85fac103615db041d832643b3139cf85be85ad4150531cf847083022439f08010eb889b3c3e821f909367c5bc43ae21571056888b3e18920c089e67c5bc415121ee09a67c7ffc14e60b2b1e444a33e3de2088906488f53a7e9f08010b78875c42ae22c8f0f108865a669f1e6d1e27859b27a9f1ef10ba2855b417d6179b0f1d87fec11122d490b0e879142bfa17589d27c25b411c61e8304c18798a789f1fff0ae68273451ed244f857182bf2709f161d1427c7fec180e17eb050d85c1c148e3e0104414ee3e2d76177895c7c5d642d22164091c7c32ec2c3a15a91bbb4d63e7c42091292c7c55b411061f031f0082cf4482d3e8f864c85e625d1f156d04de8587452ba09069547c75f4128e17929147c5ff42eb13c8f9f0082a92591f1d7111cb855c2491f174506718211c3e8e3e011f87c244c3bfa1ead0b2287b4a761f0ce31f0089c72661f1fff04b58cbdc3ad52d0f847187ffc3d9a1e6d049582cac3c6617330fb5875ac12c615631507c588c641f164304f14883e7c0220409e07c7ffc165a0ae50efa4903e3ff616070bf58246c5109200f8ab68338c3b7a0bbd0f8149fde2ffe099f0faf85934739623aa9efbc7bc42e1209a704268912a73ef084d17854a7de17d60c1b0f0d85fac1436091b0b838291c2c0e3280997bc78cc2e660b2b0f36859b4179a1dcd147bc5bc411c61fff067987dac46a1377785e182ee24eef388b05f54edde2de20a51062882b843c920c0896bbc5e34503535779f0085ff45a6e170294bbcb9dc3ffd31778f36859b43b9a3a40973bc79b44c12166c933bc58cc3c66096a953bc5d143ff60c070bf58286c3b76085b1c3bcc884154928778ab68338c133a09930be14bede108e1e470bf58246c3d360a5b191087dc27b6f16f1047187ffc11560aab0f1985ccc12560af306758dade3cda166d05e68773446a132b78b9a87ffa456f0ad905a24f2de2ffe0a0b0ed587fa4183209290bee4c2de6d821d62905bc5bc43de21fff0b6682f343f120c09042482222466f1ead0f694f4de2e6a1f1e969bc7bc42e8a0ce30ebe8244c128a0aa5044285a6411121e9105ac4e8de2e6a15a6951bc7ffc2e6a1f9e911bc7ffc2e6a08f6961bcc75c7c093437860d890de4fda3e009c1bc24ac16561e330b99858cc19e61f7313ebc20042de21d710ab887b442ba2259696ebc5c44742d35d785a185ca24baf2d5b0f404e75e133a161c94ebc79142eb131d7840085bc41256172b0f19822cc2c660cf30b398294418a20ce1057085c441a220c0905eb834bc3d013f57840085bc411560aab0f55878cc2e660ab3043982bcc19660c510604878443d013157932b87ce242af0a0b0ed5898f42fba0a18932bc34cc2d153a5785e68773464af0c0904f18341458af1f8506124d15e100216f104718278c695a1f6b057587a043c660ab3043985bcc4b960c5091cbc20042de209d10b688965e3d0216b106044a65e12da2c43050c4865e3f220a8905184ba5e3b9a0a929b4bc31143c8a3a978444828e43e6215b8914bc211c65113c97868887a02592f080104b685f247c2d389784b6830643fd2171d0b944fc5e2ada1f75047a826742e621fc2958bc2d143c861e0505494f45e168a0ad9057b4d45e168a0ad9046b4e45e3e560ab304a54c45e18a20d1113ee4f85e1002096d05e487fa411ad3a1786888ea72542f17fd110b4c85e1a5a0a6c910bc22d43e053c17849d8206c188d341784898905e2c3a3a8505234a05e2ada1707044385fac14361ffb0f3d858743fca171499f3cfc743ea923e78bf582faa7bcf0b470b7a8286c13f525e78ba282ff4128a170305528321c2c361fba9b73c22d419a926e786428244a75cf157d1bf64ab9e48ce30e712738a39c2e6e16ef1dd34939e106e1f2f1dd34a39e7ece23669873c34dc19de3ba69fb3c5d1413b21f25051387a3c3dae2b8704c748d9e5ace34671dd34b59e19c61ed70adb831dc3c6e28990b5a829ec3cf617eb050d8211c110e3e01064182a0c17fa21809a33cc06c3edd2467860087bc42ea21f510b4b8265c192e08f115c08a262774f174514a38269c3d3e1d9f04c7832bc113e1f1f04ec8ec245e0a3ca70592892e44a422d690acd8286c110e36249e53c30042e8a156d1813879f42afa161d0afe8989c2fd61e9b0b7d85c1c150e094716b48320c3f86085b125c855543aaa0a1b0f1285bd418363cc717044989e2e8a0ce30bcd8211c64422d6904898566c128a0a1b0bdd82a92604f156d1ae385fac2f36084716b48266c2b36081b050d8351c110e32c69ae3c55b43d36170704a38b5a42e060a5b0afe8246c2c3a1e471ea34ab1e12361e469963c5c0c7a8e3e809e63c55b43f360c5b052d8206c2c36091b049d85f6c3c8e3d470b0e857f44d1a170305be822627a8f0ce30f3e85c0c17fa2e589ca3c30b43f1129478f7885d14508e170904b38239c3b4e17a705138a26413b20a7b0bf587fec108e3e011d5c4a11e7f0e33869823c5fac3ff635289fc3c5d1413b21f250b478763c570f381916034ce1e18021ef10ba28338c6e0e39070ffc83014135e16af0b478a26414f61e7b04bd85fac1436161b05f5878ec110e1d9b17838590416620af106528a8725e0f17fd13464dc1e2ada0ce30ede82ef42ebe0c5f144c85ad43cf637f90f814e41e4aba0cdf0f2f8a1f451313e07860085ad450fa35590b4a82a542c0e1565040a8ea22580f158f144c8763a480f0a7b0bf587fec108e3e011a944ffee2b2a230b0bff8fcec3c823c5b1efd88d6c17bd3dfb8ba285ffc45f61d670f2b82edc14de0a1f04fb8267c2f1e1ed91a3582c642ed223aa917dc5d1462f609a7064b87dbc3c6e1e9f0ecf87ddc131e0caf044f82f641802281b1a358bc1469620b690b2085ff417d6) (ReplayFast.packedGroup 6 0x1707052388102e6c30a4d3eb08221c14363974beb0d998419055d618b1f8293446ea0c833330830043ff616070bf58246c3d360a7b0ac38786c3ec61695054a82d942eea16410f50823c2ccc331a10bc38586c12f63898b530c75f412fa27deb930c55f43cfa27deb130c30042ada0aa90b548a522d8c335c11fdc8c344509d54618ab68211c148e17eb050d85c1c180e3ac105415418615a22c28b030c25b411c60a0b0485878cc116608ab0fb582dac13c6156304b18290c1a461eecb9d0c2cd4725d53a185fe87562c7432fc505a250e863dda09e3055585ccc19d54da184b6824ac737e0b2ab2d0c5bc4168a08e30fff825243f0a2fa5063654686170a1d68b0d0c8014197541a18400825b411c61fff35a095c8415da1e830ac182d9c12ae0b6d04768e93c50fe096b0ab5875ac14320c190f19834cc2e661633067982ecc3fe60bcb05398592c165672812d40857343d9a1e810f70824842f215721840085bc412da1fff289082a041aa20b510f00930842ad60b6b0699822cc3fe60b4b05e58242c14326c210b3a829d42d3a1ecd053254486100216f12a10829842cc216012610875ac2e663abeb310c2d1412da1eed049483414184a17850ec2875a2c4430b4504718278c108a3434b610c250c6bad4c218ab18250cdf01542184b69f904c0421e330505825ac183209630aae9a202c04308e30b19833cc139608ab0fb59cb04f78215633da08c83af783080104b687ffc2ad61d6b05b5834cc2e6608b305d982f2c14e60b2b0485831b414320c19276087a042ad209213e8087bb41286169d0f3a8f33c2f214ec184008238c3ffe0cc10b60831d43cea15b50b218e902e58308010b7882d1412da08e30fff85734139a0c0904f187e14f682156b0eb582dac1a661733045982e2c2c96090b06128286418320d050494878a4577e1eecbda0c258c2c466880b5a0c2d1411c61fff0bdb8b25c1416160b0f058242c3c660d330b99822cc3ed60b8b0b2582cac16d609630ab18590c16864e80bf20c20042de20b4504b68238c3ffe1ea50ad28587c1a02176d37c0825ac2ad61d6b05b5878cc1a6617330459833cc3ed61ff305e58592c12160a190b9482d0c2cea08750f44834e4139a6300b7c0c2d1411c61fff04b18558c2c860b4332c085ca414320a0b0b058782c3c660d330b9987dac1716164b059593a02cb030b45047187ffc2fe61ff30405878cc1a6617330fb58292c1a56178b2740c278c14a60c530612831b42b9a0d04ad40c2004198216c10b3a5ca06100216f105a287ffc18da0a75043a82b042e520bd1069c8302412920c24ac40cf8045afd68818b7882d1412da08e30fff8558ce80209430b2182d0c2b9a1eed045582aac3c6617330ec58312c15e60ceb192b58c0618122c5704f15f4062de2096d0fff87b34e802096b0ab582dac2ed6330f0f19834cc11660ab3069a858cc19e61f4b0455825cc15960bcb0485823cc4fae1e950f7682864125209430b4e832741a521e750b2a9300615121fd0ba00c25b411c61fff04b18558c128616430f76822ac15561e330b99824ac19d62b71063649ffe11c60a0b0485878cc11661f6b05b58278c2c4609629cffc77f43da529ff8bcd8a74410b60a5b050d8246c180e1e4716bf4abfe54ee2681107f8c8842f360a5b0bf58246c2e0e30ff8f23880a241ff1745153b82a944d021dbb0fdd85fac2c3608470643880a25aff268110144d5fe180217450b928f804108e0a470bf58286c11760c1b05dc834c42c81327f85f58786c2fd6091b0b838581c4d020a82943fc25b41416090b0f19822cc11560b6b1d2787bb2577f15690f404cefe12da0baf0b378f3641896164b1cdfc78cc2e6608ab0f05875ac3dda0c190aae8258a757f0a730bc84aafe709e156c995fcd2fc17460d0c9e5fc7a044cee15629a5fc79c4161924bf847187dac2bd60d5304f1482fe3de21fff0ed682d543eaa17890f164acfe2ffe2156999fc59141225233f8bf2859027a7f3517164b4b4fe13961fcb04da82fd2727f17e10fc44a4fe19c617e10b168c97c12252e3f8baf859346e0d263f8f7885d1419c61e4504a28222412261e310bf0858b43f11283f85238286c59a220309fefcb3444a612fdf944c8ae0415e127df8ab68338c3bfa09fd1a0b48f7e3d4216349eefc907c195e09a712efc5d143c6e1f6f064b87c7c16fa26df05828353a4dbf17450f4f8d97c3c4a1d9f054f8227c1a9e156d06718c88454ee179b062d8296c2fd6161b048d87f6c2e0e09470bed8791c2e0627cf048982ff43dfa0c990b0e8b97e2b521d989b2fc767c153e089f122f8353a64bf25e7130f8206c3bb6083b1f474917e2e62305f1b4f8967a60bf1ef10ba28987c4d3e081b0b8187e6c3cb60c8710378586c11121fbb1a0f4967e19c6091313e78351c116a081b0f8382a0a6d3f2d2f042349a7e2ada0ce3130f82b4c3dfa081b153b88e3a693f16f1047187ffc101215f10b71893ba7e3f0d4513e78244a6e3f0bb90ba2822ec19760abb0bf58206c143615db05dd87c1c18760aa50b81876642ab20c989b0fc29141111261f8ba28338c17761f07055282b4c2e052c1f84448d07e1a8a0aa4920fc5d142e4a0c330fe987a7c6fde0b7d0f8f4dfbe3de20ce314b789bbc100a0c05041b87cbc135e164f0b57885bc3b320c3b050d82aec2e621eb89377c7c7c19c61f6f0f1b8767c153e34ee9677c5cc415e134ef93b78244a49df3cd905258252c1a660ab3051587cac3f9a1e6c93b7c211c2c8e17eb0b0d87f6c2e0e17db10b787664542e0c9894b7c7bc42e1231ae90b7c32bc3b3e0d4f0ab6856a47f5e17eb0b8382a7c7c020a47050d8301c2c3a08b504fe87c0a40df17e11ca34febe108e0a9f1f004debe3fb6083b0bf58206c17d61ffb056d8f6a25b5f17eb050d8336c18360c071ed44c6be18021ef10ab082d843e1208e71d57c5e647c0232af980887f6a455f174519108bcb42e320adb0b6d8af3c10360a1b041d85eec6e5f1d990aac82a92765f17b10ebc4acbe2ada0ca90b0e87fec5a5f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x963049182c8c13c60a43143f5a1262e8a5e0906715c1263de21745067187914128a08890bcd8296c2fd6091b0b838791c42360882adc4c268418696b8984b68238c2ac6096306a18790c12460b2321d05b62612da0cf30579878cc2e66096b05558558c12c60d43059187bb2a31316690f76586262aba1eeca0c4c2ba42ef17e898f788338c2f36084735449dfc4111166898fff876b43c5a1fe1066a5aa2619c608470fa38244c194639fea144cb8cc12557c898b788238cd1121ffea644c5ec4801174898edd87eec2fd6161b04238321c761d68898b9687cb448117089860487cb418d960898bcd9f7c42fd609fd0b838220a9e131ef10ba2828942e0a1ed30ad682222b6131ef10ba285c1c3e0e17eb040d85e6c2bb6083b044483264110a1798aa84d3684fae165098f8289f3a8a1308850fcc5e42612aa0a34ac84c7f6c107617eb040d87fec3e0e51f104fe8220abc1308330be98244a9c1317450552856e412f20a38a304c7df42ffa1e5906135a8262ada0ce30f3e855f4682d62098f7885e6c1a7616bb0444830e4765d74098b7882d1411560aab0f1985ccc18960af318505c0262ffa0c98a804c9f7c557d6009991085dc2801315ad04645ffc619c6155b042382324efe315ad048955fc62ada0ce30b0e8aafc75ce0c06b5f8c76ec3f7617eb0b0d87fec190e51f0bef8c5e6c10b617eb050d85c1c180e51f0b2f8c5d0c10e945f18f3e82a0af3e374d10505567c618121fcd3f788324c184951f18ab6920c4127a161cbf78c2d142b0a51a0b778c5bc43d1215890f6055bc6168a08e304f187f343b0a1605061252bc679520b44b978c5bc43c920a490f9050bc62de20b4504718278c3f9a0a530ec483092c9e316f105a28238c3ffe0a0b0b058782c12161e33069985ccc11661f6b05158592c16560b6b0ab18258c148609e306298294c18da0c250ec487f32fae316f105a28238c3ffe0a0b0f058242c50fe1e330b99822cc4ffe162b0b2582dac15c6156330309b9c63e2617130612831b4129216aca338d988413c57a71845c8e25ab4e31dd90f875a9c63ec654d10bb15c9c63ffe16330599878cc2e66092b0675879b4a362166caa38c7ffc11560aab0f1985ccc12560ceb3838c79b42cda16f1047187ffc2e5a1f2d11c453ec62e8a0b990fcc83264144a228ebdd8c77641a1d5bb18abe858b419a94bb18b838221c2fd60a1b042382e1cbb630c4d1dc85b6c62de20a51062882384e26165b18b788238c3ffe34c91b5b5a6c615563db738d8c5ccc787951b18b788238c56a21ffebf58cd33c3cd95eb18f268f9d2dd631fff057082f3414a956b18fc69b2c4108e54610bf582a8c7a114ab185a287ffc17a6673106128d6d411555cb19823829ead9631f8d31688ee44550a2d7eb258c786c4a025630bc58c7fec2c3958b185a287ffc17a60c2506258592c3c66173304558782c3ad6473114cb55cc611821e80b398cc01412d9473184b68cefc153a1562b598c2d143ffe0c251c8b879b2c6630c99158250cc62fd60a1b048d87a6c18360a5b1f5e554c61a520ce117be514c61002087305058314412420c18b898c5c4418115131853487a02c2632fb10bf588a5afc631707044385fac14361ffb3618558c617d60c1b0bf58286c2e0e0a471014528c68c222fb10bf58211c40520887050d9b0c62db64c319a58989842e3154318600825943d527591044a560c6180236850ab6520c6190672610541540c61802156d0b838221c2fd60a1b05f587fec3cf61695054a825942aca161d060a85902e7a36f51057382b7c3ade0ce705b787d5c2eae16bf0b9f8d3243ed60aeb0f1982acc10e6092b0b7990742c3a3287d1cdc5074619c67cd104af8a7fc6442283f3d6899b461906318105415eb462e0e08870bf58286c3ff61e7b1c7c58b468b220ce2a168cc73c3d017cd18fff87b342e6a3b7704365d3463c66098aaa68d39442ad964d18ab682fac3c36327f0bf58246c2e0e15870b038320c3ec656510bb15bd463de2156d06719564413f217f90ffc820142e4e08a70b0b8245c2fae1faf04b782f8c699234ad0475833ac1a6617330ac58222ccca27a9138a8c55b43ec617632648879ec143608872728c320c150656518fae8e75acca30c010ab687fec100e16070bf58206c12360cdb045d829ec150e15870f5d8786c2d2a0a950fb185d8c173a0a230611858e43fb27d910ebb96e443b9e67910b20826843d421578b3c8c30042f827b91869887ae2b72308010600831e43cd208150f40879042c817d9186008d2c42e320aa93ac8c26842c815591867193a448b231ffb060385fac143617070ac38291cc3230c83054187d8c2ec60993106053a462ada67110bf58211cc5227a9185c385e1c1436161b0443825ec566162918fb185d8c68424c911b468320a9923156d0b4a94c4415296491a4488300289230c010ffd8301c51623a30a448c5e1c3f0e31d10b0d8246c12f60b9b1c685bc462ada0ce30fb190c442ec567118ab6829ec2b0e1695054a87d8c2ec6531185ce82b742c3943118f6182b0c60c15d118bff908443cae0bdf055f829346189451184008306414321e690f1487a02e2230c83353082a0ac22308010ed098842fc230c01066d829ec16321695054a826846c51461185f58786c2fd6091b0b038bec2e423170711f396782c42317a10f405084618021ef139f085d4411a20d090584828243eae0a4d067187ffc3b5a6c61064182a0c483a15870ec385fac10361ffb042387bec2ff62029110e833d41726092cb9f0c7bc4b9c217090f8482b9c149a6de1b6308320c483a15870bf587fec108e2040acf0c5c1c110e17eb050d87fec3cf65760a0f0d4b849dc217eb0ffd95b829dc30c01053d98b82adc35761053d879ec2fd60a1b04238221c65020c8ea970ca7dc191d62e18b4a82a5416ca233eae70d758481c21ffb0b0385fac12360a7b0f0d830043b1a1695054a82d94102a1640a070dcd8416de67610ec69dd829ec31eb10ab85dd864c5257619f1483002cec30beb060d85fac1436) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c78ad3cc244416227cb8a53cc244c114661e8a93cc21cc2ce61e33045987dac3c9623c4a63ccda242ad97479849887dc2a8f31ffb06038581c2fd60a1b048d87a6c10b61e1b1dde581e6168a1d850ac295ee2bf730cb304b482acc3d561eecabdcc5bc43ffe0a0b0f05878cc2e660cf30b15829cc16560c090628829442b127cb90536834442d5965b984008d2b4c7420a19060c878a4a26171b984e185cc49c120b62a0dcd4e8412257eb99b9785d12bd731ef10ba2835142c8a3a96ab5cc7bc42e8a0a251b4b5eae656fa08b10b7a5aae61802156d058c85c642ed20b691e645f2e6100216f10b19833cc85a174b9b16892ec2a9730b7d325cc22d4b85217e105f09aca2d1730b7d0fe3522e649f2158ab85cd67642b22403904f492ce43de20ce31f3a85fe43ff2080506028782417c620391b1652ce63de20ce30fa682334199a1e1311ba8320c8a72090eba9cc55b4133a159d1bd6514e62ada2f75331c85fac2bf61ffb18d082e1c143608870541825f42c3a1f5d046e8ece2cc730c010ba287a6c2df6158718d08201c180e081b050d877ec17b648390b2082cc411ea0af10be085704164a70090acc520e618e20a150586540e62d2a0b652dac500e6dfb216f72bec8243adfb36de10ebb8203cafb3156d11f687d8c2ec645d90ffd85fac19b61fdb0b8382c642e320a8306418337411520b7d1df688c028bb354d115548f6a2b3b30beb0f0d85fac123617070ac38581c7ef17ed9bb6c85cac11661673396c5db663ffe5ad90b9a89954cb617ad9b16c82d12b5b30cf30f19821cce5b332b71b0e54b662e5665b0b16cc241495e2179505c4573663ffe17353fac5336615561d6b37ac553662f36085b052d85fac1436091b0b838301c3c8e220eb06cc306c486e2d88bfacccc3c7b6e6f59b3988558a9eb30c1b121b8a7daaeb30b450bff83164aab21658adacc3004152a24990bf28a002a6b30c01119087bc286b3287d054a5f5663b1a255caeacc30042ada1da505d282252aab31785057e59566168a1fff069b88adc2d92719932cc9fe64f73216d705be930643dae096d1cbe82e843f421633049982ccc19661e33069985ccc15661db30439824ac12d61fb30b8582bcc1a160ceb0f558258c3e321eed0f2e8d1742aba0b910b2c5fe66ce625f998f5582acc1966397cbbccc25b411c608ab0fb5905a2f733397d2dccc238c3ffe16330599878cc2e660c4b0615824ac12d60ceb0ab19166412c56599b0cc85d128b330a4304a18278c85e20c5306365c6662e8a419930ccc77642dad419985a287ffc2dae0b7d260c87b5c11b264990b6485d14ea3215dd339882a0c11561f070f198206c10e60c4b041d87664164a6898b24cc5d142e4a3e01195787662d1331ef105a285d1419c617070f8385fac1036179b0aad8211c10761d9905cc82814144a0885064287d84184a08890489826142f221dd70b0893222ea33080104b68238cae425c1926d09f5c414320c190b34829a43dda08ab0f55878cc15661ef30535825ac196615630f40878a4198208c10fa187c4c2e260b893a04570661002401904b6530662e8a17fd2bf48220c2e0e1f070bf58206c3c76083b0eac828943b314019b2788286418320a9d0694829a4797d57e98ba2824947c023c170eac56fa6fd621ffeb5f4c5dc43cf215b8b9f4c7dec16a953e9a93482d12c7d30b45047187ffc12d61d6b2334931a43c6617330bc282e142c561f6b059585ab499d209e2b0f4c77f4466d41e9b3688338afdd31fbb35f88586c107a0c87241855ba612da08e3067982bcc2de61e330b9982acc12d60aab05758258c2ac66ce98f21985a299d317cd06365d3a62e8a157d3284593a63d36159b0bf58286c3ff60847044396ea4441d60e98600878c42b721eb90bb88a1dc15520c2d0b2087e2411427908adb4c5d1464422a771f5e85c143fea080d22b4858d2bad31645055285c14111217b12644915a62ee20d3125d4565a63de217450552875e42e0a2f80b0b4c350c82d309e30b1187bb2bcd30b45047c82be43c5e22490f67599a62ce23240a334c2d143ffe1d6b263485ccc15923ae8a934c2614d7126d890eb58b5442e663ae8a634c5bc4168a096b0eb5878cc2e660cf30b258b544614170698be087ea2a0d3177b24a487dea80d30c010ef0858b43f120bc11b735dea61a460962abd4c786c5b12091b0b0396ea62ada0a3d352452ea618021ef106038581c1436091b042d8786c93514da9860087bc4148e1e47050d8246c18360a5b24d4c590415220888a8d4c30043de217450ab68338c2e0e1f070bf58206c17d60b1b0bcd8576c19f61ffb0423820ec2c820889064c912a413fa1dfd0b0e8244c195237dca254c30042e8a0ce32f9482c94144a0c8504899ffc42b5a23deaf94c7bc42ada1d9906548b5242c3a16150b1a82d242b416b29860087bc42e8a17fd3c9485c1c2fd60beb0bcd878ec2c820889054882da453ad79298f81828f44b1d69298ba2970a4124a17251f0098524108e0c4705238791c2ffa17eb040d8286c1236284f0fed824ec18360a5b0fcc96d245a921758ae14d80a49c926649044182a0c2fd60c070bfe82cf43fb60a1b13ef82f6cc6616029860085d142ada0ce30b8387c1c2fd6081b05f585e6c2bb61e3b067d87fec108e1f470f2d820ec18f61f7b06a3975249e9274c90bfe9eb243f3208a906548b5242c82161d146785d64147a0945149f8244c19aa17931c9f85dd411c97ac98f7885d1419c60a25044283214111209133ff8856b43da64cc98486858d2e9930c010ab68338c19325b09158282e64122608a90654877f42b5a16410b0e858542c694f49860096d2419325b0905cc82a4458555b49860087bc42e8a16910f4885904111208a9228457526180217450f1282c942f321f99064c822a45a9217fd15c7525262fd6081b0f8393922c2933e0125249f9262c8e0c990b0d85f6a9c931ffb04238f804cc93156d044182a0c16ba6a49859e85872949317450b928eabaa49308e305058242c3c6608b30fb582dac2ac6) (ReplayFast.packedGroup 6 0x72d584568354aa5ab16330599878cc2e66092b0579833accb6174d58ba282a1470b164d5844d8256c60b178d58f7885d1419c60a250f1285914148a09130444855f480d16f5590e78fd3c3d0177558439859cc3c6608b3067987daca5b16b558b1b85a7c3e3e098f20aa8d87286ab70710fff5f5562ae268050eb85b5562c660b330f1985ccc12560af3067599952b2ab156d0b8185d6412fa3e6aa8aac25142ffa311aa0aac21cc2ce61e330459833cc3ed6172b332ac22d4cb621f1ebd2ac7cc43f115a55a52a9715488a94a558ba287ffc14660b9f0f468bc14113d5c558ba287ffc3d1a705505cf82c94ff294455844f8283cb0ab3b091a358abac7b5170558fff87a34173e79793fcadc5e49cf15f958b708b0f2df2b087d0ba182a4aef2b0d231e0755e56111a6d78b3cac5d14b72a7b958eec8283ab72b080105a285d1412da1fff04b89e8542ba61dd305e982b142b8a34c905cf98e84d6f234ad0fb5823ac15d61e33069982acc3b6617f305458562c2de657150b149cc543e3e0a51062887d8411820a0f0f4087b8416fa59250488878848a620c891c4b8263c796e2a170bfe822d4b2120c5d0b839c1243f3216790bf583214fd1217ceab8ac25b414321fe9159f83474862a1f1f398ac294473520ce11a2b50c56100216f10ba2964943d020a510628823843e820a0f060482ae416fa0b11045a8353cc112098f3f7482a0c160a32210f8382a9452f2263ebd0ac2d143ffe690504469b5e4173e0a8d0f468227cd8ca0a0b0b058782c12161e33069985ccc11661633067987c2c11561f6b04b985a2c17160a2b0f75829cc2c960b2b05b599cc4faca7ee53a02937943c861e050b3187ce44f6a1fb931d0537962de20b45047187ffc13c641e5053695bc43f9a08390b0287a242e7141e5b5128a3dafdcb16f105a28238c3ffe159523728e95cfcc946e58b7882d1412da08e30fff858e4b1ca0a6d219283024d44a160504f189aa43c861eed0b3182c8c4f6958e58b7882d1412da08e30fff82eb4179a1dcd06048278c3f0a6b652a9887bb4ef3224bf067e88c2ad6cb0831173e8350c2cc60cb90491820e2facb16f105a28238c3ffe76652f32824a4fcca0bcd0ee68302413c677990fc28598c16720c24bf32d39943ffd5e658fff909149ccb3b7705365d99610027265262287a04e80a163906288244455cd72658b7887ffc14da432506049a894af716c65840085bc4168a08e30fff9f094a54a673114cb830642c5208693e429fa943d021633049982ccc3c660d330b99821cc2fe60c4b049585eac2dd61f8b0579833ac14da432506049a89413c6090534d29d01412521e4327125a69612da26a90f7685ca412d2166931105fa962e8a096d0ab6855a43cd20a690f7685f3c131e1e1d0494829c4188a6ec4a952c5bc4168a08e30fff822ac19560aab0f55878cc1a6617330559821cc1896092b0bd585bac3d66174b0579833ac19660a6d219283024d44a09e304828e6a42ffe5d25050c82f7418c65a24a192c5bc43c920c50ae92c2004ca4a1e810f148977c141d6525ac92830643bba6924ac92cf9f4100169258b7887ffc18320bdd06319389418120cad0f729cbc29c4b0b45047185ffcd44a09e304829689614fa0a92b512c5bc4168a08e304a98309413120a50be12c20042de20b45047187ffc2d9a0bad3d829f314140272c536e283064ce620c63045582aac2d561e330b99822cc2fe60a8b0625833ac19163f570f44876242f9a0c2504f18761410727a70b6e2c5d1412da156d0434879a414d215690ef485f3c131e0a7106229ab143dda1e1d04949bb16141e0d4f058285cc454ee161d0ed18a5d4771d6ac58455878cc8a6172c594cb822ac3c66087314be5f31610020c010b7887bc411c60ce30fff9a11411560cab055587aac3c660d330b9982acc2d661d8b06258352c18560c0b0ef5833ac19661e810f20931143fd20a19131e82f7410c66a4505e687734181209e304249fbc43f260d53048987df4141e1d7d0b8185c1c110e17eb050d82fac2f36159b0b208c88411120c713a3c5a9162de20b45047183194dde259f0a122c5bc4168a08e31d2b87ffa988b16f105a28238c3ffe1e2905078e95c7bbd6845840099cc4532e0c190b14821a4f90a1e810b19824cc16661e33069985ccc3b160c4b0535825ac18160ceb3cc2825b411c61fff0eb6824a4141e3ddf05e6877348ce179858ba2825b411c60ce30f76825a42cd2155d0be78263c2cc60a7106228310c2e261f4304f1858e43f263bab05078244c2fd60c8515475f2162e8a096d0ab6834a43c521eed06a78283c3f3a09690b3485cc4160a17cf04c78311454ee161d04be82f0c6e3e0bb919108d82411757b058400833cc15e61e330b998332c14d6096b059982aacce6229970507914c43d0208c10f1488b0c7bbd6905b702833cc15e61e330b998282c12d60aab39025b8163ffe46050f19821cc12562288a302c22acb00a17330f05875ace40b54052902c25b4ce622997266c8258c18324c05854e98622e80b3ddf0507550169ff20b9eb202c78cc2e660cf32c02c2cacb7d16805840085bc49ec2506106045801612da0a19060c9144412525fb8a7fcc5d14f3f21e2525fc931e4189a20bd2ed85afe6171a70b8a5fcc7fec180e16070bf58286c12361e9b042d8786cb5f175f985be8aafc3b327eb9064c5e7e6fdf2179b042d85fac143615870603931e4bb617ef9b57c931e43ff616070bf58246c3d361e1b06268eef2b5f30c4d1f5e5abe6bd6262f90626882f47af962f986268338cd1f21ffb0bf5876ec150e1587125e87d8c18461d9333bc5a3e67722158705c385fac14361f470bdd85d1419c6677905078321494f167798ba29e5e415497b7984be8b97ab6f30b0505075ade6a4f20b44a5bcc5d142b0e0b870bf58286c2f3617bb1c3b5b5e62e8a7a793abcdc5e48af20b25273c515e69cf279798ba28789464422a7719dc5c5e63d360b9b0bf58246c3ff608470fc38ee429cf334e10678831c4402233911dc85e9e6a8f2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edd064a52db62e8a1e9b0b7d82fec15e209c90f64882e4a6b14d6d8b989c5b498620beb060d85fac14361e9b042d9b9b2e2db0cdb0f6d85fac2c36179b0ecd9b9b664420af0a736c7dbcccd9766d8b5a858daacdb75790ba2599b6116a61ad0fff90554daaa16370f1b87c7ce15a69b1198797b54fd5a15dd04819feb43d9a1e6d28d6824ac60921e33060c8200418a20921158e5feb6df5a4b2d17ed5beb614320c190b14821a48b5a0b9f263c87fec100e0c070528831442fd6081b050d87d842c220a0f0fed824ec17b64fb0a2d6c25b42ac64c0504b15a6b612da0865068e821d2a35b2d0f3a00586b62e8a09d935aa5fab61002096d0ab6858dc8f6a0a5106289ad543eee0ce1050799e542ffa1e8104238291c52fa09210bf58286c18321707060385c742e061eed04be8cba2915b0ce91a585c2b62e8a08a505198340c173e1f1f3796da6c4a5aa330f2f6a858dced1a47b50b99937d43eed4b2d8bc68227ae65b1d8d157454cb67c027e49324c50cb63ffe17353baa83142da5b08e30ab18258c2c863ccab296c590cf911452db9d087ffaf25b096d0471858cc16660cb30f1985ccc1566096b067587aacce62156304b18250c2c864168bd16c250c3dd95a2dbf6c85fdad45b3e0104238291c2fd60a1b060d9f842f85b17452e16c7764191d6c2d860082a542d2a08151f94590b63de21745067187ffcb19a1f4d066682b342f2e09df041f8778c2fc616f726e68274c2e4a08a50652828cc2c7e7dcd044687a343abe1de52d665f736f46a5c352eba95a329b9b0b450fff9bb34c39a163f05e996736f46a5c3524e6d75d4ed1a51cd8b99937d2c39b17450bd194dd4bd9b1dd904875bb36111a1fff0ef2973342c7e1e8d0eaf96b363cca17152566c59ec10361f7b0f7d85a1cf99b3f1705aa573365ab20a7b04bd85fac2c361ffb0bc38f4e4e2a158cd8ba294534111a6d4d29a687c948e9a7f4d860087bc451b217510fa89753457021f70a3a6c30043de26d8d0ba887d44e2f21f70a9a6d20c4b96256b12818975364bba3cbcb6a6c30043de2174506528f804108e17eb0f4d8a0fc2ea21f510fb854536168a1fff39268274c17a60ac50ae285f142e8a6a4d0eec8323c2fce6d8cb526d7444109a73d0b926de8d4b86a5d753b4685ccc2e8a6b8d33c695e34889a7bb128da511362e8a498d0628829442c221f6137c6907d4194a1fd306199f032df1b17450f9282294bb19578da4fa82d12cf1b0c570eab8779c9bea1f56b5c6c5d1414666d8d062b8755ce0ea1f252ec6c77648b196d8d8ba29fa343c4a0b250f928abfa8b1b17e73f46879dc9bea0c8ea4c6db6d4c41a4df53f5a833da831b2e1d05f55fa36129a4491184c5ba3617ca0c34a746c59345131768d857996012ad1b1fff2d86829cc2ce66db50b99822cc2e56166d069693234c7ea163f26fa85bda991b0ce32f868244cc1b2084706238291c2fd6081b050d8336c14f60afb06038df22be1b1ef1067182b3412121d5f0ec688aac10b23238ad86c314414a216110fb09f03419c6410d048998364108e0a470bf58286c16b60cdb053d8301c2e3234b11ed4950c4986274b4a086c7bc419c61f4d046682b34f41a17eb0bbd98ed411a97a0d8aed833ec146a17fd064c977d4121d620d8b1f9fad415bd7c0d86719903487ea0b450b1f987d42ded640d860087bc419c667f50bf582fac19f608471f0082334159a1d5f041a859345fbe17e5170459fd63de20ce30bbd98fd43e9a0acd0eaf879942ea963f5867190fd61226084d141f577d616fa37af0bcc537d6168a16f92902557d619b679d50b6d517d62e2a79f5853d9e7543cf569f585be8303a93eb15f70b5f85be4749d61f58b7c9bed283eb1ef1383a9b3d43e121f672e58920c4cbaa17070f838221c2fd6081b050d833ec3ff608470fbd85b6ceae96cf58f788338c9aea1f4d0566820fcbeea40f50b7b92ed414e61733290294dd281eb4611225a8243abeeb0b450ab694dd42df208f9057c85bdc185e08cf120791844fc622f38a9bac58fc129a50311ce78243abaeb096b3202875aa9aeb487524185d5d618021ef10fff921d42ac21d610bb09d1d415ce62750bd39b6d418a20a51393a8d2c448d20d2d0b36824ac3c6608272d3c8fbac144d72758be3951d4df6962758ab6859343cca171519f382f947581747584a693a42a8eb0b450b7c833e415ce1e2704a69bc4290eb084d28185c1d63de20b0924188221c1436159b27da5bed6ce6241a0a7dac213444f177b5a92498012af6b084d12ae59ed65bae5fd4a3dac5a7c2ede0caf054f9e6d2976b0a510fb090ed4c76b0b7d048750ed615062f1d046a576d6d7f21d5eb6dac7ffc10e616730f19822cc2e56334ebcdac567c936a71b50b1b526d6e16a71b5865a946d6a9b2322120dac213451b17eb58b268cc1489222498a75ad12d4ad6976b594ae85c1aad6b5cb1241885c1c3e0e08873f1885fac10360a1b0ffd85d6c2db634b10b8c932d6a86274b59d6487ea42aca0894a25ace73cf16b1707044385fac14363d2cb85ac20042de21fff2e9a9dd547352361d062882944141e098f067087a043c220c090679878cc12561e6d0f668b5dc113d5d358fff9b8d410e616730f19822cc19e61f6b0b95879b42cda51b120aa8227cc9d254d90bc68b5a2dc6b0a510fb08283cac6b42350f8f598d62d160d330ab55e8d611560aab0f1985ccc12560af32df4588d6116a6928a11ac22d416fa6928ae1ac282cc80a1e0aa61ac57642e1d743586269fe52a86b1719313082c62886b0ce305c689082b06b1fff0f36859b4139a15cd3e44580d615e60b2b067590d52bfab1fff0f36859b4115a7bd4abeac2ccc42027270a3eac23a42c397bd586568f1a2b7ab1fff067985bcc3c660ab3049582bac6992166caeeac336c725216daa6eac5d14160a1f290ecc597562b0e0b873ceac5fac143608470443907a2e3ab0ce30afd8211c737a0912bf6ac29743dd95ed585058782c9dab1e330b99833cc3ed60b2b32d85eb5611c61fff04f1822b4497d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5eb9196c9b08af8471dc3041685bd2d8470ce30b698234c3e1954238495825ac80454423860087bc418e21fb10b2082224185a1de13d2a5008e19c647c306218770c2cc60913051185b4c3e1947c38fff938242dea1f0d0b668c85ae7870801135182b8419c23d530f408cccc7eae2fcb3b4697b54a39945c38ba2855b476122aeb125c82bc4660a25211c5487a6c1336159b0ecd8a16c2fd6081b050d8586c13d21d7b067d857ec3cb6175b065d8351c153617bb068382a94928650c30f3287c543fca1ebd05e187a74177150c3860087bc42ada0ce304ca877943e2a1d6505b2858742c820b5d0bae831c4186a35dd0b8685d2412261d7504ba82224e9aa0bb93d2a9950e133264d4a2a1da50c72fa3123296a5a50e62462c36a4a1c30043de2156d0f28859442e92088904f0857842c820c71055087c543aca161d05d485d7417721d750b865890e76122aeb198289a0471516c438ba2878943d9209c919108a9dc2f361f9b042d8296c2fd6081b050d8246c3d3608bb053d8241c2e0e1dfb046385cec3c8e08f10ab68338c2ffe0c71053894d64147267910f5c856e43b520aa90ee19060c3b7a0bbd049f82fb42e060883065a826f28307156d067185874122609a30bff9aa0cf50661e904cf5ea0e3fca1ead06865aa0e2ada17ff06068283465521ed304cf82d7419296c838400822ac15561eab0f1985ccc156608730579832cce1070c5136d88f25ac107179b042d8296c2fd60a1b048d85c1c180e30feb381c2d142e8a1f6f064b8767c153e523d0f8f9900c194a0b252a8182e7cfafa0ac5297e5540e168a1fff05e9825c46442179b062d8296c2fd6161b048d85cd43fb617db0f2399e542bba6bed135187d8419c20ae105078fd5cf47a08592e0197b5493995c038fff82234151a3cf30b1c8cccac80717450fff973f43d0a0925297e9f5f4173e173521fe9cb64fdb20873053987a34151a1e330b9989a8c11561e0b067082b84ce627eed199950ff62e8a1fff04c7831142f9e49fd0aee99e54de5a088d0f4689484113d49fd8fff9afb44d460ce105709dbf4c00a77b50546983f2edfb08010fff8f54c3d021e69060c94924151a3332b97ec7c6484f952fd85a287ffc2ba61dd3247e573f6168a17450fff9f9f4173e0a333ebe8574c3ba60ac5247ec5714d6f232b7398a583f6100216f105a28282c3c1660790f1985cccc74216330679829cc2c0a0c09052883144c6fb1e11067087a02fafb0801195b95e54a5aa77552a7697b5414a20c5105078338487da1e8133ca824842bba0c18bf3ec2d143ffe17a305e9949f4ce6208ab0f19821cc2e6a39a90528833847ead527db5f6911f4113d427d8b7882d14130a2e810634830942c0a22cf1365511f62e8a7d3d050285c94141e1745058282214190a0d4f0b7887bc43ffe09712e5e82224109255bd04c787a44fb7a56e9060485cd415c226a2bedec22343f627ff10bf587a6c6ad155bd85a28338ccb7209850be785ec4fdb2088d04d699af412260c4717db8206c16621d5b26d482322cd7b15a33104987a42fd608c70663876ec10360a1b059d826ec76095cbd85a28338c2f361f9b042d8296c2fd6081b050d8246c3b761707049d87aec2e761e470489877f4ae7a7a5d04c755cf63ffe0859259e82234151a17351ffd52cf6a9da3b0f0b4c90cb42c220b58be9ec5d14f27a179b052d85fac12361dbb0f238f23af27b7e3d1f008211c148e17eb050d87a6c183643dcbf1ec5d14154a1dbb0bdd85fac14360beb0acd90f72f47b098f064c8d8742b3216291b19548f62e8a1595045a9d77413a609250652828cc7c020b9f04238311c148e1e470bf58206c1436091b0f4d85c1c3ab60c1b052d99f74141d57dd8f1887ae2cfbb0c010f7882df4e7ba15dd150b9f772e7bb6bed21ee8227ac7bb64f12a8450f762f1a3ebcbeeed85242fc20be137ae82222ebbb0c010f7882d142e8a156d0fff9cfb42f460bd32dce91174140a0b25050782df4160a088506429d2241a9e775d04238311c148e16470f2385fac10360a1b0b0d8246c3fb617070ead8306c2fb60a5b38888220c111217fd13ef832643d3a0b9905f09bd762c824da933345dd763de208e3067185ffc3ffe09131d8787e4c3bfa17070bf585e6c1a7616bb067d87d1c111215ad0f6992974131e465d339882f7411560aab3a04878cc2e6617ab0b75833ac14fa09e30be68ac5a8cbb0b453d2ed96e4130a3b050be7529763d224cc93ff854976168a08e30671826142f0a17cf04f18344c122615a3124751176141e174505be92074ef3a15dd3c0e9afb4113e461d06438586c3f763876bbced20c4190e161b0fdd8e1dc2e895b9d8b7887bc4168a17450f42828943c4a0a0f05be92074be3a48310b8387c1c2fd6081b0aed8211c3cb6175b041d831ec3ef60d472e4e832642f3217e1044482124f3da0a0b31d0878cc19e608ab060499cc42c0a6bed1b2f572762e8a156d067185ff4128a7049048985f84b7624069149f85e4c3f32179d04728770c2f515f1d8ba28338c2bba6bed044f9e0748c3a17070f8385fac103615db0f2d85d6c10761f7b06a39c474193217fd04a29c124122617e1103796ec42eea74d4b88ec7bc42e8a156d067185e64599a17e105f087a7411123f1f0bd4518762ada08831d8785ff416ba082d174787a742b86179304a385d1c2fd6161b0aed828ec19322cccbc0ec55b4108e401d0b23520762ada179b062d95364803b17eb0b0d87f6c2e0e17db044185ff416ba0c99174787a7459996bed8fff87a34834173ed85cf8283c9ff243ed84238291c2fd60a1b0b838301c98f27110b2f6c7ffc2d1a7d54bcf6c5d14148a1e450be78263c19320c69142c8b332fddb096d050c8306412525188bb76c2d1419b20a0f2a5c8263af5db1e330f85820e2d5db1e91044452bb610020d2b059588ba4706e0d330b9996f5412e61f7337aa553b6126a0cb52736513b6562e4af10f2a87d043fa148ed8600855b4e2da1719058c8fbc496da17eb05f587d6cd57258310b2087ba42f82) (ReplayFast.packedGroup 6 0x503130a9993449ea571f3865a97332a3e70cb52eda587cebd9a1744a0f9ceea419b57ef38ab68338cf6e60b8306098239c16ae0cb535795ebce2e8a1dd91ce75abce129a1f630ac385fac2f3650d2a179c5cd4152d7cf38bd88fe42b9e71fff0b9a94c4c865a77551a6494f4c14a178f3b3da914b2b1e70cdb14ae9775291e7080104a09adcaa1e7080104b68238c2ffe094127b95bdcebbc66110a7b9c35042e821e550f3a87c7471617b738fc6969ccc8e56b738ba08215296e71f6106708dc2c104223010b8c8dea42b316d738495834ac2e561e330699822cc19e609f30b399c6ca92e7156d381999344e8e617190ec385e1c47da081b0b0d85d6c12f654d30bce85a52b4e71745040787764196a2d59053d825ec2fd6161b0ffd85e1ce2a17473b8e98a574e2a164738ba2941cc3e4a1dd9041385f9ce86970738b9a824daa0e76fb3065a98b449762711104135beceacda17e7065a9aa4aaf6717eb040d85c1c188e220eadd9c2d14158a15c51a648d2b4d6f20aeb1694950cabb671fff04c694b54c2225ab30fff87b34131a1e6d296a9dd5495d971b38b788214468b617113ea98dc2abd6708010b788764415c20ce106048dc2c14420d48ad59c2d143ffe15d30ee982b142b8a1fc535bc9cc52b967355918009b0b2996772d50fff5d2ce19c61707044385fac1436084705c38c2da91670c010578833c416625952a059c33acb0657f3385a283364e5b16f338ecf95cca9e670a8305be8223aae677d33263c8301c14360a47054f832bc192e09a727fc90ccef72a1744be99c5d14f72a4d32b699c921416894d3386269ef4aea67179b16d78216aca673a01066d85b6c2fd60a1b0bcd878ec3ff608470bdd8221c9c6632212919538ce3de21745067182894110a0c8504448244c17fa1e912caa548ce2e8a0ce328aa82a92f8670cdb0b6d85fac14361ffb14b4550cee1060800b219d22b42c3944339b9c99922f0670d410fe8560ce69926034b419d5ea497c54833937388abae0670cdb0b6d87b6c2fd60a1b0b0d87fec110e1787353855f4e72fa67d385999c6c4afa97bd38ba2832bc192e09a7054f9d5e2a7a71fff0f668e6a419c21e6d21449084a9ba709e337ca87bb2aba717ff17c282fdc157a0abeace9cec249ad969d385a285f1492a571d386008336c14f667110b8c82c642d2a0a950b0385f0413423a88a369c5c6416325ad38b5491f52d5a70ce30b8a829ec3cf6097b0bf58286c2c360847044385e1cc32154d3860082a542d2a7d9138345634e122a15650b2083284186950d399109214ac1a7208b05bc5034e8c227e311207984c2dea7094d3f2953d4e13fa0a830f3e858743ff617eb053d9ad4e152a16950bf28fca2a6a717450f929820c64417d53afca83022baa7174506528a7fc644175538ba285ffc176e0a330b3b5e54e3f625358aca9c31c42c8169538b5a992c292a70b45056285714d4996153a8188320a82a70cb528295f94e18021ef10ba283294d092084705238791c2fd60a1b048d87a6c18360a5b2e295894e2ada163d0b9e85872b8a70cf10578878c41a622070aa29c22f43c6d645386529a124f0a70847052390cc43c8d485384a699242e0a71dd90bf35414e2e8a156d0671876f4177a0a570f9f828cced260b02b3c9c20042de20b450fff9b20cce6264930b9985ecc14e60af3042582cac18a20a5136d887c441a2217110f7087a04f97216050ac4878cc695a0a6d0505822b4c00a0844bb49c5c1c110e17eb050d85e6c64423fdeb549dd2e4e2214a938fff82a343d1a26a3067082b847eae67312b895324e2e8a0ca5141f8f802c927080105998782cc1260a190f218350c3c5225d6b049c25b43c161d6b050c830642cc6092930c455c4e461672d9172a9fbb2f6274f591d848cc14aec14b138eec8783ae62708bd158854c4e100216f10fb5833ac15d61e330b9982acc10e60b330b798314473520a5131be83022e2270c2d0bf083352c227156d39968a05c14f60c830bf5827f4f1615613981782a0acc2779f539965184e2ada1695054a8259448314a138671878ec108e41b8b109c7ad445714213840085bc43ffe3b770604829b43c223a3504955104ee5b217f6bc09c21f41525581386a187ce2d027096d0bff829544b520854b009c347412c540138fff859b412561e33169f53f8e11c61fff0439859cc3c6608b30fb585cac62ed4be3bc5a9c442e7c7096d04559fb54139609b510a05778e3ffe1735296a5378e12da08e30f118348c13c60a430f765678e19c6091313ef8d772e3c71773276a87dcac3c7096d36748238afdc71745067182ee43d721dc3199f828e2cdc748e305a251b8e4d020a94bd71c55b43c7a1f3d0b0e52b8e11c61fff0f368edc42cd942e3869e8340c14061e03061e8aafae9c73e0104238291c2fd60a1b066d8301c986148e3856c9150ae1c740631575830043de2174506718ec2449720af118bc894843d36099b0acd85fac10360a1b069d85aec2bf61e5b065d87bec2f76506304929498c8cc609130ba982d4cd4c60d0d063887ec414e216410444828e43d7215b904e0855d4f4a94663867185a4c3d2616f4b531c338c2ea60b530f865498e1802156d06718759416ca161d0b20831c4e0c60a390adc8770c3aea09130ba982c32e0c71da320c45418e9f4671b93f515018e55d63b09057898684bc454fa3b121830042e8a16b51d848abac49720af11982894844d021e9b04cd8566c192a17eb040d8286c16ca0d3b0afd8796c19761efb06a385eec2c820aa506389b48afd470c010f7885d142ada0ce30bff824fc8b863b091575892e415e23305129087a6c1336159b0bf58206c14360d3b0afd8796c19761efb06a385eec154a7a232f119b48c18e21fb105388590411120a3933c887ae42b720c9504e0876a43b867a550b0e8244c2aea175d0b6983432da471ef106719b08c12261dc3270482ee43e1a1f490444828b470b20ab53d2a9eae4ca855e238600855b43fca08150b0e85904178633f8bd11c55b419c61e6522119f08c1226))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb110612878143e3209e30f2c909f4155a0cfd348d5936eeb362ba8a26dc30042ada0ce30bff85e0c3f060cbf0ecf8337c55d61de5065a87c5416ca1641063885c342bf61dfb0bf58206c3d361f9b16b458d6e2e8a1f050ee1856e2bab75ba922ad85c6416320c4f05389116a8ab7765b26185e56e2e8a0a252b5c8770c4c4d715b8578833c43c620d3106389e54abcb71fff0f66946b29cb77ae32a1a5d96e17d62bbd0bf5831c43f621e9b1fc882bc294b71fff0f4682d0c3d9a69b119878798c3cda092b0695878cc1a66679aa22dcaef4b061785b8fbb9616e5fb65a54b42dc7ffc3d1a63cab82dc32d4401e6e8b04435016e168a16f9067c8273adf374e9b12ae53e6e3dee0abd144555e6ebe161f3eb3cdc7dac3dd6782abdcdc30042ada1da505d287e94179e084d053885c342bf617eb053d87c52eb371745134090b8c54ee0b2520455666e8116719b13409324ae337287d204589a047371419baef18e5f2fd3716b52f4dd754cdd373e07274dd022c4d01769baf8582b9aad371fff059a99e4a8d37164d1d8489a047b156a9b9cbe937d295371fff04e698a6aa5375f0b0f5f58a6e1002096d0fff8352c3b96092b0b75960d418da0a930afa821d414ea0ac1044e82e5414c9609b8f9c998d42ac57f1b8600855b42ffe1fff0fe4830a414521dc704f3856dc176e0c770eeb9d2ac111a5cab0f4685cdc14e215790b5d87aec2fd6081b0f4d87e6cd255691b840095d641a920d210ed85846ef6d659eb0aee99cc418c608ab065582aac3c660d330b998312c2dd6170b0ac5877ac15e60d0b067591dac2de20b45047187ffccfd609e306898781495621e850ac29284c181217eb0be692bc42e0e1fbd0541992642dad67eb8b7882d1419c61fff0fc987614184a16d705028581418120aad06a987df4afd20c832b0985c1c3afa212eacf5c2d1412da08e333b58790c1a865aeb0505878cc11561f6b0f768278c12d21d8537b598e82b5d760052675825b43ed60ceb0f1985ccc18960b330555906aa99d70b4504b68238c13c61d852075878cc18960c2537b5825a4bf321eeca075c25b4131608ab3f555bdae3c720b39063c9e7c41031676bb2358598a8ed772fd0f6b5edae2de20b450ba28238c3ffe0863049182c8c3f466c6b04f18344c3c0a5c6b0b9982bcc2be6164b04f583094da661e850ac287b5cff564a13060482c942fd60c890be692bc43d361fdb0add87ef42d0a0b990fb082e2419a20af0ae35d9eac12d96c6b867585ccc1666397d2835591ae12d60b6b0f19822cc2c66090b1cbe91442a0d71e0b055599cc48a217fab85a2825b41a261e0529d585ccccf571e0b0f4582aac3dda09292c09821e4103153ab8b7882d143ffe0af30b25827ac184a6d330ac287b5c18124a130be692bc42fd61fbd0fed876642dad41abbc859daaafd571eed04b48206412720c78bb55c2004168a08e3040c82d0412720b390f408309414421d85053c922e413c55cab8b3b9d54ca8a6794aba55d92ace89670aab255c2d143ffe09d305e9859dcac561e36b855c2d142e8a492b0b9283294eaa63e010b7c8211c2fd608bb3e95994accab25cd90621826e42bae0b433c9585cdafa570b45046c85b5c3dae6499040195fa2ca57792b3ec585cdaf257178d1290564ae15565ccab495cc884b215492b85a287ffc15aa1e373b1585be4cab26e2b8b9a9778c8795762b8b3b958ae117a662b84a69e52a8c571fff0f668590cad956a2b85a287ffcb8560bd30f1b908ae2ffe6dcb04cf570ae3ffe173527e5530ae2de21fff0ee692bc4e111442b8432821d2f0570b4504b68238c3ffe61e305918248c3dda09e30ee687814f0254fcb8bff96f2c133d57cb8bff9fd2c2acd47cb8bc6892e4b2155bcb8f1b87a9c112e52d521e59b72ac7971ecd34e550f2e168a0ad91cbe96732db975f0b05cf5372e2c9a7b12bae5ccc3cfeb2297704b1824ac70a24de2b4e5c7ffc3cda092b0595878cc2e6608ab0eb599cc4a3594ecb842691244c3a156cb84719332c13c67acb8fff8788c2e5a0c6d049582cac3c66173304559732e3ad6673104b15332e3ed60ceb0f1985ccc12d60aab246599cc4ef5148cb84b682aacf45a4cd8b065c5be481975f4b05a25fd2ebe160ce6afa5c2b6410a208730539859cc3c6617330459822ac3ed61d6b266c85cacce62434ba5718258afa970c013258972c4b1e61695054a82c642aca7590bca5c5e8c98960c0105a2855b43ffe16c92f85829043f920c290ee3856043bda1e373ac59512af49716f11cbe87e8412660b33069985ccc3c560af30465833ac7ef94c4bb2c59d12e196a1e36aa25c5d142dae5f8b05be9ebccac261f07058283214103674b30b438308abf170ce30ef2890f4d5a60ce5043d831ec2fd6081b042387c1c3b0e091305418264c3ec57d8b8fff82cd4afa6788aa6c5c5b24be15758b85c69162ccb1720092f855162e3b8e09e72a299fa2ad3171dbb0bdd85fac1436179b0acd9642afd17174530cc90c2add170a1b0f3d8b562ed171e650f9a9ccb2cd1717450aec9aa2af51717450f6c9aae2d5172da9058c52a2e2e8a588b244587894164a322125bc8a9dc14b6091b0f23976c42ffe608abc45da42cf1e5588b8ba287c94911717ff3a1a9022cc117625304cf5022e3ff628b9100857c2e180217450ab6828ccf8161da505d287cbc3bde081f068f9082cac160cb50fb750c2ea216450b0ac387e1c2fd6091b0bcd82e6cb215450b9290910d2f21709690f765642e53d61ef0b485c2d142f8a1fc52dd95442e2e8a1e2505928c88496f20a5b1563910d2ec172e970fff5582ef4161f6f04a69ab4af41708bd0fb75682e16b61fdb0edd85c1c2f527eb904415082e3bb20c0ebe05c338cd0160a130b098259c881608bd0f4f5102eb016094d0f4f5602e82a61e9eb405dbccc117a7ef306a68219c14ce1d970bcb822dc2b5e09ef04ef820fc187e094d38f9987cc168a65f3042f9778cbbe60ad926f9577ceabe6397d26f9c5bdc196a4972aaf9d73cca3e565f38600855b42d6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4516a68bd951c113e547917ed935b28a2f08010fff87b343cda092b0695878cc1a660cf30ef987d2c13960973056582f2c59525cf3300b87a5491e61e811a2d82b84bd665347147b8590c14e96c1784a1910aa982f0abd3bf35d05e481e6347066d85b6c2fd60a1b05f58211c110e74e319445805e2de21fff2e799b5cc15c224592f595df9e109a346b2a3c8ef3c16325d5b19108216c14360c1b2618960c4189d7de78fbb82134a1f56de78ba287c9417b24546aaf3c7ffc111a1e8d0ba285ffcadce0cbf0ecf877dc3c5e1ecf066f8d1ac17b20abd157588922adcf6b672e739ab9ca8f2287d267d5ab9e2ffe1f5f04fb82b3c68d6547915759396ab9cf0c010ba285ffc3e4a1625069296d9c3ebe0acf0b178e72c50fa2aeb23e585cc414e21e9b203185fac192a16bb13fb82d94e0c61640adb3d022c9f756b678ba285ffc133e1f7705ec9e16a86cf0b450fff932cc115a1f450aea87644e3656567869187bb411c61e2326f18278c10fa760aa8b3c2d1412da1fff0b648f6dc661e603514bb85ccc12560d2b0ae5820ac17561e330699826d419e61df30fa582b2c3dd66ba70f4a9de54165a1eed34339378cc025686785a2825b411c61fff0f318558c3c46091d058e8278cec161dcd0f6287d143caa5eb3161b5ae9e12da08e30fff9169c3cc615630f118348c13c61eed0ee6821f4163a1f94a2d3c5bc412da08e30bff87ffc9bc60963068e87f74e7c60a5d0589877d4dd623040ab53d231c5aa258c6a353c5934660a3b092bb09a8b48c2172a785a285ffcce621569040c8757411b216fca653c25b43ffe1dcb0495825acab8e0c6cac53d231cd38e6730a453c5bc412da08e30bff87ffcf24e65271edb8cc3c52ee5e5b0495834ac3c660d330679857ac15961fab26939378c1a3a16432fe387bb29a4f1e630f118348c824d652785a29d89c3ffd79278fb582bac3c660ab3049585bcc5aa22976a093c2d1411c61fff04f19089cec4f0ac904e28b54419e60af30f1985ccc1256096b0b7582aac978d42278400825b47b6e330f301a8a5dcbcb61eed0b99834ac123a0b1d0ab985f2c1a661e75056587bac89d95fc784f18217414ba172d10a08354c176a0c7d32d089be43ca94bc78fff87b34878e652d0fd650f1e12da08e30f318558c18ba1e2326e95571e3cc61563062e857d4d35a1eecb4e3c5bc4168a08e30fff822ac15561e330b99824ac12d60ceb063687cb42e5a0c0904f1824142c864a9b0f3154b1e2de21fff231587b34ad964cd90b99857cc165609eb06369eb64608158c7aa3899cc4eb9548c7857985bcc2e660ab3055593364b2560aeb26f153d1e2ffe1ef531039751c197e67870efb8767c109a0abd1c5d54d1ef0660800b1a3c55b469625ad30b8c5751e2e8a7e470f929451c8a8d554793408b562ca8f084d25965151e2ffe678704fb87ddc928f084d2a3c904eaa28f17450bff82f6498697e4785a2825b42ada1fff38c3821349b0e346b143e951e4f5c63bcf0b6485cd47b6e330f2fc387b34bcb61e6d0495834ac3c660d3304e582f2c595269ad0f7687e742c3a179d0ef283252bf0f17ff16ac87d7c55d6668b0b8759e1e168a1fff0b649b8aab70f096d0fff87b34bcb669ad0f768317410ba1e630b219a41a9b0f0b450bff87ffca8f216c90b9a9778c8796315d04fb5c61e168a17ff0fff8267cdd0e5e878b649a8aadd0f1f7705a2825b43ffe16c90b9a9778c7b6e775519879b81c965a1ecd2f2d879b42bba092b0695878cc1a661f4b04e587dac15960bcb0fd58b2a4d35a1eed0fce8317410ba1e6306218590c16860d4f3483973cc960e0a0eb583d23cc3d014b07840085d143e520b05287985c643d020cdb04108d16c2fd6357f25b98576cca660c98b483c2d142ffe0cc5125f9eb5418fa28f70f4a9bac2dc0f346b2a3c96ea469623bcf05079615458aa1f29044f85f3c94b60d4eb103c7ffc111a1e8d34035701e168a0ad905a287ffc2d92173522a19cf0c2c724a92b403c30043de217450ab685ffc68d6287d0ac893deca8f24cfb065f8267c3ebe09f71ce588ae455d6668b13fb8779413da0c9505b28590418e20ce9058c834643e4a16250692892e48f961e9b04cd8566c2fd6081b050d82c6c1a7616bb0afd85d6c197615a1383187ea4152217d5051c85cc411120b0d0adc855d4c9a94cfb8ba29e3ec17b21df727dd87ddaf1f770fb0ecf877dc91f70abd16ac5c3eef0b650fb8ba29be6c3c4a759b12ae57dee51760b31247653dee168a1fff04f49136c2d9217450fff9deec3eb21f25204585cd42ffe7fbb22a1901ec2c7273c30fd082e8472fa1633049982ccc3c660d330b99821cc3de61d8b06258352c1996092b0bd585c2c3c56086b06858232c19d6170f0b7882d142e8a08e30bff85b643e32178f303d827c4170a0b110612831643cb20d050b348913ac0f731dd1780501ee2ffe623abfddc5d143bb20a0f27ddc9a047a7177bb8bff9f8ec8116785325dd87d7cdf36089ea5ddc2d142ffe2aeb23e5892e4d3161e9b04cd85fac103615db069d857ec10760cbb063d87bec656e46bb04cf82b648a86623b0ba285ffc2e6270e3058285c3a8d770c0105a285d147c020ad922a18c574ce06397d0b19824cc16660cb30f19834cc2e660ab3043987bcc14160c4b06a58332c125617ab0eb982fcc2e16158b043582bcc1a160ceb0f5599b6cce620d4f0b98984ec154a795b3f7183264131e1629040c8283c18d209a93dbc85f3c2c821f65053882854a845613badbc85d128277268120da5f8ee2e8a1fff065287894164a2a770b9a82d142ffe67db0faf82b648a8656db311dc2b3c9526397d0b19824cc16661e33069985ccc10e61ef306258352c1996092b0bd5875cc17e6170b0ac5821ac15e60d0b067599b6acfb77bdb326d8227af7b70b45326d82b648a8667031cbe858cc12660b330f19834cc2e6608730f798312c1a960ccb049585eac3ae60bf30b858562c10d60af30685833accdb60d4f2b6dc5cc4d88566db85a28238c3ffe16393d258ffec170a) (ReplayFast.packedGroup 6 0x86f0ab7832bc3aee1dcf0b2782134157a0a7112079165c7b0a0cdb047885fac1a620beb0b5d859043ed21578b5d7c25c4401246af33c39d6bc3e5e1def0fb785ddcca8e704ebad7dc6bc14ce15df061f82a7c2dee2c9b3b578757ae35f56af0453821bc2ade0caf04d7875dc157a76af84269f7daad5f3df7379b59abe2e3a0b28a357c5bc4168a096d0fff87b342e6a67873baa8f6dc661e5e5b0f36824ac1a561f2b0f19834cc15660cf30fa585b2c13961f6b0af5827cc17160acb05e587eac12962ca92dc39a6b4b9e61eed062e9275c3cc61e950b2182d0c91e6370b1a2d82b841a0a0c0932d0830928a5f1fff0b9a976cab25f67870be35a4be148e35213a715c4be2ffe1d670f2b82edcfc5f0a6f2f17c287cd71d6e2f853d855ec2fd6091b05f587fec13b64e5aad17c213415e16a2f8f3d855ec1436091b04438276c51e17c2f8f4d8766c2fd6161b0ffd825ecaa8d642f847182bcc2de617330559964ac99b248cb05758a83a805f160713405ff3e2f1a590aafe7c7ffc111a158d0f4685cd42ada0ce321e785fb43fda0a130b098259c14ae6f36a1e7c2d143ffe16c92ce75b73e1802156d0fe4820a413ce17373d278335ab39f0c0105a2855b42ffe624f0fe4820a418520a290ee38279c106e0ab705db85cdc3c6e7a4f066b85be4196a0c7f05ff877fc168a4b8f056c99b8c72fa0ba10fd0858cc12660b330f99877943c660d330b99822cc10e61e730f798312c1a960ccb049585eac3ae60bf30b858562c2e96086b05798342c19d60c8b04f299b6c3fb21fbf0aeb830c42f7e09ff0b98826fc2dfe0a7f067f859fc3cfe4e4f0fbf922da9c9f0b7f0ebf825fc3b7e15e90adf5e93e2e8a0bd9055e87864e2da093110645893e1802156d0bff95e3c3b4a0ba50b5387c5c3e5e1def050f87dbca09e16eea427c5ddce09f0abd180d5413e196a1f15053d825ec2fd6161b0bcd8766cd255578f8bff9ce3c3ace1e5705379ae3e17be6f36a5c7d54dc1689738f8ba29f23c17b21dd904139563c192e0caf054f9bcdaab1f4e8f3cc79263cb81d798f85ab889e4650a4fbaa4c7c7bc4168a0ce33c2b82014180a156f223b875da9d1f1ef1067182334159a0c3f27dd832d4423a08070b018206c3bca0afb0fea5f23e18021ef106719583c3e9a08cd066682b3414ce1797061f824242fc60a9f0eaf90c3c187a26810ffd8201c2c0e17eb040d8246c2df61dfb04c38786c65f21641040a8cafa861f1745108e9143c2b921eb53c3b922cc831a22b8a287c5d142ada0cb5281c8e2ac647272110b3d8329410360a83064187becea723c40ab07d07dc13d26a0f064b9f03c79796a0fae079f03c134e0caf17ed8767cb4a97c0f855e9303ab81f09af0bd39e15a981f0c010f78855b4d7ee1f51046882d5c44f21e9b04cd8766c2fd6081b0b0d857ec3ff6313d0f6d825ec45721d650f0a8c2e416316bf78f7898fdc2e1208e73eac58fdede6e156f3efbc32d4bbef174522fb832948c227e1114ae895a28bef3845115c829ec12f617eb0b0d82fac3b3648b2a0fbc30043de20b4528bb9a9dc2ec2170904738269c2f8e17a70b7c82d14cdc65c07056c8e5f42c6609330599832d43bca255d0f19834cc2e660d3d1340821cc3de60c4b06a58332c125617ab0eb982fcc2e16158b043582bcc1a160ceb0ffd8201c180e0a07336d85fac10360a1b0b0d8789c3d3608bb057d8291c3e76173110ba9678c1472635aa8bbc30043de217510fa88342416ae0c971e5e823c43d3617eb0ffd89a04fab16a778671949dc18266f36a93bd09dc195e6f36a13bc7bc4168a0ce3379b82014180a1d7704d7911de2df24076bc3bc7a6c3b3617eb0b0d87fec12f626813109501de168a66e32e0382b6472fa0ba10fd0832d43bca1633049982ccc3e660c7f0f19834cc2e6608b305ff821cc3ce61ef306258352c1996092b0bd5875cc17e6170b0ac585d2c10d60af306858232c19d60c8b336d827943d2a1fd90b27830c43f7e17bf0b98826fc14fe167f0f3f855fce16e0995043f857fc3dfe0aff047f85dfc916f1f1905df5c2de3af60b7b0bf58286c14f60c0723715bcde2e8a156d067185ffc3ffe09713c2b876f4177a17bd049f95b5c656e65d7044687a343d3e175f1c3a994daaa6f16f92e03594de18020b450ba287ffc50fa2aeb0b6493e6c2df20ad922a19701c72fa0cb50ef2858cc12660b330f8a878cc1a66173305b2821cc3de60c4b06a58332c125617ab0eb982fcc2e16158b043582bcc1a160ceb0b2099b6c18e20ccf0b98823c43d36099b0acd85fac10360a1b0bcd833ec3cb60887191087f54186a08830696858442e4a0a6d042887d84416d65d78f4f8213450fa6787247d87bda93af096d04719796cb70e0c5d052e82174586e1e6321b38c83aadaf1fff054687a7c2e6a7556ad6bc20042de2096d047187ffc3d9a52c73c969332c8c5656cb34e39eb2c2ac64cd92653981842ad617330f19834cc2be60b2b0635827ac13561ff305e5831b498561f2d044982e5410fa0c0933cb821d43dda5f9505e8827d43d02172939535d55e168a17450fff9e49cacae1ef705ec85b24dcae1ecd245387714118a16c52dcb5b95e2ebe164d19829195aacaf0b450b7c95a9a8caf0b4504f482af4a2ce0af9047c8333c145e173138b682c6444921f6905f585fac2e0e4b6d0f815e15e168a4f470ee282f14118a16c50b7c82be411f24796afcbc200417ea17f5130485884d60d6797b2b3825b28f2f55e70f7a9725ab72f4b970fff5ae5e2c9a59d2a5cbc5cd4eeaa52d514bb824ac1a561e330699833cc3be61f4b05659865a8b2f0c01058c85c64a32e1f6905548a002a32f46d30ab65865e100216f10fff973ccc02e1e95247987a0468b60ae1182097acab52f156d0bff87d7c2c9a17311d848e72ce2da46d2ae4bc5ffc812e0cbf04cf827dc159e162f05388213468d6547915de9eb8ca28e5434a04bc5d14d62e1d9f0efb878bc14e20abd042682f6468d62bbd2f345ac5e3ffe6de73ef39305c1a9e4d170b9a9dd54a5aa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc37045b87adc3b6e17b70fdb8235c13ae16371fc48cc3cbdaa0bd935cbaba07a6020b36e740c5d142ffeef015a40aca05400216830fb38755c10ee096f048f820fc167e08bf0afb8567c11bef4810b676ca062e8a17ff0b5282a9c2e2e0a370b97827bc2fde0c1f0f0f85dbc16ee1e4f0577bd20617b2d000da40c20042de2096d0fff87b343cda0d2b0595834cc2e660973056582f2d8102a0010f52826942b4a0d01042a9300418e9c08184b68238c3d06098305b6823b442d1ef018ba285ffc13f21f270f0b87f5c165e15af0bd7831bc3cde157705278573c115e0bd97580c2af4e82dab01af8582c7b960317ff0ee4876dcbe160a76e980c200412da17ff0b4087724179217c90f638571c3dce17d7061b822dc3d6e1db70fdb8240416021f6d067682d142e8a1fff0f66879b412560d2b059587cac3c660d330b9982acc19e61f6b04f982b2c3f5615b305d58252d2c0216f9057c823e411ae0bd90b1b8fe24efcd960185a28238d2002097154008278dc4021ec50b1b82135e4020861117982063e403cc012a768fe2499264ecaf100e3005980208d70bff858dc3fba3f8936968558c168677e6e600c27a47a7d8c018b7882d1411c617ff740083094cb420a5306048798c15c20b89063eac003d00322b704306a0062c8615630aee95ed42c6db0018fda87953a0030abd35cb640062e8ae0018eec82b5b40030c0105a285d142ada17ff357f87f24105209c70ee385b9c13ce0837055b82edc3c6e7d5f296a9c78ceeaa501f14bb9e49c19ae092b069582f64157a1e330699833cc3be61f4b05659d77c2e6e4eff0f7c9a57a9dff0b450f0c85934e2da17310aeb82be4a2cd6aff8bff9f3fc2ace1d670b2b8795cfc5d7cff860082d142e8a1fff353f87e0418c216c704b38239c134e7d5f1edb94b54e3c67755280f8a5dcf24e40b30be3824ac1a56173305ec82af43c660d3305b98572c10560cf30ef987d2c15961eeb3a1f87714118a16c50f7c82be411f267970f138349c937e4c3f04da85e9c2c9a1731047882ac417ea5adf1dbb87a54bf2d6a7f8ba2855b419c6775f04f482f64c1be447f040e8204c1826176705ab9bcda88ff0c0105a287ffcbd7e0c4105638295c192e52d538f19dd54a03e29773c9382af412560d2b0f19834cc19e61df30fa582b2ce87e1dc5046285b143df20af9047c8205c182e49bf113c85934987e0996a4dfc7a6c3b3617eb0b0d87fec3db66346af5fc55b419c67abf0bf68284c2c261667379b5eafe18020b450ab687ffcba7e1da505d28329c3e5e1def0fb794b54e3c67755280f8a5dcf24e0abd0495834ac3c660d330679877cc3e960acb32ef85bbc97be0b45057c8253c2c9a0c95053d825ec2fd6161b0bcd8766c64422ceeae9fc2d14c87e0867054f8b26ca5aa71e33baa9407c52ee79270495834ac3c660d330679877cc3e960acb3a1f87714118a16c50f7c82be411f208cf06179b8bc481e6c3f0eaf8593449316c3f8fff930fe3d9a6196ba1fc7ffcd9be4bdeb21fd877c2e4e0caf296a9c78ceeaa501f14bb9e49c157a092b0695878cc1a660cf30ef987d2c159675df04d79cf7c97bf695f28b35cf7e168a0af9047c8593c3b9e164d37178903c493175df85a287ffccbbf1ecd38ef9229c3b8a08c50b629865ae3bf0b450f7c914bac3bf7edf0f539bcdafdbf08010b7882af4f5be649f05308598412c25a5ebd6fd3f8ce9bd5adf840087ffc165a31172f599004c144208510b88856c2d9bf1ecd22979229ae9bf08010b7882d14de6e0a610b308214419b21fc72ccf8309ac1bf1617058b8765c10ae15571cfb8225aeebf455f2eaf98d7c9cbe7d5f04a88585c162e1d97042b9e57ac6bf17670aab9f57eacae501eaeafc779c3dee16f70efb875dc2eee795ea2afda8ac3eed795fa72f87bd492bd695fb7b9997b292bf0b45324f8579c2df2685b0f4b9797e3b1a0cb531215397e100216f105a2829842cc260cb05e35697e2e8a096d0fff82f64157a6b9f2ecf82e9c3d9a1e6d0495834ac16561e33069985ccc139608ab056582f2c3f561d6b16549b05c3dda0b4504b6821443b8a5e5b3409831742c861e62b5cfc7ffc2ce608b30b95879b43d9a7d5905d35767ead3e1fc6b6cfc7f5c18de5f0b0eb75567e180217ff0bc09da6c3acd599f9d009d4cc19b616db191085fac14361e3b042385eec110e3576bb4fc7c3cad3f178d3a0f961528d3f4f59334596a7e19b6365d3e1952a7ef93e1ffeb94fc7ffca03e0a8d195b9595af93f1ecd2c5396b5ad93f5f0b051f5327ebe1616beba4fc21342d3d549faf8585cfac93f0b450fff82f4ca03d589f85a287ffcc13e088d042697a1ac13f1745338f832943c4a0b250f928a9dc62ba0b9eb38fc5d14b85a5b1ebd8fca1f4aa8d5b1fb7cd82e7ad63f17ff065f8759c143e661eb18fd914c9515431f8ba285ffca23e0837055b856dc176e651f863b859dceaa60cd7065e82f64e23f0c4d3ca55447e2ffe5a1f065f8759cbc3f0a6f050f82f7c127e561f855f9987e189a461fa5459914c2e895a1fb20f88024be16529b340f87cfc2e3e0b6f2a0f82e7caba6255cba0fcec24b751541f842682e7ac83f0b450fff9e07e9b16163eac0fd7c2c2c7d681f8ba297c2c17b20bf6a80fc3004168a17450ab687ffc2f465fcf3897907bc3f9208290ee38279c106e0ab70b6485cd4cf0e1e37066b82f64157a0b4504268786455166dcf38b68832414e21e310eeb8575c11f24a5aa0f7c30043de217453977831041a120b09052b82d5ccf0e0c970ef382f6473ed72ef8ba29d3bc17b2592f33c3973be2dee1d770bbb9bcdae9df0c0105a2855b4d75e16f9057c823e4c6de1da505d285a9c3e5e1def0fb785ddc179e084d053882af4192a0a7b04bd85fac2c36179b0ecd896f2c6df1ef132b785c243e12096704738269c73ee17c6b2b7c30043de20ce33e3782334199a15df061f82a7c2dee2c9b0467830bc109a0a7112079165c7b0a0cdb047885fac1a620beb0afd85904102a0b0cbe37c30043de20ce3379b87fe4100a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b052387cec3c3632211f00bb083ebc308010b7882d15e6c20a610b3087985fdc21dc5046282be411f208510b138249c10e61e330585822d48c1268b9142796ea503c394e122cb7fb86168a08b57370a1b8410a20cd90fe38309c16fa599f0bfe8a13cb751e6e18aee98365e9421fc6c370c21cc14e616730f1985ccc11661f6b5a7072b862ffe09510b0b8765c10ae16570aaba6384157a0896c170c29c4c0120d310f188590411121f690522858642d720aa4da70c75ac2e569420ca70c336c6cba55f4d270c336c2db684e18bf58286c108e08877470663878ec2c8e0f470cf804116a41e8e470c22d5e9420be6f870c2df42ffa284ee870c20042de21f010ff8afd8381c317ff0637bfd86157a08aedfb0e80042b4ddf618bff876dc17be1e3f379b8297b1ec30c610ae387c9c154e0c670f33b35843b4dc76185f58306c3c3617eb050d8246c2e0e0a470b038f8046c49f3618f7882d143ffebfa10beb85cbc3f5e096f0f04acb042f460bd346b085abd9ac3d2c1500063586116ab16105f58786c2fd6091b066d829ec2c0e5ba90657855b45f9209650b0e855b416321edd15206c586195e0abd060085d1568c2a6610ab2b998414f6097b0abd85fac2c36091b0ffd8766c13b66a2f70d085c63ccc3084d0b4a699861802164165308336c13b617eb048d87fec2af68460e530c30042e320b190b50b09842fd61ffb33458203b84c317450b4d87a6c16b60a7b2746950c419621fa90bb8832948969b461b717b9184fb222a40f230c336c2fd61ffb4230c21348c25f861860082d1415f208f90b278773c481e4e5b066d82b6c2fd6081b0b5d832ed2c821f690438855e37f431ef105a28338c3ffe9aa10fa682334159a08b704f78277c107e09092c0f85e8c17a6a6a1164daae84153deba184fe87f535743b6a10b5abb68317430b450ab682be411f208cf06179165c481e0adb0b0e8206c3cfa096539f47b686180217450ab682134b9660a7b0b3d825ec2af617eb040d8586c12360beb0ffd87dec3b3609db0b8c82c645e521d9d60d09a8bdc3431dc150d0c3294b45dc1a18600855b414f6157b0bf58246c17d61ffb04ed990cc2c81f6a18b26b5a836d437cff042f75a862d6a28990f3292b334d43088d0fff87a34153e2c9b21878757b3543080105a2825b43ffed8a10f52826942b4a0bef0bb6aac0417a6176f055e8ac45d9427d5905777b2879942e9210477732862ffe31510fff7d2862e8ac3c105be9667cb53e668b061994cb4509e0ca913ef76287b642088d7050a0f043ffe0abd5f90b2c043d1a85c1059b782863ffe549f0b4f87a350b820b5edf90c2d143ffec7210bd182f4c2b1a1e8d3c2dbec854e42785742e085e7b4e43769f046f71c86be16255d05cf7ec862d6a4c933ea576c86168a1fff7d10a4c8413a60bd3211582af4196a4ecac990eb484863de32184238291c2fd60a1b066d8306c180e7a8ace90c2d143b8ad1c0d690c5e8df24216b70b1b8fe25d24209372f6a8cc3da6027d59059b7e487d382a9210aca9f3fb3243343734a97a4862d6abe20d490f04843e3e0abd38da7c486168a0af9047c82d3c3f9e74e3206970487784216b57f10c2af57c4324076f10d83649d6a3e013a718211c148e17eb050d82d6c19b60c070b8c82c647b524cb4fd10c2d143ffe4c9f0acf82f4d81020abd0b9982cac3cdac2210b2fb88862d6aa221aea9b170384431fff0f669f56411bdbc21eee0a8084141d9c21af858323bd8438421053894024c0121f050f188d87c54ed9421a1a58558bc84308b524189dad49461842186719a8243ffa1ead54108234cb6d1a8218f7885d14c3d24f0906a28591411120a3930746808616fac3c1060087bc4b7521ffb06038581c2fd60a1b048d85a6c3d360cdb0fed8216c17b61e1b1910a2f04ff9e563505f085f842c820cb1149762f062e8a1f2926ea82c142c320c9904ac8a9db878308b5341960f0684561fff0f469616bbb833e0104238291c2fd60a1b066d8306c180e5ba933458283bcb83096b1fc1975d38b83084d2ccd61706157a287d1d84977dc68d65f7af4e0c5d14f762169f38da89a04e93e5478e8e0c25c42ffeed410446a9b043b9209c70b7387f5c106e0a37065b82adc2b6e0bb7043b831dda582e6c1b2cc972ab4d8317ff4960bd30413f217270b0b85f5c2e5e1daf0537825bda582b2c1af8582dbba583ccc10fff64b062ffe1fff063085b1c2b8e1f2705538319c3ace1f673b4db33062f468cc1854697f3be98317ff6c608595c3cae1ddf05ef824fd71826b1f055f6e3062f46c640ec60c2d143ffef3410bd185be415f208f9054687a356502e7417fa0835342bdedb40ffa0e3d05b68208670ecb822dc2b5e083f324f63d06194e0b17061b82cbc123e649ef3a0c2544158e1ee70f0b82e5c3aae649eeda0d579c2cce08570f5b85ebc3dbea640f9a0db27d96029d81294d95e6c993e5f0b058f85c7c3eae163f2c4f90c7bda8308010b7885ffd32820c81054082fc42fe216e70b2b8255d7282f941af8585d5b728317a3195ba800332830b450ba285ffd6c820d4d063382e5c196e1daf0af787b7c3bbe1fdf364f85be415f208f9057b87d3c105e0bd975808327b6c831fff0b9abc9032c83164105549ee434c830b3f379b719062ffe08bf0ab38759c3cae1db705db831bc14de0c1f2f177c90618020b450ba2855b56b02559f6580a7605c7020cf943c0aa1043f9208290614828a4138e09e7041b828dc156e15b7043b831dce95677550eec8276483364412d420d5f2ca536579b21159327cbe1652d53baa82c7c2e3e1f570b1f82dbd8f020adf0b26ade04191e0cb51a899372b6f03174504ec8213c83367f32d3c0d066cb9e5c7819cbe973cb0f0317ff065f8795c176e0a6f050f82f7c127e0abf04cf82b3c129a6f53254578e062ffe83810f2b90c7b0703174576c097c2c3eae431ecec0c5ffcdb3ded81841b82adc2b6e651ec6c0c253417b2794adac0c2d142e8a17ff0bd185be415f208f96740877243d8e15c70f7382f5c2fae) (ReplayFast.packedGroup 6 0xa8704a382bec118e085b05ed8291c3e761e1b19108f804eddaedb10fb5833ac3c66173304b582aac12c6156304a182d0c3dda0d4f0591a76c72fc217cef6d8f96c43c66096b0ab19b4b4168617cf58088353bcb6309cb04558b2a5d3620b4306a7a108517820a0ef4d8c7ffc2ac6156b0eb5834cc2e660bcb0f758592c1656aab157588344c139a3b0f0fdea10855161aeb18b7882d1411c61fff04f187e4cafe21f7d0bfe8263c2f0a63e9125f85eb451ee1689053a6aac6168a08e3067187ffc1446c8b15a588278c3f26092306298294cd41209130be7831b4184ab0110b66828156261b4b184b68338c3ffe0d1304e6997c4122627df1d87822743d5aa8215458cac5c1a9dc8b18ba2825b419c61eed3bcc82c8c1a263f0f0be7702c6134e0b450fff87ddcf25a0b35056c8e5f4ce05cf31cc4891a7c141df731de9885774157a26810ffd8301c2c0e17eb050d8246c3d36085b0f0db8cc5a66216f70ef3accc6baa6b690e998de4b52663833105a278cc6168a17c73c96a0cc615b2397d35f66f4c63de2ed310f84bc4c3da631ef10671bc4c4119a0ccd056685e5c2fc6ed1104268779414f617eb067d857ec3d0ee631068682c3414e20ba2f898c901dd5a1b131841185e4ba2630c010ab6825942aca161d0b2087ea419d20918ef18c7bc419c6ea310fa683334159a1de30eaf82a7c3ccaa630f318c2f95d741a631fb5089a043ff6090f0bf582df42ef60b54f518e174567a29bd10fbb8325c113e0a0f05be988d42fc20be13594b60c42bba0b3d051e96ea4557e1ffb060392ea4140617eb050d946a43fb60947042d82f6c148ea830ec18e2b45312260d91ed46a0c6edda0a0f0b7887bc4168a174505be988d4761e64b90bf0820b4e9d20c8504c78326411120d4f0bc98b334109256e90621858a4181215630b02825aca7d27aed304d66f4757a2cad1067b6af46157a24076f109f564132db3d1860087bc42ac21d610bb085f1c2f4e09a70f3282af58ba21e7d0abe855b5312227df0b0e82f94186ae5d1867d95ecc15f5c5d1a83487d530ba30c010f78827a52da215dd7f68855842ec217a704d389a043cca1ffb0bf585dec3eaa0b7d04137fb46168a0ad96d68b8d4472fa670313409d46525a21e0f78708763b2da30b451203bab44134e0ad96d68aab44ce05dad18fff82cd548a1ead1cc48a118355a3e3511cbe72b463ccab2d0c568c336c6cba58f2d968e0c45a5a3b191134064b47462226810ffd85fac14f68e90fe68f634413d2be517868ae34559a37d59134087fec180e16070bf58286c12361e9b042d8786c2c9a3bbcdc68ccadc3e3dd8d18fffac344446e3d37055e91a9de1a332b70bcf6c3473542be50e868c2d1415b23cd92558962c47f060c4affa8d7c2c3eadbf518ab683074a5359f518600855b43f9208290614828a418eee690eba8d10cc2ad997518fff85cd4166a090f121482d142df2e3511cbe8283c111e93510f079afb42bba17e720da64d462fce469af1a8c5bc4168a096d047187ffc2c6609330599832ccf25a1e33069985ccc15660c4b0495829ac12d61e2b067587aacce625b990ab18258c3dda4de330f18588cdce21f42e8a8f0545fca2b2c15228875db82a3581f522885bdbfca39c215f28c5e8d48a21df753c8a800411edce5185a285d1564a20967732882f65e4a1e65185a2a2944134e9591055e82be411f21e270693aa947312294e128cb62946168af251e22885f1b64a3156d0671a9e443b7a0bbd0bde8295c2bc69c514228ad14338a30b450ba282f6530a21ef70b7ca5c4368a3a4510f7b87a7c157a2e3ed228c2d1588a316f95688611463b6a57d54c28aa1443d3d98518ba282f652f21a8518600b5e44401e17070f838221c2fd6081b050d90f2c17d60cfb0fbd85fec2db61ef7105f8d2c42aca1641065096e23af230abd4bc8d0f2c3dede79184269c56b4f230c010f7882d142e8ad5910b7c82be411f28d910ba887d443bce0817060b82f653b22177106528325c157a58f34c4898d1b3b231e9b24df85fac3ff65ba8c6c8c90a53622b591d11087ddbab23c59174c8656462e8a0bd9055ea9a438b23174556888779c17b2a691055e8325bd323c9915688890a39323a6914d88ab445c321b191eb4887feba3231de50ec687c53c3231f77217189a0453fe5d530ffd8581c2fd6091b0f4d8786d6d218e918f328593453b9b69184268faf3ad2317eb0ec68e773cd2374ab066b69a461802156d614885a943b4a0ba5061b87cbc2bde1def5948a800419ddb291845a87dbc112a0a7b4270879eb85231ef14e4885c243e1257b504d36724618021ef15048825442ea21f51068482c243dce171705cbab4443bce0c97704885ad5a12198918ffd8301c2fd60a1b0b838291c7c024830e848d93a4109a08f0f048d11fc2d2da091f7888585c2fae172f0ed7ab445e6c21d76f788fac441a9a1d97045b827bd3622ad110b7b65c462c660b330659878cc2e660ab30495825adf2219b1184f4afe83d62357b5064f85dbdfa2209e94c886cc462b2aa001198797b555d01a3118b5a8901c9d19831192038d723fa2308970b1bab4443eed9d119203bb446109a5cb2d688c2d1415b2e5c121e5858cc16660cb30f1985ccc1566092b7c88c33ac3d5667314a106644610029aa10640b2b851223a001054b7c4461a2e1eef5fd0744462de208e37af0857e43bf20bf97408bfd84168a17450671b6044149eac111f00a684419b21ff7054782df45e5a75330afe82ff4565e4832cd08c2d1412da17ff06128d27c1496164b05a1834cc2e66168b05d5875ac3e721e630ab185c7418ba1fdcd608c2d14108ee3210bf582a3c19b60cd90b8c83094693e1629052582d0c62add811f210a6046d25e3e00f408c2d1415f208f90527a5f842b9db011860087bc42e8a5ba90ffd8301c2c0e17eb050d8246c3d360cdb0edd8216c148e1e1b19108f80505c197e18f7885d14116a64e940f082cf4147a5ba90ffd8201c180e0a070b0385fac10360a1b0b0d8246c2cb608bb054382bec118e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb45056c9da3384531f592eba608a62e8a09356a14857dcb4e21fff0b9a8597c2b3e93310aeea7443a853174505ec87ffc2e6a165f7f108567bf05308010bffa1f242d021dc90f638571c3dce17d7061b822dc2d6e1eb70edbb2c042f46b7c95988824dd5f92766d67f86bf262e8a1f250b1b82134dd35b7c9849a85d143ffe1735049bb80057fe187c98bffb0b24ab3e8dc965e48795c176e5e1ee5e4ff72413ce0837051b82adc136e15b70b3b9d54dbb92bac8fee4ecb04b03e9dc8eee4c22d5eb919dc9a115832d5eb91adc9b40fbcd8417ed8dc984e395f2beb930b4560e49527caf3657cb2f85aac05fea2171f58e482fdd5392a2c904af6a7262e8a422b2e16a8883e3930ca562e06c7262e8a0bd94d8888565fc42422ae0e4c30042e8a156d0fe4820a4138e09e7051b826dc2b6e16773aa9aeb250d920bd9065ea53843c3186c98ba2986653ea1bac98ba2834dc3c6e08bd71648335d3ea21f590eec8276483365a2cf164e36042e89a2c9856ca9e03859317ff0bd1a93242b7a1e67062b826dc3f5e1fef04efba7043c7db4c9860087e0412ceeb710ed369326100216f10bffb5d2411020c61053085984158e09c70b938329c10ce16670ab3a7d25a1c215952065bfd262e8a0bc705ecb44433e9317450f53a3d259e931f2524a363d263ffe084d3f4d8e8dbae9317ff59a485a94154e1717051b85cbc13de17ef55a48307bd693173565a46ad271692176ee5a4effc411dd8b498426951e4f63db3498bffb45243ace1e5705db829bc143e0bdf049fbb5242b2a6f36f6a4c5ffc14be854946a4c27dc2ffe099f04268a1f4a8f27ae30f9a895630a93792d7c2485ffc133e0b45056c8e5f4ae4215dd04268779486b1d149e844b1225b912b8497f248207d0711fe49ea24ad92410be16af047b9e4b43e3e93310aee95ed36c9308b50f788338debe217f906028229c122e1d773c96830042e8a9331065785775da22084d3e17829ec2cf650310bf58206c17d6083b5a2482a0c194a080f197082bc463621d98da24c2df4101dd4498f7b9e4b526621e9f0aee82134e0b5f849849aa91437093156d0671827a5371217ed0ede82ef42f7a0a1304b38295c2bc60c5f7fc485ad43d3dff89860087a7c157a1f030b8387c1c110e17eb040d8286c17d60cfb0fbd85fec2db61e7b6084882fcb1a60b18cdc4c7bc50712b3895ec485c2564e21da6d9c4c24d4116a085f0b578769c2d2e9aa0c1c4c7cbd2b120ceedec4c338deb12f36172c4824d43c26b271042f7d6263de20d090b4ba5626116abff0f2c4c7bc419c6f361049aa0a243c120be30b57b2624157a0caee4c4c32bc2b22a1890b8c8276c1236157b7688686273512ed110ab6829ec2cf6157b371785fac1036091b05f587fec3e36175b0fbd85fec13b6161d1ed4b44c43b3a1ea9334466a26180217450ab6827b413faed1104269f0bd834250310ee0a868419058289d93887c7c157a51b4ee44c30042ada1fc90414820dc156e15b7069ba122549120abd0f1b6922749c21e18e244fa4243ffd84898600855b43f9208290614828a43b8e09e7041b82adc2b6ee690e844c5d143eb21f2505ec877642fce16d706078209dee12160f324f973bc8c565cd8fb84c2c3dae11b7098b5a87ddbae130a0f0b5ab4544101e9750e384c5d142ada0ce30bff82074183a16830ff18204c18261767047382d5c3f6e1e1f069f832fca53617a35284877dcc85ef5090acaa64243bb2088efa84c7ffc3cbe635f069a92a7cc93da5098ba282f6412e2d90927a38797bb21315954c84c22d55211e9098b9aacc43521317454084a8424194a32210bcd85fac2e0e4f32d084d06d43b3dc109b5a983003021315dd7304877dc168adad1056c8767dc6a29331066f879942c9a96099982b4643cc130abd0ecf69826168a16f9057c823e43bee1ecf0f178767c2e8a0abd7604ac02518120beb0ff5824942e4a17eb040d822ec3d7615b93e79875e3d8131f6904389834c69618c098ba2ac02417d61feb060d85fac10360a1b0f4d822ec3b761ebb042d8c884b2d20a2505228fe44d7d1b0098600889242c820adb069882aa410360cbb0edc6ffc74fe215c70f73830dc116ecff1d110858db1fe32681217187fec53fe17eb0f4daccc34fe3f5f10b5282a9c2e2e09ef0bb7bb1c4baa69d11134090b8c3ff629ff0bf587a6d07e2fdf1068a8faf307e30b151f5e7f7c62ede9df11203822533be326810ffd85fac14f6084d0f8a7d7c61802156d75b887694174a17a50b5387c5c3bde1d810af682b543ede0b4548f8b2bc51de20abd0b7c85ddb23e3174506198f804108e17eb053d85dec17f608950f8a8780c2c9a20bec778c2d1595e215dd055e85ddda66216ef0b2682b643e2ae351053d8e5f42fd629a1457872bc6f3ea5d58c578c5bbc2c9aecf1042385fac14f617150aee8303cea320b7d0f4785ff5eee1ecf19f00b63c42e6245f50aee8303cea321e8f0ba28338c16fa0b051fe79d2246b1dd8f18ba28338c129e66130aee9ded4c7ba0bcf3dcd8303cea320c1905388568c16fa1e8f04348244c188a0c851dd585facb415f7718f788211c188e1e470bf58206c1236177b057d8296ce2266aed061a7adc63de20b450671ac9c42df20af9047ca25c56ae21f4d046682b3414ce17970467830bc153e0abd45d09165c83e6e630dab8c30043de2f9710ab0875842ec2927104d37e5c752e20817060b8325c157aaa50d4b8ff8853b620d4ec4b8c5f1c3bce16f75ac8745c618021ef10ba28338c4d0242e30ffd8201c180e29ff0bf58206c14361e9b0b2d876ec2ef61d5b0523a29c412261f05153b82914f1aa08890b20878c410e21770c538c7bc4bad21744d938f78c43b6a8c70c938c55b4157a989172e8a71c42c3a1e7d04b2b174338e309fd37467b1c63c369921048d900bb18e3f731054f87ffd9ca21ef560588269c192e0b353274aa1c42bba60d97a508283b50e3096d679882cf4147a5ba90ffd8201c180e0a070b0385fac10360a1b0b0d8246c2cb60cdb0fed822ec2e0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef9906a687d34199a0acd0f098219c14ce1d970bcb822dc156e15af04f7877bc13be15df041f830fc3bc61d5f0b6485d153ab20bd90b7bb0564153eda590bd1859343cca16b554ac67566168a1fff6d2c85e8c17a60a9f0b26a79642deeb959049a85ad56d428cc1042f6e567b4b217a360ac8799552b3b1590bf587fec4d02d6a0d8acf69642f46177b0b7d82a1cf999c15985a287ffdb4b20bd3394f8217b3cb31fff6d2c85e8d36220abd6b5085cd410bdd65985a287ffddf32da590bd182f4c2b2a16b56f18769662ffeef997e2c832fc3ace1e5705db829bc143e0bdf049f87d7c157e1e4d230f7f166168a1fff682c9e07c2e8aef9932c582b7c3d7e1f3f05b785c7c3eae0b9f05738593590b208a506528f80485c60cb5141f721666a2617452e16832d483c1d059f7cc820dc156e15b7063b859dc2e6e75530f1b859357531ef998fff876d53532088d0f46bae657732a799534c9962b4f3317ff0edb831bc3c7ef398ddccc75bc2e7e0a7779cc7ae66168a1fff04e385b24af95f3998bffab6642d4a0aa70b8b828dc2e5e09ef0bf78307c3c3e0b1f398985dbb5b3317450bffae664197e1d670f2b82edc14de0a1f05ef824fcc63e0abedcccc2d143ffea69964cc85b25f281c99985a287ffc2d92559f5fa89b27cb03eff51264f95e6d65825f0b211585c7cf85ad69914deab724aba6fb2110ac75a67c442589f04af79a66a8f24fbad34cc20dc156e15b7063bb9b03753308bd32cc9e52b35330b450bff87ffd143209d305e982b142b8a17c50fe282094ab3ecb0146e4a7605b13216e704f3820dc146e0cb7055b826dc2b6e0bb7043b831dc2cee65994fa8832f4e23dd8998bffb14659132549f0f1f72267a632eb195fa8be504be166c9f2c0fbfd44993eab0133e985c7cc7426b791a64ab7243ed61e3321159f0b410029b190b5a8e5f492a60a510aee828648a625730cd8cf1e0412bdeb198bff832fc3cae0a6f050f82f7db231d3198bff824d55a3208bf065f8595c3cae0a6f060f8287c17bef918d68cefd45f2825f0b2c0fbfd44993eab01596085c7d9231c5198bff95e6c127df9198bffb2465b2330abf254585ffc3f1a099ee48cd7c2cd93e63a11a56b046417ee2159480c82e7b8233174505cf88564b85a17451cbe9a74c2bba2681069e830f4191e0a190ffd8301cbaa60b7d0b1485fac143650090fed876ec17b60c853afc628662de20b45047185ffc3ffeaee90404827e42bf21df905fc82c9c3e4e0a170f0b82f5c3fae0d2f0597856bc175e17af0637859bc3cdedee90bd185b25403209350b9a82abc115e90190abb85be5a1a190198ba2b806617b2fe20d00cc5d143ffe91e96868855dc17b2afe90f66b47a35fd30b4504b687ffc3cda6b31069582cac19b20d330b9987fdc151e1ff30b45875ac115ec0e11d00b8c84ea660cdb056d85b6c3db63e01191085fac10360a1b0b0d834ec197617bb0ecda27a58bd20a4f05a1822e43e7217d13357717a63de21745058287ca4154a1e45062282224147257dcc4f4c558c1686e7910527747a7a2220aaec8f4c2d142e8ae6690b7c82abc2aee0bd9740877ba6168a1fff0b64a76035dd316f1047185ffdc1d20d4d05a685d343f4e0c670acb82e5c3e6e0cb70ed787bbc2bde16df0f6f8777c2fbe1fdf05a287ffc2d921fff364f831b42f46092b0595878cc2e66163304558782c3ad6f8e9049ab43a4116a1f9f4e90a5644193df8e9e47487e7d3a420c9f151ba5645a1d1c8e98ba2b43a417b2fe21064f743a615ee3d17354d783a6168a17ff5d9487714178abb69065f8759c3cae0bb705378287c17be1e3f049fb99a414be561f05a285ffc2df28d48ddb4c2d142e8a156d0671a75a4103a0c1d05c185e0c1086081306098239c16ae529b0b7c877dc17b2a608ceb4c2d142e8a0ce368b48784c10ce0a670ecb85e5c156e1def04ef8577c107e581f733485e8c2df2085f0b7b82f65e6c209355ff8745a71e52a8a94f34856f43cce0c570fd787fbdd381de69849abe5c33cd3e669673485d5d4cd1ce6985a285be54cd216c7058bb64a4152de6698acaa74834cd31ef105a285d1419c61591663485fe43ff2080504538245c3e5e086f596085be415f208f90ebb8593c3b9e0caf05ec82af48b2e27777c30731a6168a17457bd485afcab3ecb0146e487cfc163e171f0fababea413d21f79202d824bc84560cb52e16afea4cfa6397d2e798257cc85a5d537638b45c37f5321592ea9bb1c5a2e241b4d7d4c2fdd5b92093558e47dea6168a174504b687ffc2df20af9047cb8ea415da0b670fb38755c123e0b3f0afb82f65b14209350b9abe5c42cbde3a9840085d143ffea5a9044083184158e0ca70b3382f1c17b295a9049a85cd5f2e215a6cad4f43842b2ad110d2d4c5d142adabea90bf68259c14ae1ef705178333c17b21e9f055e832d4401e1707044385fac14360beb0b6d889237d5317457554824d56d520bd905bbacc456e1208f6db54f1aa42d4a0aa70b8bbc44416edc6a9d988822d51ec20cef047b85a5d5241eaa98ba287ffd05528ca90ae387b9c186e08d705eca6a85d1527072c154c5d143ffe16a5055385c5c16ee0bd975a4a6a83195317451c14ba2a5a3820b4f5a64a0e2411ee1f1f0b4b82af53022461178907a2a62b2abff0d454c3004168a17450ab687f241052083704db856dc2cee87290b7c8335c17b21e370b5a82af529c21618c794c5d142f460a332f85820dc2b6e1e37045ebeca30e53d1c1069b7eca6cb32662add94c2d143ffe16c9040085bc42ffe1fff689483204150209510ef885b1c2dce1617058b8765c3f2e08570b2b8255c2aaef9410bd1a14a4126a42f3044b8213562525e9ac294e2445525216b5044b764a62e8a15e705ecb2b83525308975894bb1c51fe2a090d894f3d242e89d1298ba2825b411c617ff6384be0a415da16ed0f7182d9c3ece1d57043b825bc123e083f059f822fc993e3a4f04b5875ac3c6617330b19a08a564528a2905ecbc8a314539b117914ce5f42bedb229e114a6c442bee) (ReplayFast.packedGroup 6 0x41f6d4c2efce5b90aaed90ed37c6162e8aef995f9cb72155d0a1727048b820dc10de156f04d7832bc69eabed8d742fbe657e72dc85434282b1c138e16670bb382e9cbcbe1ea6c342f7215b50a0cb76a0276a17b90a8a85594287f7c40129878c542f72144012ec84d942e4a144012bc84c942fbe657e72dc850f6f8557cbcbe0c9ede42ff5e5b90b17ff606c82f7bd90b17ff05cbaaae43cad8c858bffbbe65c909b4858bffbbe65910ae4858ee48571c3dce17d7045b87adc3b6e1fb7059ba47e42c6dc8858bffbbe653e0a0aa70b8b828dc2e5e09ef0bf78307c3c3e0aef48fc85dbb3e0b17ff77ccaec1413f21f270f0b87f5c2b5e97058bd7831bc3cde1eaf5f9c9797c115dbb0585a285d142ffe1fff77ccb69642f460bd35f9caa414117e0cbf0ab38759c2cae1e5705db829bc3bbe0bdf0f1f824fc3ebee5f90b7c823e415f2df6104fb858bc159e099f2d4b859343cca1f25737c6a417df32c0d97f02856f43cce0c5704db87ebc1a7e0b5f48fc85a7bfc0bef996b0285a0c3ece1d57043b825bc167e08df48fc8567bac0bef9975028319c172e0cb70ed787b7c3fbe155f48fc8327bd40b940505a285d15df32da59460285c9c2c2e0917041b821bc2ade09af72fc85be43aee0bd95f9cafb64195d8c05e20285d9c2aaed4059004bf5e3280b1ef10b848239d880b0c0105a285d143ffeda590bd182f4dcbf21dc505e285be411f20af97334abfe42f020c610b638259c2f8e1da705ec822d5ebe1aff9840082d142e8a1fff6d2c85e8c17a6bf3949fcb2fe42e020ac70b3382f1c2b4eff4905ecb79a397f3ef995f9cbf5e412a2085760ec64fe618020b450ab687ffddf32da5905e987f2410520c2905148271c2dce09e70adb85cddb2f28728f2fcc80242ffeef994cecb87e418c20ac704e385c9c10ce16670ab385d9c174e1ea748fcefce4bcbde1f98bffb4de53df21dc7041b82addfaf20bb6cf7cc5ffddf328cf90eb38795c14de0bdf0fafb1be4133de6f9942d8e06565f1c6f98bffbbe657e72d2f904f4a076414be1e650b268a16c660ab2f98f9a85a53a5f317ff04fb85ffc2c9afcf940ec8297bf9f30b450fffb696417a61e655688824d52f718cf98671b0365c9f2161304b3bf5e3c9f3df7904f485d15df32bf39447cbf5e4122e09af06578d3d5edb188f98f7885d157e72170904d3acde4168a1fff6d2c82f4cb25e1da6efbcc7bc42e8abf396dbc82f65cef2170904d3b596503b21da6f3bcfbe657e72fd79048b826bdedb20caeedbcfbe657e721f770be3875dc3bce5e5f067b6cde661aad658e9bcc338c2ffe081306098239c197efd79860082d142ada1fff77ccb696417a698790fe4820a418520a2904f3856dc18ee17376cbcb92e41a6dd9798f1b859342d6a1e6532cca45e4157a1e19155593a3322f30b456d2c8335ce95616f9056cb91e42dae0b450ba287ffdb4b20bd305be992650cf20a2505828575cc2367f1ac33cc7bc4168a17450fffb696417a62ccd0fed820ec1476163b0bf58206c2c36091b0bcd8211c17761f070ba3823ec761e0aa538899d3a4111215d705229846c3bade4798ba282c946442179b0bf587f6c599a16d6cc3cfbe655572c079066fac1e5ef721d9ed83cc2d143ffeda5905e9b92e43cbdc07985a287ffddf32da5905e9b9ee42ebe8fb9725c8317b1f731e9f7bdcc59342d6a1e654bdcefce52c11e7b9c5dc82d143ffeef996d2c85e8c17a6bf39379b85e7cbcbe1f1ec5dcc2d142e8aef996d2cafce42b2af5b92f2f85ad59b720cf70b7cab6e49626d658d6dcefce5bd71cdb98ba2afce5c031f5b98ba29ee54168ada594f5c827a42df20b450fffbbe65b4b20bd35f9c8227d23720935568882b64111afa38c8dcc2d143ffeda590bd182f4d7e72e8a96f5cc223542719eb985a287ffddf32da590bd182f4d7e721f77044fa6c44126ae8a90446929545fb63b096ba894d4c785daab9860087bc42e8aef990ba887d4414ae0b5704cba92e43bce0bd9064b82d143ffeef996d2c82f4d7e72164d055e8919d4622e4b9e960b336349731745064b85935c17216b53829823c57e721e9b0acd85fac14361ffb04238221cb101e0b985a287ffdb4b20bd3394f85a5b7e730c010ab685ffddf3216a50ed282e942f4a1fa5050e8329c2d4e0b170f8b830dc165e1f2f0af7877bc3fde081f050f8247c1a3e16ef100485d1484161f6f0b26bbe64909e0b450fffb69642f460bd37a9c99e1d0711f5398fffb6964151a91390b5a87c545e0a0a7b0b3d879ec2fd6081b050d87dec110e69f5044182d54105a71d4c89cf69651e820ceed09cc2d142e8aef99056cbe8e4113e179f0b5aa38e4114af1c8c71cf9a65d8e229ff2ea98f81c4d021ffb0bf587a6c7d79fa39faec87a9c3e3ea2391782822d4a6a64333241895364c1b2088710228faf3447317456d2c85e8c86662f05621c82c946442179b052d85fac123617070f238283c16fa08b5230e710e63de20b450ba28338c3ffeda5905e991f2cd316792b125c8ec243d36099b0acd85fac10360a1b0fa38796c1a8e088763ec99c0c141e569b06a785cc4e9d20b0510378b07c1225c7d99cbe858cc16661e330b998312c19d608b505a287ffdb4b217a305e9b7764131e525d05078309416fa0a05230e777662e8a17fd0441855f474b20a2513137d7662e8aa5d90ad3afb643bb2160ed2ecc5ad46a264c9329a9b69642f467f4cccecc5ffddf3209510b6385b9c2c2e0b170ecb8215c2cae155760ecffb643d2d81d98acab3363fdb35e5f044b6fb673db2172f566867b679db21daf56686bb662d6a92d0e76cfdb6412deacd0fb6ce4b643cca16b50b26b4b442e8a768b053d879ec12f617eb050d8586c17d608870ecdb4b64194a48b2e96cd17c4c22592d9865a82d143ffeef996d2c82f4c401288d9726cb33642d5ed8d0e66cc2d143ffeda590bd182f4c2e6aa000f26cc2d143ffeda5905e999e1c168a1fff77ccb696417a616af7e6862366168a1fff6d2c82f4c111ad2c10b579890b81b31ef105a28338c3ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa5ec322c79943e6ab4850446b72152f71ea45e022a4915a48a16c7055387d9d6f09d245f622b0913248b16170b97825bd6f09c245c622a5114138e16e7051b821dd0d09ec458b418555c3c3ef184c622c599c10ae17ef059fa1a13288bef995f9cb7215a08ae84578c285c5c15de5e5f0bb77a117df32bf396e428755c11be5e5f0acf74117df32bf396e428254583b1c045f7ccafce5b90a15bd0f338315c136e1faf069f82d7cbcbe169edbc2c30043de20b450ba287ffddf32da5905e9afce5690adc8578c285e0418c2170906338259c11ce17a704d385b25db0adb7905ec82af54622d2c10ed37b61613d228d505a287ffddf32da590bd182f4d7e72b485044685634151adc8554c2856542e6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdc8544a2827e43e4e1e170feba5c13128b17ff77cca3215d48a08bf0ab38759c2cae1e5705db829bc183e1ddf0f1f87d7c133e864505a285ffc3ffeda5905e9ad215a582) (ReplayFast.packedGroup 0 0x5ffddf32))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 7 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 8 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 4 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = false) (b68 : f 68 = false) (b76 : f 76 = true) (b92 : f 92 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 72, 136, 153, 184, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 72 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 184 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h72, h136, h153, h184, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b92 b103 b107
