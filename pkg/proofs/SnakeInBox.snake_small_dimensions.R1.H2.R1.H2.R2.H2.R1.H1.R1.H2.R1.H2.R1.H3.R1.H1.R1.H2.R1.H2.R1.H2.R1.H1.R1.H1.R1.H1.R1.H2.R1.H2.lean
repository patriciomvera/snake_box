import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 4496334851))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 118480929112868742923075716)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 113810124955783)))))) (.fork (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893919480815894662)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 122109329903209914249134212) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (.fork (leaf 3959660571) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 86322065875085)) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 34636696870927) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (leaf 35736342749201))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528088969221)))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 1400875) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (leaf 25841409253391))) (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (leaf 132504104607917)) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (leaf 33538661720085))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (.fork (leaf 134702322573477) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 135802102669463)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 69823350956087)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575921)) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 12953460897) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128107668906181)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 120410416455883) (.fork (leaf 113813212455051) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 121509793849541) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130306960629957) (leaf 121509793800333)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 122609439695047)) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 101553901350691461298487368)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 1761367)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804250415303) (.fork (leaf 135804250415255) (leaf 142057860602721072089546950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (leaf 66526426882121))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 142662397276985583665217688)) (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103053652125))) (.fork (.fork (leaf 1826911) (leaf 52232641437727)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579551)))) (.fork (.fork (leaf 140202699514015) (leaf 123710025212121)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179297) (leaf 123709890961569))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (leaf 7181459523))) (.fork (.fork (leaf 7181459491) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 110016824881924623630630988)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 1957999) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507057856689) (leaf 149916247450678124873580752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456654004) (leaf 151124878140404171691163828))) (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 140204310323415) (leaf 140204310323383))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729341059218685667492022) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136905775325369) (leaf 136905641238745))) (.fork (.fork (leaf 136905641107641) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615675) (leaf 8523833451))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16846315755) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607277))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4292877) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4210967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (leaf 4358447))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4211023) (leaf 4260175))) (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4227437) (leaf 4243821))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4260223))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (leaf 4440461))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (leaf 4440517))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506063) (leaf 4407763)) (.fork (leaf 4473299) (leaf 4407767))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4473321) (leaf 4456943))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (leaf 1925267))) (.fork (.fork (leaf 16107044883) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12214255651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 123157382692916)))))) (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 12080537652)) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 12214755382)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 131955086458956) (leaf 16309125196)))))) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 14362042454)) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x337196b088dc61cd23d7184b48b5c61bca35718bdc895c62f0a397184708cd0252e309e50bb24c5c61c4a091490b8ccec41a193e7186868b9c614a23bb09b38c254c4ce308d31d38c5e6413b12a7184e4839f264e30d310f58489c617623c718bf58b1c63fd634718605891c61c1638718f8d8a1c614963071987082fc240e30bff05ef4fec618022fb19ad88dec61a1227b18f60829a277631fad15d8c21442f2933b1841688ec6185a0b229ed8c38b45b6317ad06664d6c6180225b18b888e6c63f820d0894d8c30046363172110d8c32842f293eb186008bac611c22cc09b58c30044d630bb11d58c2c1455630c431958c2944456325e11e58cc38459632de11a58cb50449632d111c58c914451630e3d1858c256c41630b5b1f98c302c5e630d0b1b98c262c4e630c4b1d98c2aac5663096b1998c5a6c46630adb1e98c5f6c5a630b3b1a98c322c4a630bcb1c98c7dac52630ddb1898cb7444263080d1f18c28345c6309b51b18c31d44c6308451d18c351454630bf11918c2f0c44631fa31e18c35a458630e691a18c5b4448631ed11c18c2a0450630b811818c2f6440630ae11fe8c9f445fa30b651be8c27943d2927d186868ef461cda2bd18f928cf46199a23d185018f7462e5a1f8296e8c30046ba30bb112e8c2c1473a30d0d14e8c310c63a30a5110e8c95447da30c0d1768c26d46da30c751368c2fc475a30bc31568c2a0465a30b811168c214479a317951668cdd4469a328d11268c269471a30e6d10684a346160a30d185ea883465ca23f518fd18bd462f0a0d689ba8c2c144ea308b51da8c5cd456a308a519a8c259446a30d691ea8c26e45aa317851aa8c280c3f45255186008e546160a295186a28c5461ad2215187348f94613822e5186008d9461762265185288e94676222a5185728c94617e2225185c08f14610a22c5185708d14612ca17949228c307470a31f1d1428ca20460a3169b1028c7a6c7f23099b17c8c302c6f230e0b13c8c342c7723095b15c8c362c672316ab11c8c5b6c7b23173b16c8c392c6b23083b12c8c28f47323095d14c8cfa446323080d10c8cba4418193e9186f28ec425d230c011b48c2ec44d230b051d48c310c55230a511948c211445230d451e48cec4459230ae51a48c2fc449230bc31c48c5b4451231ed11848c2e0441231fa31f88c2f645e2308511b88c280c4e230bd50bca4ec4618022b1185288cc463d2a231185ca8f4463d4208509688c30046a230bb11288c343472230c431488cbb84622309b51088c5ed47c230ba71708c7a546c230b951308c7a8474230d6d1508c884464233be1071e4884618023c1186868b04612b6341186ad890461816381187058a046101630118b4d8804613d63fe185a08bf86199a37e1852e89f86144a08149df0c294457c3288119f0c7a6c47c30e0b1ef0c362c10a12de18bf58d7865d421fea92f0c7c6c73c30a9b14f0c302c63c30b0b10f0c5a6c7dc3175b15504bb86176236e1907089b8651023ae18b4d8ab86133632e1860588b861a163ce18f8d8b3861c9634e1987089386194e0bf09c70c384c51c31ee30b794c3865f820b049070c38f47ec3095b17b0c302c6ec30ca7195049d8614ba0ccc9db0c343456c32d6119b0c333446c317fd1eb0c5bf419692d6185828d5863f92256187348e5865d8208ac94b0c343462c30b9510b0c7a547cc31f911730c39b46cc30bd504d2499861a1a3a61852e8a9861bca32618666889861cda1e949e30c2ec458c30c431a30c7c6c48c3095b1c30c303450c30a3d1830c38f440c30c751fd0c37945f430c1d1bd0ca2044f431e9b1dd0c266c57430e0b19d0c342c47430d6b1ed0c7fac5b43173b1ad0c20ec4b430b951cd0c7a5453430bc318d0c7e44434308891f50cf50413492ea186058da861c1626a184ad8ea863d362aa19440838f265430bb11150c2c1479430c4b1650c5a6c69430bf11250ca204714317891450c29d461430e3d1050c30347e43175b1790c2c2c153537218570829a24e431f1b06064ec8618022b2186868cc861886232186fa8f48619ea2d2185e18d48612ba2521851e8e48612b6292186058c4862d36212194408f8862d8a2e2184e2820526c433fc10f4a4988618863a2186258a8861496322186a58888618163c2187058b0863e16342184ad890863fd63821851d8a086147a30218f4a8808612ba3fc1867a82f0a5f8317891be0c29d4181927c186008ef0617622bc185208cf063fc223c186088f7061b022dc194408d7063d3625c187058e7061ad629c18ff58c7065a8221c186ca8fb062eea09a49760c5ee46d830b051360c36e414f93ac186318230a55830c011960c39a445830d691e60c270459831f6105a04d30611060cb49260c5ee4196938c186b18234a51830c011860c343441830a511fa0c25245e830d491ba0c3a044e8317811da0c2b8412d12b41863a82f0a66831e9511a0c32d47a830bd50fd14b5061802354185d8895063fc23941860882e5252830bb118a0c38bc428317fb1f20c7c9c17e12e4186218d90613ba26418b7b82f0a74833c411520c20dc648316e71120cee04186d3c4186868b106113a3441868e891063e2e38418bd7833325083175d1820c7b744083086f1fc0c21542e292f8190408de065d0227819440824f277030d0d15c0c24746703081d066648e06160a3d8185ff8b6063ffe358186cc896061732398186db8a60617ae318185f4886063dd23e818564831725d03169b1b40c266c4d030c0b1d40c342c55031f1b1940c392c4503083b19804f2061ae22c818f808d20616262481847187d8a710308fd05c64a2061a1a3081860e8f0024103095b1f80c5d6c5e030c0b1b80c2c2c4e030c4b1d80c5f6c56030a9b1980c2ec446030c431e80c28345a030e0d1a80c31d44a030a751c80c2f0c520316f505f84c4061a1a210184058f8062e162e0186058d8063e16260184ad8e80617362a01849e8c806147a220185d68f0061a3a0ccc9600c200468030db11200c258c700309131400c7c04600309cf1000c2dbc1ae1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cb987058356a5973080517844d2e62e6e24b984f682c7a71730bd7145cc27b43f9d30b987058332a41730c9b1f9ccf8e414192f3985e18dce61a9627398f85828ea7673177d04614ace617623339858288ce61c963d3985d58b4e610d6353985ad894e617e23939849e8a4e61912313986ae884e61bf217449f1cc310c5c730b5b1b1cc20ec5bb1263986d1838f274730c43151cc202c6473090b111ccc40478730c0b161cc342c68731f1b121cc256c7073083b141cc2834607335d90706480e618863fd984e58bf66179637d9860589f661a163bd98bed8af66193633d985ad88f66141a3dd987068b766127a35d99b6c838f24bb316e71cecc215c53b3215918ecccb6443b3332904f94fb66125e2ed9856f885626db30e231d6c49b661a161f6a9d6cc368c17852ad98f488326265b3090d116cc23b479b316ed05c64b3667332093c9a6cc26cc49b317b31c6cc358c51b30ae3186cc5d4c41b30b531facc7e6412b12f5984868dd663eda2759857682e3276b30db115acc210c66b30d8511acc5de47ab31f7916acc35c46ab308c312acc364472b308a314acc394462b30ae9044c48566655208429f2cc302c2fb52e599a4c82f0a6cb30c0b132cc5a6c19993a5984008a966121a32598fb68896615da3c5986308b16612c2345985c6891663e0238598fd98a1663dc616e2982ccb6641a19205985e58fe663f962f9986858de663e162799864d8ee6616b62b9984758ce6611ca239987068f6662fca093c96ccc82046b332f8112cccba0473330e3d14ccc297463330a6d0666486661a1a3e9984e58ba66179636999b0c89a6618163a9986858aa662d36329985ad88a66127a3c99871e8b26614ba34998b6e833324933093d1c4cc38f45133095d184cc277417852099865a8fc661a16171a978cc7b741999371985e189c66199a3b19841d8ac661a16099a998cc300446330d0d1e8cc310c5a3309491a8cc35244a3309171c8cc355c523308d7188cceea4423324091f0cc368c6c312e1986c8839426c330c43130cc272c74330bcb150cc302c64330d0b110cc5f6c78330b5b160cc2f0c6833095d049e490661762381986218a066189630198bed8806617e23fe985e18bfa614ea37e984ae89fa6127a3be999b48205257d30d0d19f4c310c47d3080b1ef4c242c5bd3170b1af4cc4044bd30c0b1cf4c342c53d31f0b18f4c297443d3095d18344fba610022ee986d88dba610aa26e99e548eba612a22ae986a88cba6172222e98f808f3a61c220d709674c300469d30d0d1274c252471d30d471474cc6a4775130e98400883a61b623f698f708bda613c20e509bb4c25744ed30c751db4c24f456d30e1519b4cf7c41ab5236985828f5a61c0a2d698ffe8d5a62dba1fa292b4c300472d3316914b4c2f24168131698621885a610163e6998808b9a674d236698605899a61c4627209d34c343454d30c431934c202c44d3090b1e34c5c2c58d331011a34c302c48d30d0b1c34c7c2c50d30d2d1834c256c40d3083b1fd4c2e6c5f530ccd1bd4c38f44f5316dd05e14eea618022ba985828cea61a1a23a986a48f6a62dce2da985cc839a26b53087d0591496a6160a39a98b738a6a6173228c098d4c2ec4435309cb1f54c2f2c5d530c0b1b54c342c4d530c4b1d54c326c60e12aa98564821a2655308631d6048aa63d2234a89e54c21545953099104a84d2a617fe24a986c98e2a614a628a98bb98bb22615308011054c24347e531f631794c2a4c6e530bb31394c7c04765308691594c7b2417193329847182eca465308551e94c24945a532e291a94c26444a5309511c94c3194525317e31894c238c2fa521299c608224a7c5323c905e14b8a61002362986d8898a610aa3a2984928a8a618ca322985e9888a62fa63c2986b18b0a611c6342984b1890a6122638298bf18a0a63e02302986b8880a61c220d509fe4c2a4c5f9308e30bf14df2618ea27c985ae8ef26181a2bc9840a8cf267be2089a91e4c31d418193dc984f687ea25b930bff1ae4c224c4b930a931ce4c358c539308e318e4c264c439308531f64c35cc5d9330891b64c7da44d930b191d64c7c6455930c05056e4cb26180222c986868f326144a2cc985168d326551224c985a08e3263d5228c999048282a61930b051064c310c7e930a0517a4c24146e9309a913a4c2f0c76931ecb15a4c382c3fb53349862188d262fb63d49859d8a8225a930c0b0f8d4d526160a254986868e5261886294992f08c5261c7a214986068f926141a2e4984ad8d9261ab6264985ad8e92618ea2a4986058c9261c16224986858f1262d962c498b4d8d1262fb62449859d8e1262f3628498b8d8c1261786204984828fe263f462f8984b68de264cc2278986668ee26115a2b8984418ce26781223898401832d27b130ad906fc4b626188635898f9a89626141a398997448a6263e3631898f7e8862618163e898bed82f0a5d130a0d1b44c5e0c4d130c9b1d44c342c1bb52a8986008ca2617fe22899c848f22651e22c8985a08d2261016248986058e22612b62889871e82f7a61130db11044c5f8c7e130b1316844bc261a220d709b84c36c44e1308131d84c304c56130d631984c238c461309131e84c5f8c5a130d711a84c34441ca1250984988f20272130c011484c5fac62131feb1084c302c7c130e0b1704c272c6c130a0b1304c2da4741308a105a04a8263f460bc29904c382c3d952209871887ac278130d0d1604c25b41351340986978cfc248130e3d1c04c39a450130b5b1804c342c1795200986988ffc615fa2ff18f588dfc6102627f186b18d9c277e30d6915f8c27041cd133f19b58881c247e3080304d44f7c61c1609ea96f8c2c146be30c4312f8c312c73e30d4b14f8c302c63e31f0b10f8c7c6c7de30e3b1778c28ec6de30c0d1378c2f0c75e30e4510b84abc6176232f18b4d88bc613363cf186058b3c61a1634f18f8d893c61c9630709c78c24b43f0528f186008c3c6174220f18b5085e527ee30d0d17b8c29446ee30d6d15d849dc6160a3b7185128adc63f92) (ReplayFast.packedGroup 6 0x2fd586098df561ac627d584718ef5612c62bd584898cf562fc63ee891eac34c47bab0afd16eac24946bab1eb112eac375473ab081314eac358c196531d58fff89b5243ab2fc91caa4fb5671e234f8976ac33b46dab1eed05c649b5612a23ad586f18ab561ac632d5861988b5614663cd5867282c5259ab0d0d1a6ac7c6c49ab0c9b1c6ac302c51ab0d0b186ac5a6c41ab0ddb1faac33345eab0bbd0fc14dd56112627558f808ed561ac6096295aac2c1466ab0d0d11aac36647aab3cf916aac24f46aab0d0b12aac39744771395586d88a55610aa315584a8885561aa23e5585c88bc225cab0d6305e94d95611aa1fd4932ac2f0c74ab0ddd152ac7f6c64ab0e0b072d4895610023c5584d98b156176634558fd9891561ac6385584718a1563dc630558409881562dc63f958f588be563e023795871089e56106230889dcac7dcc572b0af319cac358c472b0ae31ecac26cc5b2b1693158a4d6563ffe1e9e92cacea2416b5399586b1828ca532b0d0d18cac310c432b17831f4ac7e0c5d2b09fd1b4ac5ef44d2b1fbd1b8c4ea563f7a0ccc954ac3434652b0e6d114ac21b4792b0b65164ac5f943fb93495858289256418a38958fdd8a2561b3230959fbc882561aba3f159a8a8bc561ab63715851489c561c163b15849582062562b090d198ac21a4462b1fa91e8ac2b245a2b172905c64d45614ba251584128e456127a291599b482852622b0801108ac7d8c7c2b0a93170ac2ecc6c2b34e5130accb64742b0869150ac7ea4642b0cc913f24885610023c1584898b056162634159072890567aca381586b18a05611c6301584768805619923fe584498bf963ec637e58fd489f963e521f009df2cf79457cb08e319f2c2c4c47cb2b6514f24f79615262de585d98d79669ca25e5996c8e7962e521fa894f2c5f8c63cb0b1310f2c5ccc7dcb21651772c36446dcb17e31372c294c75cb1ed31572c5ccc65cb09f31172cc22479cb21591672c2014438934e5848689396152638e585d98a39665b230e5955482e3241cb090d1fb2c2c4c5ecb3d651bb2c238c4ecb0ac91db2c2ecc17192b6586d88cd961d12236584c4835c27acb091316b2c2c4c6acb0d6312b2c238c72cb089314b2c2ecc62cb32d90434485961b623e6585ff8b9962ffe36658fff8999661123a6586b88a9962f22326586888a01244cb0d531e32c2b4c58cb17990f6c4d196188624659e7c8e196127a2865871e8c1961a16206584ae8fe96688a2fa585b58de963ed627a585e18ee964e4a2ba596a485f6a674b0c4311d2cf3e47b4b093d16d2c38f46b4b0d0b12d2c2574734b175d14d2c7aac634b0b6b10d2c7dac7d4b27251752c7c6c6d4b0c0b1352c5f6c754b0bc31552c7a8c654b09dd1152c2e8c794b17d91652c5a5c694b0be71252c205c714b17911452c5fe4614b0d291052c32647e4b1fa91792c214c6e4b0d63044949c9618863b2585068ac961c1a332597e288c961b463d258bf28b4961786352585b28949660f23925847a83692524b32d91892c9764424b09b31f12c36cc5c4b0bb31b12c7ecc4c4b0d631d12c5d8c544b08e31912c7b8c444b0de31e12c5b4c584b0b331a12c314c484b0b131c12c27cc504b16e31812cad14404b0be71fe2cd7141b612fc590828310a6f8b09dd13e2c2f0c778b17db15e2cc1e4678b0c0b11e2c2bd47b8b1f1b05064b7163d420a889ae2c87144b8b08051ce2c35c4538b308918e2c34446e8921c586d88fb1610862ec585ff8db162ffe26c58fff8eb161b0a2ac58fbc8cb162ef222c584618f3161ae22cc586c88d3161ca224c584a88e31615d228c5862a8c31619ba08989062c2c147e8b1fbb17a2c23e456f137458bc88f0124e8b2f0905f44ed1611220c1895a2c2004668b0e6119dc48d161a1a3d4586218b5165ef23545974089516508a39458bc68a51614ba31458fee88516688a3e4585e18b9162fb636458fed8991660f23a4586058a9161c1632458f8d889161cb63c4585068b11615ea0ddc9a22c310c488b0da31c22c7a8c5d11284586868c1161886204586668fe166b0a2f8586058de16189627858bed8ee1666022b8585e18ce16193623858b7e8f6161a162d8586ed85e0a6b0b1f5b12c2c7b6c41f1398586008a6161a1a3185863a8861612ba3e85849e8ba1612b6368586ad89a1618163a8587058aa162d363285874588a1613d63c85849d8b216410a34858666892161552388585a08a21617823085861082452410b0b051f82c34345e0b0a511b82c7f244e0b172d1d82c7cb4560b0dc91982c2c8c460b09151e82c27e419212d0586858d416161625058bad8e416127a2905871e8c41614ba34f89082c28347c0b0e0d1702c2bd46c0b0cf51302c31d4740b307905e14a81611d209e89902c3154440b0d9104a84f01617fe2c058bff8d0163ffe240586f18e01616662805862a83542600b0d0b1002c392c7ff30c9b11404bfe62ec60c929bfcc2ef44ff334f90fee4efe610022bf984868cfe619da23f98f768f7e62ec22df985c68d7e6136625f98fd98e7e61ac629f98f718c7e61bc621f984498fbe617262ef98b718dbe6175226f985948ebe63e022af984888cbe61ca222f9870c87ba279f30c9b167cc82e41c1934f98686893e6133638f986ed8a3e6199a30f9843685e0a41f3097d0fc14fde65cf20b0497bcc2d6c6ef3208113bcc342c76f30ddb193c4ade61802337985d888de6160a3d7985ff8b5e62fc235798408895e6130e39798fdd8a5e61b32317986ae885e6127a3e79915c830625cf30d991b3cc357412792679854d8e9e6127a2a79858585d6a64f30d0d113cc310c78f308bd163cc7e0c1bfd34798686891e61886387985ce8a1e62f3a1fdc983cc2ec440f317db1fdcc28ec5f730c0b1bdcc7c2c4f731f1b1ddcc352c53712bb9853a82fc2677308610f8048ee613360ccc9edcc36c45b7308c91adcc27a44b7317e91cdccb2e411d129b985f88c6e614ea0e0c90dcc5f6c7d730c0b04ad4bae63e9236b9846489ae63f763ab986ae8aae6103232b9849e88ae61256))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d13aec322c76bb1f6b15aec302c66bb0e0b11aec2b847abb25e116aec20ac6abb092b12aec2d9472bb0e0d14aec33a462bb1fe5040c4857617623e5d86218b9762ffe365d8fff89976160e3a5d8b838a9762f4e325d8fd38897614ae3c5d8f978b17619de345d8f9f891761b3e385d8fc78a1761aba305d9c36881761b123f9d9ace8be76107a379d84ad89e7618163b9d86258ae762fb6339d85f888e7617863d9d8f7a8b6762ffa33489acec310c4b3b175d1ccec5b74533b218913164c6762ffe219d8fff8fa76439a2e9d843f8da761cfe269d85838ea762e0e2a9d8bd38ca763f4e229d852b8f2763e5e2c9d86778d2763e7e249d86cf8e2763f1e289d86ae8c27670da209d86868fc7618862f1d8bff8dc761b12271d97f68ec7616d22b1d84e58cc761796231d8be58f47643322d1d86058d4761a16251d85858e4763f2a291d86aa8c4761caa211d8b4d8f8762fb62e1d85ad8d87617b6261d8b8f8e87612be2a1d86668c8761786221d841e8f07616c22c1d85668d0763d46241d85078e0762f06281d8b4c8c0761afe201d90fa8ffb65eb23f0c97f6c24346fdb0d0d13f6c310c77db17ff15f6c7ffc67db17a111f6cddb47bdb175d16f6c98b46bdb0c0b12f6c202c73db169b14f6c5f6c63db3eb110f6c33347ddb0bc31776c5c7c6ddb0acd1376c277475db095f1576c283c65db08551176c5a6479db17911676c254469db21f51276c378c71db0b8d1476c358c61db0d251076c30cc7edb0a3317b6c33942e29376d860089db617623b6d86218adb6107a336d84ad88db616b63d6d86058b5b61a16356d8625895b62d96396d8bed8a5b61796316d85f8885b617863e6d87348b9b63dea366d8450899b647e233489d36c204c54db0e131936c358c44db1ee31e36c26cc58db1ef31a36c5bcc48db2f591b3a4e1b61802286d8bff8c1b61c7e206d86c48feb63e722fad93568deb6107a27ad84ad8eeb61ab62bad85ad8ceb6181623ad87058f6b61a162dad84058d6b6105625ad84958e6b6179629ad87348c6b616d221ad84508fab616822ead8b608dab619d208189356c310c755b17ff1556c5d74655b262d1156c302c795b080b1656c2cac695b0aab1256c5f6c715b08591456c2f0c615b09dd1056c7a8c7e5b095f1796c283c6e5b16991396c84b4765b352d1596c2da4665b21991196c35547a5b171f1696c2d846259352d8bff894b62f42392d9f588a4b62e3e312d849a8b9d2425b17ff1f16c7f445c5b0d311b16c7f64159d262d86008e8b62ffe2a2d85288c8b61116222d84e58f0b61c562c2d84ad8d0b61cd2242d85b48e0b6127a282d84948c0b61142202d8bd08ff363f2a2fcd86aa8df361caa27cd85708ef3612be2bcd8b608cf36103223cd8bb48f736719a0a0e96e6cd4346b9b2f5912e6c2ecc739b21f514e6c238c639b0b1315b24873618023ecd85d88bb363ffe36cd9a6689b362fc23acd84088ab361bf632cd86ae88b3616aa3ccd840c8b33645722b549a66cbe34499b374d1aca4e3362d3228cd8bc88c33612a220cd8f8c8fd361bc62f4d86b18214a6e9b0c0113a6c3434769b0c4315a6c2944669b0d5d11a6c2d547a9b219916a6cad546a9b3cf912a6cbe04729b0b6914a6c256c629b175b10a6c342c7c9b0a811726c2e046c9b0c0b1326c2c2c749b0c8b1526c2dac649b1f6b1126c266c789b0ae11626c5f6c689b0a9b1226c3334709b0bc31426c2834609b08251026c33d47f1b0da505b24be361886378d9aca89e3616aa3b8d95aa8ae3612b6338d8bad88e3618163d8d85858b6362fb6358d854d896361786398d8fba82832531b090d18c6c3624431b16b91f46c2cd45d1b3f0d1b46c9dd44d1b2e0d1d46c2994551b0bcd169a4ca3617a6228d8be98f2361ac62c8d84718d23612c6248d84898e23656ca240c9446c88243e01308d8bc18823617fa29949f86c24345e1b0d891b86c2cd44e1b21f51d86c2e34561b0d251986c3194461b0bd31e86cdf542fa52d0d85be8230a6a1b0e351286cd6d4721b09251486cad94621b0c651086cb95412253e0d8be287c025c1b1ef31b06c27cc4c1b0df31d06c358c541b08e31906c7b8c441b0de31e06c7d8c581b17131f744d0362ef20d709206c5f8c701b0b131f744a0361002300d8486880363ec63ff585498bfd62fa637f58fd489fd610d23bf596fa8afd6171a33f5985488fd63f9a3df5859087e925beb08011afac34944beb1f291cfac7e9453eb0ac10f804c7d65daa090c90fac26cc7deb0bb3177ac7ecc6deb0d63137ac238c75eb1ee3157ac378c65eb0b13117ac5b8c7dd13cf58fe682e3259eb08011a7ac243449eb17291c7ac2ca451eb0b8d187ac7b243e0120f58be98fdd618ca2f7586928ddd6164a30a893bac7dcc76eb37d506794add610460be899bac5bcc3e05237584218f5d610262d7587098d5d61ac625758f718e5d63de629758b798c5d642b238b490bac204c7ceb339505094b9d67faa1eb09b3ac85642e05267584868e9d63ee62a7585798c9d61ac6227585718f1d613662c758b498c39268eb090d123ac210c70eb0893143ac5a4c60eb0d63103ac2b8c7f6b09b317dac7bcc6f6b0af313dac2e34776b215915dac230c676b1ebd0f8148ed611c63db58f818b6d613e621589adac2154746925b586068e6d6416a217094dac23e42e8931b59f6a83432436b0d0d1f5ac38745d6b1fed06664dad61a1a26b5851e8ead63f462ab584168cad62f5a3734915ac302c18953cb5862e85fa2596b0d0d1a5ac2eb4496b1fad0f4a4e2d6118628b58bbe85c0a616b09630f80482d611363f358705824ea5e6b0ce90ff44dcd61a1a2735864e8ecd6199a2b35842d8ccd61816169a919ac302c7a6b1f1b07064b4d642b21f029a9ac30044a6b0d0d1c9acfac4526b08e5189ac7d94426b0d6d1f1ac2a945c6b09691b1ac308416812635855282d02746b0925151ac38d4646b2329111ac2e44786b0d7518ea4b0d6622a34359df2890d611c6383586c98a0d63f262a04981ac8854406b21d5188a4ff561026) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x285384718c14e112620539daa890327f272b65181a4be4e1aaa2b929bc9c2c144f270a291dc9c23e418512b9386008ce4e11ca23938fb28f64e184a263496c9c27041ad13593937e8257a4b270c991cc9cfd3412a1299386868c64e1886219395498fa4e3f062e938bc18da4e1446269384368ea4e2dfa27129549c310c65271edb1149c376c79270c0b1649c342c692717db1249c2d6c7127093d1449c38f46127092313d44824e7d623f1394d18ab025e270ca71b89c201c7225271385e18ec4e43720e3c9589c343466270dc91189c34b47a2717c91689c37e46a27093d1289cf2e41b55391399098d652522708011889c7ffc422709b11f09c7ac45c270cc11b09c24c44c271fc51d09c7c0454273b5504e94c84e1802221386868f04e18862c1385288d04e16aa2413941e8e04e3fbe281397c08c04e400a201390408ff8e5d022fe3901c8df8e747227e3982c8ef8e1aba2be3852e8cf8e1a1623e3871e8f78e1ad22de395608d78e199a25e386458e78e159629e38f558c78e69f221e38bd08fb8e13822ee38b6e8db8e3dba26e384368eb8e15c22ae387148cb8e178622e38f908f38e16b22ce38bed8d38e60f224e38fec8e38e181628e38f8d8c38e141a20e384ba8fd8e11ea2f639ed18dd8e114e27639eb18ed8e1a3e2b638b7d8cd8e175e23638b8b8a18a7ac70d8916b1cb18c6ac72a6312b1cb98c72c7286314b1c253c62c7081f10b1c25bc7cc73ba304374b98e2f7e3663852f8998e187e3a639dd18333a54c708471931c2fec44c7097b1e31cee8c180d2c63866b8d18e3fce246386cb8e18e77460a969431c387c60c733a31031c36bc7f470b2f17d1c28bc6f470e4f13d1c3624774716b915d1c2cd447a933a38bef88e8e13be35a29ed1c5a645b471e990f5b4d68e107e25a3937e8217a7347085516e64a68e180231a38fb28868e11ca3ea385d08ba8e184a0b409b51c2ec44d470d0d1d51c310c554717ff1951c7ffc45473b7d1e51c34f4594708bd1a51c32f449470abd1c51c2e1c51471f871851c2d9c41471f671f91c5d5c5e471eaf1b91c2fbc4e4709bf1d91c7dfc56470e4d1991c2b0c4647097f1e91c7e7c5a470b551a91ccbf44a4728231c91c2a7c524738231891cfac4424708e11f11c202c5c470c0b1b11c2e2c4c471f2b1d11c26ac54471f1b1911c256c44470e0d1e11cfde4584709091a11c37e4484717d1056c4e08e40b20b689411c300460470bb11011c29447f870ba517e1ca00c6f87390313e1c39a4778708a115e1cdb0c67870c0b11e1c222c7b871f2b16e1c26ac6b871f1b12e1c256c73870e0d14e1cfde46387090910e1c37e47d870ad91761c7b0415c136c3860089b0e17623ac385828ab0e101632c38fc588b0e18963cc38b658b30e155634c386758930e168238c38ba08a30e2d8230c38f608830e1b823f4386c48bd0e5c8637438f4c89d0e3eee3b438b7c8ad0e1aba33439fbc88d0e17e23d4386ad8b50e2eb6354387058950e1616394384f58a50e15363143850a8850e141a3e43857a87b925c870bb11b21c2c144c872c831d21c7d7c54873a831921c37fc448716b91e21c2cd458872f831a21c5be448873f791c21c2fc45087175b1821c2bd440870b0b1fc1c2a6c14192f838fbb8de0e1002278384d48ee0e2e1e2b838fec8ce0e3fa223838f588f60e10262d8386098d60e1ac6258384718e60e12c629838f798c60e3da621838f808fa0e42b22e838f488da0e1b0a268384028dc2275072e891541c5dd465070af51141c7cc479071fd904d44b20e17623483868a8920e10aa388399468a20e4b9a30838f728820e4cfa3f0386ff8bc0e64f23703974489c0e13b63b0386ed8ac0e1c163303868588c0e11563d0384f58b40e15b23503860a8940e12122b389c81c300452070bb11881c372c42070bcb1f01c382c5c070d0b1b01c5e2c4c0708ab1d01c36ac54070c9b1901c2d6c44070e0d1e01cfde4580709091a01c37e448070ad91c01c7b042fa1280385d88c00e16d2200384e58fff617962ffd8be58dff6181627fd86858eff616162bfd86258cff6193623fd85ad8f7f617b62dfd85068d7f61c1a25fd9fbc8e7f664f229fd84848c7f63eee21fd85f88fbf63d322efd857a8dbf63ebe26fd842a8ebf6651a2afd92e6899f265fb17a1117ec2da479fb0bcb167ec7f2c69fb0d0b127ec7c2c71fb0c9b147ec2d6c61fb08eb107ec38347efb093d17bec5f946efb08e513bec2d84153d3b7d9fee8adf65b7a2e7c99bec355446fb2be911de4f5f61a1a2d7d8bed8d5f61076257d86058e5f61a16297d84ad8c5f61336217d98cc838f27cfb0d3919384b9f62ffe1ede9b3ec7a8c2f05267d97ac8a63274fb0c01153ecc40464fb2199113ec24f478fb0e69163ec2da468fb095b123ec356c70fb08a1143ec302c60fb0e0b103ec2d047f7b0ceb17dec27ac6f7b16c113dec3704777b1ee5050a4aef61aaa33bd988088ef643323dbd9f5882da25b7b080714de4d6f6651a25bd842a8e6f6124a17a494dec3004637b0bb110dec34347d7b0a51175ecd6546d7b0b55135ec80e4757b3cf9155ec39a4657b0b69115ec342c797b3059165ec2284697b0c8b125ec32ac717b099b145ec336c617b0ddb105ec2b447e7b1ed1179ec2a046e7b1771139ec2b84767b283d159ecb364667b0c43119ec29447a7b095b169ec356c6a7b175b129ec302c727b0e0b149ec2c2c627b0ceb109ec5f6c7c7b0e8b171ec36ac6c7b0a9b131ec2f0c747b0c91151ec37e4647b0a0d111ec33d4787b09a3161ec2b64687b1ee5121ec5e0c707b3515063e4a0f618ea303d84ae880f64cf20e0c9feec2c145fbb08f91beec7be44fbb16f91deecc67457bb215d19eecf77447bb0d5d1aca4f77618022ddd85d88d7763ffe25dd976e8e7762fc229dd84088c7761bf621dd840c8fb7616aa32b8976ecd6546dbb0c01136ec343475bb0a51156ec2d5465bb2039116ecf3e479bb093d166ecbe0469bb0e69126ec2da471bb0d0b146ec256c61bb0d5b106ec2a047ebb0b8117aec35b46ebb) (ReplayFast.packedGroup 6 0xbb11d4dc2c1455370d0d194dc310c45370a511e4dce3ac593716dd1a4dc21b449370a6d1c4dc2f0c51370e69184dc35a4413717db1f8dc7f6c5e370c3b1b8dc28ec4e3709c11d8dc302c56370e0b198dc2c2c46371f0b1e8dc2d045a370a8b1a8dc232c4a371eeb1c8dc256c52371f4b188dc5aac423716eb1f0dc352c5c3717211b0dc7c844c373f791d0dc7b9454370c39190dc38a444370cf91e0dc7d6458370c911a0dc2fc448370b831c0dc2a2450370975180dc37d4403708f51ff5c30545fd70bc51bf5c97ac4fd72deb1df5c239c57d70aa719f5c7b1c47d70d891ef5c5ae447a92deb9ade8d7ae167e39ea92f5c362454c539eb9ade8a7ae4dfa173e98f5c243443d70cb71f75c2d1c5dd70dbb1b75c97344dd7328d1d75c2e3455d72ceb1975c34dc45d71f351e75c99f42d6d2ceb84868d3ae124a24eb9f358d6f271d70c431475c38f461d7095b1075c356c7ed70b5b17b5c302c6ed70e0b13b5c342c76d70c4b15b5c5f6c66d70b3b11b5c236c7ad7171b16b5c2f0c6ad7254b1735495ae4b9a396b99468a5ae6b7a316b8492885ae171a3e6b84e6831925cd70bb11b35c2c144cd70cb51d35c5bf454d70b831935cf52c3f45226b86218f1ae70d62c6b99d58d1ae196e246b903585d7a70d70c431435c2d1c60d717271035c7b747f570e3d17d5c97846f57095b13d5c2d6c77570c0b15d5c342c475533ab9cd58df2a47570c4b1ed5c5f6c5b57171b1ad5cce2c4b57394b05e14e6ae180229ab85d88c6ae160a21ab86868faae18862eab8f6e8daae2dba26ab84368eaae14da2aab871b8caae1cd222ab86b48f2ae17ee2cab95f48d2ae138224ab85a08e2ae1b1228ab8b908c2ae3e4220ab92158fcae17862f2b8bed8dcae3fb6272b851d8ecae18162b2b87058ccae3e16232b84658f4ae12b62d2b8fa58d4ae2d56252b86a58e4ae7ef2292b861c8c4ae1c52212b8ba78f8ae14b22e2b867c8d8ae3eb2262b8bfc8e8ae1a722a2b85f88c8ae1706222b85448f0ae11be2c2b847a8d0ae40120c5e9215c2c147057095d1415c7be460570af91015c24f47f970e2917e5cc2e41ab537cb860089f2e160a3bcb85288af2e1c7a33cb84ad88f2e1ab63dcb85ad8b72e2eb635cb86058972e1c1639cb86858a72e161631cb86258872e19d63ecb8bed8bb2e1d1636cb846d89b2e2e363acb854d8ab2e419632cb84ae88b2e3df23ccb84fc8b32e671634cb8f728932e1c6e38cb9bb48a32e74fa30cb85e08324241970c431fa5c2f0c5e97254b1ba5c2ec44e970b051da5c32d4569716fd19a5c2e0c469733491ea5c25f45a9716f51aa5c33e417e1254b8fba8b6727297298b14a5c33d46297334910a5c5ff419693e4b842a8b92e2ffe364b8bc88992e12a23a4b86f18a92e1ac6324b84298892e14663c4b8f598b12e1132344b8b8a8912e3e2a384b84028a12e124a0b749825c200440970db11fc5c5e445f171f191bc5c39444f1708991dc5c2ca45717080511744ce2e1762238b85828f62e18862d8b86918d62e13f2258b86068e62e15ea0bf094c5c310c63170bc310c5c33d47d1716fd19a44ba2e1762368b848689a2e1a1a3a8b84218aa2e1886328b8fff88a2e5cfa3c8b856f8b22e7be6348b8f4e8922e1b3a388b86438a22e14ce308b85cf8822e4ea63f0b85aa8bc2e3dba370b8b6e89c2e10da3b0b86368ac2e14da330b941e88c2e79f23d0b90408b42e1abe350b85e18942e1c1e390b86858a42e127a310b8bed8842e60f23e0b8b4c8b82e2f22360b8f558982e3ed63a0b86058a82e3e36320b85068882e1c1a3c0b84ba8b02e3e12340b847a8902e2fca380b861c8a02e127e300b85b28802e2d9e3ff38f8f8bfce2ff237f3842a89fce124a3bf3844c8afce112a33f3872988fce3dc60d329ef9c30045be70bb11af9c24344be71fff1cf9c99cc53e716e118f9c5f8443e708111f79c30445de70cbb1b79c7aec4de7177b1d79c33ec55e70dfb1979c5e1c45e70c811e79c2d5459e729931a79ca0f449e73cf91c79c8acc51e70c471879c342c41e717fb1fb9c2b2c5ee736731bb9c36a44ee709991db9c2ae456e70d6119b9c85cc46e708551eb9c27b45ae725cd1ab9cf14c4ae70b8d1cb9cbae452e70ac918b9c83141cf521738f7d8f9ce692a2e739df2831ea6ce73ab305dd499ce14de3a7399398a9ce128e2ab29939c343444e72c731e39c5e846da52c7384008d1ce121a24738fff8e1ce6d66287384cc8c1ce5566207384248fece18922fb385248dece112e27b385aa8eece4ea62bb394c98cece507a23b391598f6ce2eba2db3866b8d6ce152e25b386f38e6ce157229b38bc88c6ce3e3221b3979282ea27d6708991759c238c14a536b3955989ace15ce3ab397898da8a556721d31959c329c6e6522b386218f2ce3dba2cb3871e8d2ce12b624b38bad8e2ce181628b385858c2ce2fb620b3854d8fcce17862f33867a828326e6735951399c2ec476670d0d1599c310c66670b551199c9d4c7a6720051699c82046a6729931299ca0f472671edd1499c5b746267086d1099c31b47c670a6d1719c342c6c67093d1319cfde474670bc31519c7aac64671f6b1119cf68c786717db1619cc1e468670c0b1219c7c6c70670a0d1419c3834606709751019c7c247fa708f517e9c5f946fa70c3913e9c2d9477a708a715e9cf58c67a716fb143148f4e63ea0c649ee9c2d3c5ba70df71ae9c5bec4ba70e271ce9c5a7c53a71fb718e9c24e477c921d386868fb4e2f422ed386538db4e7ea626d385368eb4e1ac22ad38fff8cb4e5ea622d385aa8f34e400a2cd390cc8d34e1a1624d386b48e34e121628d38fb58c34e5f2620d385b0830da7ea727531aca4bd4e146e37539c898da8a4ea70b551da9c82041c792b5386008cd4e1a1a2353872a8f54e13ea2d5399a48d54e1cda25538bca8e54e3f22295386748c54e168221538f88820627ca70d891729c32e46ca7280d1329c238c74a717e31529c2c4c72a93253855c8ef9244a7083b05e14f14e15722c539eb28d14e501a245384348e14e56ca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3de71a8bc905c4a2f175f1c8bc21dc522f0bf7188bc8854422f34e51f0bcad945c2f08e31b0bc7b4c4c2f09f31d0bc8564542f0d85190bc2014442f0c051e0bcc224582f34751a0bc34643f51241784868e05e10862817842a8c05e4b9a201799468ff9e14ca2fe799f38df9e167a27e78b9e8ef9e16062be79f9389dd267cf090d11f3cf3d478a53de784008b79e121a35e784248979e189239e7854b8a79e3dce31e785d48879e11263ee785498bb9e1ac636e7847189b9e12263ae78bf18ab9e56ca39549973c200445cf090d1e73c9d9c59cf08491a73c312449cf0a971c73c379c51cf08551873c5e4441cf0d891fb3c32e45ecf09511bb3cff24175127679eb38ed9e1972236695b3c243466cf085512b548d9e1b122d669eb3c7cd4107d2d6784868d59e7cce25678f868e59e2ebe2967859f8c59e7faa216794898d6f27ccf090d1733c217c6ccf08551333c973474cf328d1533c2e3464cf2ceb066f4899e10263c6790ba8b19e1ac6346784d98c7d248cf0bb11c33c2c1450cf0c431833c5be440cf3f791fd3c256c5f4f0d5b1bd3c302c4f4f0e0b1dd3c312c574f17db19d3c2cec474f08db1ed3c2fc45b4f0bc31ad3c5bd44b4f16dd1cd3cea1c534f254b18d3c7e8c434f0d7d1f53c20fc5d4f08011b53c24344d4f0ab91d53c27b4554f3f271953cac9c454f08491e53c2a5c594f0d971a53c21a4494f08551c53c2494514f1e931853c3194414f1ee304194fc9e130a2f2795b28dc9e2e06272784898ec9e1ac61f729593c217c664f35b5066f48c9e6a4e3d278b4c8b49e13321ed69a93c841c4a4f0e1f1c93c22d4524f17351893c24bc424f0a6f17134f89e2dea0bc29713c7fec6c4f08a71313c7a5c744f17df1513c2434644f27c71113c24f4784f3f791613c2174684f083f1213c2ae4704f0d891413cfa1c604f1eb71013cb0d47f8f0cc917e3c2b246f8f225505c649f1e18863bc784ad8af1e1ab633c785ad88f1e2eb63dc786058b71e1c1635c786858971e161639c784c58a71e3f1631c786258871e2e963ec784158bb1e19d636c78bed89b1e16763ac786658ab1e125632c786d588b1e13d63cc78fb58b31e153634c78f728931e178638c78b6e8a31e6e8e30c79fa3820fa418f0b290f804fd1e15722f4794c389e1a6e8f0c0113a3c2ec4768f0b0515a3c3434668f16f911a3c35747a8f0bf116a3c5bd46a8f1fa312a3c3034728f236914a3c39b4628f0ce910a3ce91c7c8f0a891723c22c46c8f08811323c7c84588d3a4786008a91e14a2324786288891e11023c478b908b11e6f26344798ae85d92488f08131c23c384c508f0d631823c7b8c408f09b31fc3c7bcc5f0f16f31bc3ccb646ce9278785d88ee1e1bf22b8784848ce1e14122387870a8f61e10ba2d879f438d61e3d6e2587867b8e61e11922c3494c3c2c14630f08f910c3c5fdc7d0f3253063b4ba1e7ef2368786fb89a1e64a61fb69d43c2ec4550f2b4b05824ca1e1802228785828f21e18862c8785288d21e12ba24878f7c8e21e1a46288784fc8c21e127a208784ad8fc1e1ab62f078bad8dc1e1816270787058ec1e16162b0786258cc1e19d6230787458f41e13d62d07854d8d41e671625078f728e41e6ed22907840a8c41e2f820c909083c8cec7c0f09371703cafa46c0f2a071303cd2ec740f38db19cd4a81e1886320795f48881e69763c0786fb8b01e3f9e34078b7d8901e1c4e38079c6d8a01e1b123007850f8801e2f223ffb96bd8bfee47f637fb871e89fee12b63bfb86058afee2fb633fb92a582f0a47f70c011efdc2ec45bf70b051afdc34344bf70c431cfdc5b7453f7086d18fdc31b443f70a6d1f7dc2f0c5df70e691b7dc35a44df717db1d7dc7f6c55f7083b197dc28ec45f709c11e7dc302c59f70e0b1a7dc342c49f71f0b1c7dc2d0451f708cb187dc256c41f7091b1fbdc286c5ef70d4b1bbdc7c844ef73f791dbdc235456f70e2919bdc30d446f70cf91ebdc23d417e12d7b86008d5ee1762257b85828e5ee1a1a297b86218c5ee123e217b9cdd8f9ee2dba2e7b84368d9ee14da267b85e18e9ee1cd22a7b86b48c9ee2fb6227b8fed8f1ee14762c7b84e08d1ee1816247b87058e1ee3e16287b85a08c1ee1196207b84ad8feee2d562fbb86a58deee3e4227bb9fbc8eeee18722bbb8fdb8ceee1c5223bb85a78f6ee19f22dbb9f3e8d6ee17e225bb85848dc2273770c4314ddc38f46377095b10ddc356c7d770b5b175dc302c6d770e0b135dc342c75770c4b155dc5f6c65770b3b115dc236c7977171b165dcb9ac178534bb8600892ee1a1a38bb99be8a2ee558230bb9f58882ee15523f3b85368bcee1ada373b85a089cee1c7a3b3b86108acee16b6333b936c85d92467708011e9dc24345a770ba51a9dc88ec4a7708c51c9dc331452771fd7189dce36c42771ef71f1dc21bc5c7708551b1dc5e444c7717a51d1dc3624547717d3191dcbf2412a1223b84008f0ee121a2c3b8fff8d0ee51b6243b86248e0ee1492283b85238c0ee1402203b84808ff6e111a2fdb85738df6e1bce27db9c6d8ef6e152e2bdb842a8cf6e2f2223db86c48f76e12a22ddb86f18d76e17c625db8bf18e76e1ac629db8bb18c76e11c621db8ff18fb6e10a62edb86e98db6e182626db8be98eb6e16322adb8f828cb6e2ff222db84028f36e3d622cdb85988d36e124a24db8fe285e9271b7206b06214a36e188630db91cd8836e1af63f5b86e38bd6e2d5e375b85eb89d6e15ee3b5b99ad8ad6e40d60a2e99adc200446b7090d1eadc21545ab717911aadc36244ab709511cadc378c52b717e318adca16c42b70d631f2dc238c5cb709251b2dc2c944cb709631d2dc26cc54b717d3192dc2cbc44b71f011e2dc2e3458b71f351a2dc5f1448b70daf1c2dcbd6414c9285b84868c16e1bc6205b8bf18fe6e1ac62f9b84718de6e1366279b8be98ee6e171a2b9b9f3585e926737319b060048e6e18023d9b91358b66e1a2a359b842a8966e63d6399b95f48a66e6d36319b84ae8866e74fa3e9b9cc28ba6e5b26242a9b4dc30044d37) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x276f1bf7c2d842f5d27ef86008efbe1a1a2bef84a48cfbe1aae23ef901c8f7be77522def84cc8d7be1ac2276e92f7c893c73df347914f7c256c63df0b5b10f7c302c7ddf0d0b1777c202c6ddf0bcb1377c7dac75df090f1577c5a6465df276f1177c2d8479df0d611677c227c69df2093045b493be3ffe38ef854e8a3be190e30ef8533883be12ae3f6f8f778bdbe3efe376f93e782e7a4edf0c011db7c343456df1fff19b7cd6bc46df0d411eb7c25245adf0d491ab7c5d244adf09bb1cb7c351c52df0e1718b7c325c42df08571f37c355c5cdf1f571b37c235c4cdf17811d37c9d4c54df0b551937ca0f444df20391e37cd53c58df20811a37ceea448df0e691c37c5a5c50df3f791837c279c40df27af1fd7c21545f5f25cd1bd7cc7d47ca527af8f8b8eebe68ca2baf856b8cebe157223af910a8f6be674a2daf95b28a4926b5f0c0112d7c2ec4735f0d0d14d7c310c635f1fff10d7cf0bc7d5f09411757c5f1c6d5f0b271357c369c755f0e671557c5d9c655f1f671157c2e04795f17711657c23c4695f0b551257ca0f4715f3cf91457c342c615f0b6b1057c7dac7e5f099b1797c376c6e5f0ccd1397c2974765f093d1597c256c665f175b1197c302c7a5f0b0b1697c312c6a5f17db1297c2a6c725f0bc31497c2834625f09a31097c33d47c5f1f751717c5e0c6c5f0da51317ca504745f0ce71517c9bf4645f09271117c209416c93c2f84038b0be605e342f9c178953a485f0b551aca4e0be3ede282f8bf78ef3a605f1fff1017c373c7f9f0c2f17e7c32bc6f9f1eaf13e7c2d54449d3bcf86008af3e1a1a33cf8fff88f3e4a9e3dcf8b628b73e3d8a35cf86e28973e3f5e39cf84f78a73e3fde31cf85aa8873e507a3ecf9e7c8bb3e4ea636cf868589b3e3ed63acf868d8ab3e16ca32cf8bd788b3e6a9e3ccf86378b33e10aa34cf92e68933e7a9e38cf86218a33e141a30cf8f8d8833e18163f4f8bed8bd3e1786374f9a2289d3e3d463b4f860f8ad3e3faa334f97ac88d3e6a1a0d6e9ea7c310c5a9f0da3132a4d53e6f8a0c4292a7cd654729f0b5514a7c377c549d314f855c8853e442a3f929f27c238c5c9f2db50b814d93e10aa264f99468e93e1a4a0c649527c7f7c449d324f9ba982ada449f0d0d1e27c8204589f2e8110c74d13e1762244f86868e13e1886284f8bff8c13e3ffe204f84da8fe3e1b6a2f8f862b8de3e11de278f845f8ee3e3d7e2b8f85df8ce3e133e238f85aa8f63e181a2d8f8f8d8d63e1536258f86058e63e1616298f8b4d8c63e2eb6218f86668fa3e14ba093c9747c2ec46d1f0d0d1347c310c751f17ff1547c7ffc651f0a4d1147c3934791f094d1647c3534691f0cad1247c5e34711f37771447c2ad4611f09b51047c36d47e1f0bb51787c381c6e1f0d071387c269c761f0ba71587c7e5c661f172f1187c5dbc7a1f08bf1687c5afc6a1f0dbf1287c267c721f0b551487c3034621f1f1b1087c326c7c1f0a9b1707c302c6c1f0d0b1307c2c2c741f080b1507c386c641f0bcb1107c7dac781f175b1607c38f4681f3f791207c7b74701f086d1407c31b4601f0a6d1007c303c7fef3da317fbc25dc6fef0e5f13fbc9bdc77ef390515fbc7f5467ef1fbf11fbc28fc7bef31f716fbc97dc6bef0e3515b3497de163e39f799298a7de4126173698fbc5e8443ef2f931f7bc35a45def0b1f1b7bc5d842e6d26f7851a8ebde79ee2af78bd08cbde1ac222f786b485cda79ef30f7167bc7efc69ef26fd127bc2c7c71ef3253147bcab04126d30f7845a883de3e6a3f77858f8bdde56ce0a3e9bbbcba2c4eef0a351dbbcb5dc5cf92b7797ac8cdde42b2237786de8f5de11721f0296bbc201c64ed357795b3895de140e39778f9a8a5de4dfa0c4698bbc310c42ef1edd1f3bc38f45cef095b1b3bc302c4cef17eb1d3bc5f6c54ef3fc116a04c9de194e2277856f8beda78ef0801163bc26cc68ef1fb3123bc358c70ef1ee3143bc204c60ef16e3103bc7ac47f6f09310f804bede6b2a37b7860089ede17623bb785828aede188633b785aa88ede43323db795498b6de13be35b79943896de4a6e39b79b1b8a6de1b5231b79a5d886de6e6e3eb787348bade1ad236b78bd089ade13823ab790838aade168232b79ed188ade2e423cb78f908b2de2df234b79fbc892de12b638b786058a2de189630b78ba5882de2fb63f3785f88bcde7c4e0a889b9bc34344e6f0c431d9bcf5f4566f0a6d199bc2f0c466f0e3d1e9bce6ec5a6f095b1a9bc302c4a95253786218e4de1016293784858c4de1816213786858f8de12b62e37841d8dea26c6f0c01131bc2ec4746f0d0d151bc310c646f3357111bc7b74786f0e3d161bc256c686f0d5b121bc2d6c706f175b141bc302c606f0e0b101bc342c7faf0b0b17ebc312c6faf082b13ebc2cac77af17eb15ebc5a6c67af17db11ebc2cec7baf298b16ebc24ac6baf08ab12ebc36ac73af08db14ebc7dac63af171b10ebc2a6c7daf0bc3176bc952c6daf0cf5136bc7e8c75af0c0d156bcc38465af2369116bc39b479af2661166bc2fc469af0c59126bc7a5471af1795146bc31f461af09e5106bc7e447eaf0b4117abc32d46eaf176513abc270476af1ec115abcad4c7b1133579fcb88d5e1ac209369eabc20045aaf1f011aabc258c4aaf1f631cabc5b8c52af0d6318abc238c42af1ee31f2bc5b4c5caf1f731b2bc2c4c4caf09f31d2bc7ecc54af2b65192bc243444af08431e2bccb6458af21591a2bc2e3448af1f031c2bc5c0c50af0d85182bc7af440af0ca304614fe5e464e2f979e938de5e420e2797924b8ee5e1af62b9786e38ce5e182e239784e78f65e2d5e2d9785178d65e10aa25979b4b8e65e1b5e29978f9a8c65e165e219786c48fa5e124a2e97942d8b25a6d2f0ab9134bc27b4752f20f5154bc238c652f17e3114bc3624592d3c978be6821a2592f09511a4bc5e4415ed249785378e25e114e28978ffd8ac5a612f0813104bc284c7e2f0d63178bc2b8c6e2f09b3138bc7f4c47a53b178bc88c8ea562f2467198bccb9c462f0ab91e8bc27b45a2f) (ReplayFast.packedGroup 6 0xdcd32e0c2de48b830c233ce0c3564b3830dd1043a5a706100249c184869c706108651c185ff987061b1241c185309fb063f425ec18f809bb0612c64ec185b19db063ec656c1867199b062dc646c186b19eb062ec65ac184719ab0615c64ac18f719cb062ea652c18b6998b062d6642c184399f3063ee65cc185f99b30615664cc184f99d306116654c18fd999306107e44c1b8609e306167a58c18b9e9a3063e1a48c185468fcfae1836a412860c302cc183095b2060c24f4fe833f792fa0c2174de83215927a0d6904ee8347412ba0d6d04ce831e99063b51d061b1e7b4186bc831dab6830db135a0c24349683084339a0c2ffca68317ff31a0c7ffc86830d853ea0c7d54ba830d8f36a0d45049a830d033aa0c7c0caa830ca332a0c5ab48a8308c33ca0c5fb4b2830c2334a0c37349283087538a0c20241ab151418486985061086414186de9f906137a5e4185c69b90611864e4185be9d9063ff256418551999062e06464184679e9063d5a16d4ad20c5cd41c3d6a418486929061a1a72418421949061886624185ff909062d367c418bed9710616766c4185e1931062e467441846195106af02644185a791106131e78418b4f96106137a684190ac921061a0670418f81941061afa60418b569010615fa7f818bf697e06123e6f81856693e063eea77819ab483332af03173533c0c20fc8f0321593dc0c337cb7031f4f35c0c363c97030afd39c0c26f41a05538186b082f5ac7030c0b21c0c312cc8017d818bf09760618223768b6c0c236414514d819fbc8f68aeb0364012ac0ccffcd00165819dbf91606697679819ebe96606199a69819ebf92606178671818b4d946063d36618185c29060618167e81870597a062ed66e818f8d93a0612b676818fa595a061ad66681871e91a06127a7a8186d196a0613ba6a81957892a06181a72818bf28af7aa5030c013140c343485030c433e40c39bcb90365013640c252499030d493a40c26eca9030d4d3240df40489030d613c40ceea4b10316e73440c272c91030bcb3840c7f2ca10336193040ccc64810324093f80c302cbe030d0b3780c7c2c9e0309dd3b80c2e8cae032ce93380c5d2c8e03096b3d80c326cb6030b5b3580c23ac96030c0d3980c24f4a60317e53180caf7c86030b610f8b5f406160a5d0185c49b4062fea4d0186b08b3a2ea03095d2a80c31d44fd1650190cc9140616c279019d3f964061a1a6901b600924063df6710199ff94406d0026101b2009040659be7e0195f4978061ad26e0185b493806730a7601966c95806160a660186219180612b67a018bad9680618166a018585928062fb67201863594806178662018ba290806120a7c0185d1970062f4632a0b600c8bfc46ad4c01840a9d006181a5401864a87b92c8030bb12200c2c14f0030b892c00c5e2417e16801868692006188670018625940061a9660018605900063e163fff84ad8bffe147637ff871e89ffe127a3bff852e8affe12ba2e5899ffc2c1447ff0c431effc5a6c5bff099b1affc302c4bff0d0b1cffc7eac53ff095b18ffc20ec43ff0e3d1f7fc24f45dff095d1b7fc2f0c4dff0ba31d7fc368c55ff1745197fc2e2455e122ff85828f3fe1a1a2cff95f48d3fe1ad224ff85b48e3fe100e28ff9cc28c3fe697620ff9dbf8fdfe199a2f7f9ebf8ddfe1712277f8bfa8abc276ff0a5d15bfced7c66ff082511bfcacec12793d7f85828b5fe1a1a357f8621895fe7afa397f86668a5fe1786317f8b4d885fe18163e7f8fd58b9fe12b6367f8ba2899fe17460e3c9d3fc300454ff0bb1193fc2c1444ff0d0d1e3fc310c58ff09791a3fc391448ff0b851c3fcba3c50ff20bf183fc5f8440ff0c111fdfc32045f7f0d811bdfc33c44f7f1efb1ddfcdda4577f351519dfc5cd4477f0ccd1edfc5a6c5b7f1e9b1adfc266c4b7f0d611cdfc302c537f0e0b18dfc342c437f0bbb1f5fc232c5d7f095b1b5fc212c4d7f1ecb1d5fc5aac557f083b195fc35a4457f0b691e5fc38f4597f3f791a5fc7cc4497f0bc31c5fc38a4517f1ea3185fc2d64790520bf99438bcfa7e7f17ed05814bcfe1802373f868689cfe18863b3f9aef8acfe1c7a333f849e88cfe7ef23d3f852e8b4fe199a353f8b4d894fe3d36393f84cd8a4fe1816313f8705884fe1a163e3f84d58b8fe2ed6363f8f8d898fe3e963a3f86b58a8fe1076323f85e1888fe13ba3c3f86d18b0fe55e2343f9870890fe181a383f86fc8a0fe2fca303f95ef880fe59be3fdf86b48bf7e16d237df92b489f7e2d423bdf84d082a2257bf0c0119efc5cd447bf17651eefc36945bbf0da116e24d77e1a1a25df84ad8e77e1ab629df85ad8c77e181621df87058fb7e1a162edf84058db7e2d3626df84f58eb7e3ed62adf86668cb7e14ba22df97af8f37e69be2cdf86b0830da69bf0bb1126fc343471bf0b69146fcac4c61bf1f2d106fc24247ebf0a09048a4bd7e104a375f8bb289d7e46ae3b5f86008ad7e5582335f95de88d7e3f923d5f85d082d025abf0c431aafcac4c4abf0d2310424e57e1802295f85d88c57e1a1a215f86218f97e3ffe2e5f92778d97e4e3e265f87208e97e12822a5f8b688c97e3da2225f85938f17e1cce2c5f8fb38d17e1702245f8bb88e17e11e2285f85aa8c17e507a205f9e7c8fe7e1a162f9f8f558de7e16d6279f8fb58ee7e13362b9f86ed8ce7e199a239f852e8f67e1b122d9f849e8d67e12b6259f8bad8e67e1816299f85858c67e1896219f8bed8fa7e15362e9f85e18da7e141a269f84d18ea7e19ea2a9f8fba8ca7e12ea229f8fec8f27e2f062c9f94a08d27e1b4a249f8b538e27e138e289f86738c27e1a6a209f869c8fc7e445e2f1f84938dc7e16c223d4938fc3004763f2d1f158fc3104663f0a41118fc2a1c7a3f2def1b394b47e1a1a351f86218947e7c3e391f8fa68a47e119a311f8b618847e5bde324e9f0fc30045c3f0d0d1b0fc90bc4c3f35951d0fc9fbc543f25ef190fc5b14443f1ec51e0fc27bc583f20811a0fcf3e4483f3f791c0fc342c503f17b7180fc7dac403f1e991ff7c2d945fdf))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f792568c2f0ce5a30b892968c5e24c5a309dd2168c2974f9a329412e68cf68cd9a30ccd2668d1144e9a370d12a68d9004c9a317c72268c309cf1a30da72c68c5d9cd1a30ce72468c9bf4124d70d18bbd9434619f660d18483903462f0e7f51862397d464dfa1efab7a8c30049ea30d0d3ba8c310caea30a5133a8d25448ea30d0b3da8c392cb6a30c9b35a8c2d6c96a3083b39a8cf3e4a6a30e3d31a8c24f486a30bc33ea8c368cbaa30a5d36a8c20349aa30ccd3aa8c5f94aaa3169b32a8c302c8aa3176b3ca8c2d94b2a308e534a8c3284d8a1495186009c5461a1a515186219854614a2415185b59f9463ed65e5184cd9b946d0024e5186669d94614ba5651841299946445e4651849e9e94611ca5a5186509a94612b64a518bad9c946181652518585989462fb64251854d9f14617865c51a8289b14619c24c5186409d14615026400aa28c36a4c8a30ca732c851146188678518b4d96146133668518605921461a167051bad08894aa0a363913028c283480a31f7506d25fe4618865f91bdc89be4617864f918bed9de4610765791860599e461a16479184ad8e412f72316dd2dc8c5bf4d7230e3d25c8c96542f05739184ee94e4619ea36b0b1c8c343487230c433ec8cf3e4bb230d0b36c8c266c9b230ccd3ac8c2974ab2334b3049e59646160a4591bc889e6461a8a59918bdc9a64613724991901c9c646507a51919e7c986461a16419184859fa463ed65e91840393a42dd232159068153a464ea67691904095a462eba66919aa791a467ef27a91b58896a4610026a91848692a461b12729184cb94a46449e6291a44890a466a6a7c91866297246158a6c9185d79324610de74918f7b952467b466491842a912462f22789184a8962462e2a68919cca8378a91230c433848c893ca12316dd3048cd4d481233da33f88c2f0cbe2317db3788cc1e49e230c0b3b88c7c6cae230a0d3388c25d48e2308f53d88ca18cb6232e63068f5ac4618024b1186869cc463e8a53118b6298c463d8a431186e79f4463ede5d118bf79b446183e4d1186379d4462f6e551185b2994463d324511937e85ebaf2230c012c88c3434d2237ae12488d4b84e2231f452888c5b14c2231ec52088c2714fc230dc52f08c2becdc230dcf2708c7dbcec2317ef2b08c2604cc231f812308c2134f423094d2d08dd404d42358612508dbb84e4230b652908c5ebcc4230b052108c310cf8230a512e08db784d82364012608cf3e4e82327532a08c8204c8230d0b2208cd53cf0233f792c08c322cd0230acb2408c346ce0230ddb2808c31bcc02317b72008c2b84ffc308552ff0c7a64dfc30b6927f0c35a4efc325cd2bf0c9bf4cfc30e2923f0ce33cf7c30c1f2df0c368cd7c31f8325f0c2f0ce7c31f5929f0c5f6cc7c3307921f0c302cfbc330c92ef0c7eac2e896de1862193786189675e186a595786181665e18f859178612b679e1851d967861c7a69e19fbc92786178671e184ee947862f6e61e1bad09078618de7ee18f4c97b864dfa0c1eb770c5dac9dc31f6b3b70c302cadc30d0b3370c312c8dc364011e7c5eb8618025ae186869ab8612924ae184dd9cb86b0c23ba8a970c3004c5c30bb12170c3434f9c30c432e70c8664d9c32be92670de584e9c3283d2a70cf3e4c9c30d0b2270c7aacf1c31f6b2c70c376cd1c308072470c9d4ce1c320812870c893cc1c335352070cbe04fec330592fb0cd53cdec331b527b0c5b74eec3086d2bb0cfde4cec30d6923b0c39a4f6c30bc32db0cf68cd6c309c125b0c5f6ce6c3307929b0c2d04c6c30c0b21b0c7c84fac31f1b2eb0c2834dac3097526b0c23d4eac30c892ab0c2b7ccac30c3922b0c29bc50c57961840390182b2c329e534b0c34d492c308e338b0c304c7cf951618686985861886416184459f98619165e6186059b9861a164e618b4d9d9862fb6566185ad9998645320bc2a330c2e145d1d7a618bd09698614de5260b530c2c1494c30d0d3930d960418855261865398986bd424261ae309f18616c27fa0ae30c201cd8c30b612630d6184e8c344612a30d0184c8c363a1070f51186f342786186b085b9ab0c309cb3430d8e044071486186d89c186108650618fff981863d6a0ce4a030dce8416097fa1860097e861a1a6fa18b6293e8615f677a18bd795e8611ca67a18bb591e863ed67ba1860596e861a166ba1862592e86c8022004b9d0c3914a7430d453ac058e86507a43a19e7c9f686449e5da186859b6864a6e4da18fb58ae4aeb430c432ad0c256ccb431edb22d0cd9f41c7979a18600966861a1a69a184a4926861a920968b8d0c2434a343084330d0caddc834309bd3f50cb43417195ea185829ba86146a4ea1a9409da861c7256a186a299a862f0a46a191ab9ea861b525aa186dc9aa862f724aa184dc9ca8615be52a185b098a86125e42a1a6509f2862fde5ca186a79b286da420e8ea650c2004e94308432a50df484c943098f2250c313cf14317e72c50c223cd1430a4f2450c5cd4e1430a612850c7e84c14369c12050c2e3cfe431f012f90c5f0cde430afd2790c34c4ee430b632b90c7d8cce430ce32390c5d8cf64308e32d90c2b8cd6430cd32590c27cce6430b532990c230cc64317992190c7fe413b17d218bef974863e9e6d21840093486121a75218421954861886652185ff914863ffe792186c49648614c269218fd0924863e02712184b19448616c661218fb19048619c67e218b71978861ac66e218bb19388611c676218571958863dc666218ba9918862da67a218b599688610e66a218539928863ee6722185f994886156662218ff99088613e67c218459970863f666c21841f9308642b27421ade0950861b7a642184de9108618ba782185c69608611866821b7a09208619fa70218b91940863ff260219fbc900862e067fc184ad97f062eb66fc1855693f06181677c1858595f062d4667c18bed91f0615367bc184ba8f8a2b783090d35e0c210c97830bff39e0c5ffca7831fff31e0c340c87831f033ee0c5ab4bb831f7d36e0c5fb49b8308c33ae0c5b34ab83) (ReplayFast.packedGroup 6 0x5f49a9a49bd268e924f49b7a89dd26162e5749842b99d263eae7648a3a4d2d24f6937e492da4c241cd69317872aa452d2619f67349861397922a693177b31a4c5f1c86930e173ea4d7924605d5d498ba39b52617764d498b739d526bc92224eaaa4c3004ca930d0d22a4c2944f29309992ca4dd924d2930d4d24a4c5e34e2937e4928a4c3204c2930d8120a4dbe24a0e17e498653979264ea66e49904093926c092093cbb24c3004ac930d0d3324c310c8c936f513d24c26ecb4930d473524c5e0494930c4d3924c9d4ca49320813124c24f484933f793e24c9c94b89309e73624c7c6c98930c0b3a24c5f6ca8930bc33224c7a8c88930be73c24cc94cb0935789056b5a1261802484986869c1262d8a50498f6282d92c0930d0d2024c310cff130c6d2fc4c5b74b0e16f89abc493e2619c27789873687d92af130b0533c4c2ee4b7e14789adc49ee26194e4588adc4c3004d7130c4125c4c2904e713177b29c4c33ecc713090721c4c5e1cfb130bbb2ec4c7becdb132b7926c4c2664eb1365892ac4c8accc72165899fd785fea8b1327533cc4c8204b313354f34c4c5d749313093d38c4cfde4a3130a5d30c4c5f7c83134e893f44c2ebcbd131fcf3744c347c92114e8986d89da2610865689b64499a262d6a46898f5a9ea2616de5a89859b9aa2614be4a8984cc9ca2610aa5289840798a262f2242898f8a9f2261c665c89a284824cad91308012644c2434e9135b092a44c7d14c9130cc52244c2b14f1130b172c44c273cd113086f2444c7f5ce113224f2844c2154c11309992044c7bdcfe1317912f84ca104de130a332784c38ccee130d632b84c5d8cce130de32384c344cf6132b6504a856c261b626b09842192c2692127309863c94c261cf2630985eb90c26145e7d0984cc9742610aa6d09857b934262f227509844c9542618a665098529914262ec679098471964261b66690998fa8a03292130b053884dafc4a21366093084c7c5c82131fb73f04c30dcbc13224f3704c7a649c132e873b04c5a7cac130bb923f85982618864609bff89e82690125a0991279a8262dba4a099ed19c826178652098bed9882660f2420986059f0263e365c0985069b02611ea4c09a2049d0261c6e54098b5b9902673460d36a204c20fcf013085f2c04cc53cd01339a3053b520262dce70098b4b9402613ce6009856b900261332314ebff8c2c14bfe30bb937f8d1fc49fe3224f3bf8c5b9cafe3169733f8d8fc413cd47f186869efc610da5bf184be8360ad7e3083725f8c5ebce7e30c6f29f8c5edcc7e309991fd750fc618027df18686977c68de26df18fa2937c62d8a75f18f62957c615f665f18513917c61b9e79f18fb7967c62fde69f1841b927c6ddc271f184cc947c616ca61f18bd7907c6bde27ef1b6f099002bde327533778c82049de3354f3b78cfde4ade30c6f3378cfebc2f6d46f186009ebc61a1a5af1b3389abc61a924af18ba49cbc6137652f186a398bc61c2e42f1858b9f3c610ae5cf18fab9b3c61d024cf18bc09d3c61a9a54f18b73993c6ddc244f184cc9e3c686e258f18f8b9a3c6bee248f193a99c3c6410250f19aa7983c67ef240f18b4b9fdc67f5e09e6afb8c310cdee3640127b8c312ceee30d4b2bb8c302ccee31f0b23b8c256cf6e30a3b2db8c38f4d6e30bc325b8c2774e6e375a129b8c5a5cc6e326fd056b50dc618867d718528975c6174a6d71a738935c6c80275718625955c61a9665718605915c63e1679718445965c63e36697184ad925c6147671718670945c61c7a6171849e905c617867e718472979c62fca6e7186d1820329ce320813b38c9ebcace33f7904f3599c61a1a467186219e9c6a2c25a71a0989a9c6ff224a71b2d89c9c6174a52718653989c6d76242719e7c9f1c61a165c7185659b1c63ed64c71a8389d1c64ea654719040991c618da44718b6e9e1c6127a587185b29a1c6178648718bf29c1c6466a17daa838c3004c0e30bb12038c5f84ff6308112fd8c3044df63177b27d8c33ecef6309072bd8c5e1ccf630c8123d8c2eecf7630c472dd8dd6c469296bb1858292ec61c8a73b1a03094ec62ef663b1867d90ec6120e7db18bc3976c617766db18623936c656f275b184cc956c615722e72b2d8c310c8b6347313cd8c2f0cb36317db34d8c28ec93630c0b38d8c7c2ca3631fab30d8c7c6c8363095b3f58c352cbd630e3d3758cfde49d631edd3b58cf68cad6358b13358df2c48d6317c73d58c309cb5630da73558c5d9c956317473958c339ca56309273158c231c8563314f0f935f2c617625cb185829b2c6de624cb1983c9d2c6141a54b18644992c62e8a44b1856f9e2c612f22672ac58c5decd1630cfb2458c241ce16317872858c2eecc1630c472058c7becfe631fbb2f98cc53c2ff56f31858293cc6171277318bc495cc680c26731b8688a5028e630b053d98c5b74b6630e3d3598c256c96630c0b3998c312ca6630ca73198d84c486630b893e98c5e24ba630e453698d01849a632b793a98c5decaa630cfb3298c241c8a6317873c98c2eecb2630c473498cc5dc92631efb3898c7a64a263314f14a0584c6100e2080a098c3434fc630c432f18dbd44dc635ed12718c342cec63099b2b18c376ccc6368012318c3334f4630a5d2d18c24f4d463095b2518c356ce463175b2918c302cc4630e0b2118c2c2cf86317eb2e18c5f6cd86309eb2618c31ace8630a9b2a18c2f0cc8637fd12218d6f44f0631f832c18c2cb4d06370312418c329c80c170318600940c6176260318bf0900c618220a14bfe8c2c14bfa30c4337e8c28349fa317a33be8c5d14afa3097933e8ce57c8fa30cfb3de8c309c41015bd186009af4617624bd185829cf46171253d18bc498f461c8a43d186539f74680c25dd18bf09b74618224dd18bbd9d74619f655d18483997462f0e45d185dd9e746188e59d195bc9a7463df649d1870a9c746133251d198a79874617ea41d194a09fb4613ba2d40af68c2c14dda30d0d2768c310ceda30e4b2b68c2d6ccda3083b2368cf3e4f5a30e3d2d68c24f4d5a3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85f32acc5f7caed1455984ee9e56619ea4968acacc5f7ca2b1695985f69256610e671599bea831caa2b30d0d30acc310c82b346193f2cc38f4bcb3095b372cc356c9cb30b5b3b2cc5d6cacb30c0b332cc382c8cb30d0b3d2cc2c2cb4b30c4b352cc25ac94b30ceb392cc5faca4b3169b312cc5f6c84b30b3b3e2cc3a2cb8b309eb362cc5e6c98b3093b3a2cc2f2ca8b30c6b322cc2a6c88b30bc33c2cd6664b0b31699342cc266490b36c19382cc3334a0b30a5d302cd6e6480b30c7b3fccd9004bf331ee537ccc7b5c9f330d0d3bccd5804af333a7d33cccb57c8f331f2d3dccc29d410295b9985829ae661a2a4b99867a9ce66ae325399987098e66f6d24399b2009f666120a5d9986069b6662e8a4d998fd19d6661106559994b09966613ca459984569e6665abe1ed6acccc337cd3330d8924ccc2ec4e3330b0528ccc3434c333099720ccc3334fd330acd2f4cc2974dd337319274cd1264ed333e7d2b4cdf864cd330d15234ccd6f4f5330bc52d4cdc0c4d5336401254cc7b94e5330815294cc29d4c5330df5214cc2fc4f93309052e4cc7e8cd9331745264cc220ce93309fd2a4cc22b4c9332d5f06eb512667faa7899ab8c96266c8026899842f92266126e7099867a94266e7226099ab009026669be7f19987097c6653626f19958993c664812771999648d522ae330c01338cc2ec48e331fe13d8cc3044b6330d81358cc5fec963309a506ca5cc6610025319848698c66aed24319865c9f466fc325d1984099b46614264d1986b19d46615c6551984b199466136645198b499e4663fa6591998fa9a466171a491984349c4663f5251198b92984663e52411994fa82192fc330b052f0ccf9f4dc331f4f270cc217cec330e052b0cc27f4cc330cf50fd151866132e4c18bd0cc204cb4330a13350cc358c94330ae3390cc258ca43309b3310cc5a4c843331f53e0cc21a4b8332cf50fd45b0662d320be6a60cc2ec4e8330d0d2a0cc310cc8337d69220cc2f0cf03317232c0cc2774d0331ea3240cc368ce0334be9280cc5a64c0330999200ccf68cffd30c7b2ff4c7b5cdfd30d5d27f4cfde4efd340612bf4deda4cfd3560123f4ce9f4f7d3095b2df4c2dc4d7d32b131b2c52fa6100e73e9868694fa680c263e9ac7490fa6199a7de98b4d977a667fe6de98605937a612f275e98f8d957a612b665e98f6d917a6181a79e9849e967a6170669e98fda927a610ba71e98b5e947a619be61e9bb748217a83d308013f74c204cbdd337093774c358c9dd31e91185a5dba610aa56e9994699ba659d646e9b5748d6f2f5d30b132d74cad9461116ae9842192ba61b1272e9970694ba67faa62e9846190ba652267ce98742973a618466ce985f9933a62fe674e986b1953a62ec664e984b1913a6122678e985f18fba2b1d30d0d3474c297491d3093d3874c2d6ca1d30d0b3074c376c81d30b833fb4c5cb4bed33a7d37b4c337c9ed309373bb4c217caed325cd33b4cad9c8ed331f51b275eda617625b6986869ada655e24b69b4009cda6199a536985f898da614ba4369933c8c382fad30d0d2eb4c5f6cdad3083b26b4c302cead30d0b2ab4c256ccad3099b10c7515a6488e3e7cbcb4c2c14b2d3084534b4c5fd492d30e3d38b4cfae4669151698686985a61886416986619f9a612ba5e69863a9b9a6a5924e699b0c9d9a6127a566984ad999a61ab6466985ad9e9a62eb65a6986059a9a61c164a6986859c9a6161652698405989a61896426984159f1a62f565c6986759b1a62d364c698fcd9d1a61d16546985a5991a61996446984959e1a61156586987359a1a613d64869849d9c1a6191650698b8d981a618d64069854d9fea6b6525fa9a9949bea61a9a4fa986569dea62f1a57a9a0e499ea6176247a985829eea6181a5ba9aad49aea6188a4ba985919cea6130653a9b6d498ea6eb5243a9b7949f6a617e25da9847a832d2db530c0126d4c2a04eb530e2538e4556a6180265a985d8916a6160a79a9b654966a6150269a985c0926a62ee271a98478946a6fd5261a984bc906a6170a3776bf54c2c14bd530a513754c2c8c9d5317453b54c3894ad5375013354c24548d531ee53d54c3244b55317753554d8aa495530cb53954c5ef4a5530a29179a58aa614a242a985709f2a61ad25ca9865483412d9530c012654c2ec4e9530b052a54cca1cc9530b232254c5d14f1530c892c54c2fc4d1536f292454c2d04e1530e252854dd404c1531ee52054c2a54fe5317752f94cd304ce516f29860093ca62e227729848a95ca610420d08b394c7a948e530b6d3d94c5aa41a095b2986009aca61a1a4b298b629cca6138a7500a994c3434c65375292194c309cfa530b172e94d9004da530ccd2694de724181975298686954a6d25265298be3914a61c2e7929b200964a6ab920cccb494c300492530bb13894c3434a2530a513094db724825309493f14c2d24bc5317493714c351c9c5308573b14c7d5cac530e813314c31348c531f173d14c96a4b45364013514c266494530c0d3914cca1ca4530b233114c7fa4845316bd3e14c3894b85309e73614dd404985309153a14c7b94a8530c913214c2bd488530c093c14c2f9cb0537fc93414c38e4905309833814c2b5ca05309ed3014cf79480533b9511da5ff26160a5fc98ba29bf2619b24fc986829df262fce57c98b6c99f262e7247c984649ef261af25bc99a6c9af2663ea4bc9958a9cf26112653c9864998f261ac643c98bb19f72612a65dc98fa98fd62db930d0d26e4c3334eb9341c92ae4c3034cb930d0d22e4c329cf39332872ce4c2c8cd3930b2d24e4c2ef4e393750128e4c32d4c39317750f7250726194e6400bf64c2ec4bd930b053764d51449d9342c93b64c2574ad93283d3364c24f48d930b893d64c5e24b593095b3564c302c95930c4b3964c9384a5930c013164df604176142c985829f32687e25cc9871c9b3261a8a4cc986229d32679f254c9868599326191644c985659e32616d658c98fb59a32619b648c986ed9c3268f1250c985d298326d09240c9aea49fd261332) (ReplayFast.packedGroup 6 0x8a52e22d3ee4d88b29710606531167cfa1f4eba22caf7c17e15445868699116a2d2444586539e116a8f2584584a69a1161a9a484586569c1162f1a5045929b981164332404585379fe16fcf25f85a7c28387adf0b4d7905f853e161b627785842195e1618866785b78291e1612e27b85863c96e161cf26b858bbd92e162d5e7385851794e1680c26385842a90e16bb727d85a9429761617ae6d85a8c29361612b675858bad9561618166585858591616189679858bed966161536698585e1926162dba7185aabc8c65aa30b0e3d30c2c5d74830b0af73f42c5e44bd0b08993742c214c9d0b0c533b42c294cad0b0d633342c5d8c8d0b08e33d42c378cb50b0db33542c2544950b31f53942c2a1450195285862198a161b124285aa429f21617865c858bed9b21618164c8584ad9d216e7720e3caa42c2c14c90b16dd2242c38f4f10b25e12c42c256cd10b0b5b2442c302ce10b0d0b2842c312cc10b171b2042c376cfe0b55792f82c9304b1f16f05862193c16ec0a77058b4c95c163d326705864291c169b027b0584ad96c161ab66b0585ad92c162eb67305860594c161c166305868590c1616167d058625974162fb66d05846d934162e36750586ed954161536650585e1914162dba79059e9396416160a6905a702924162f7271058b7e9441617066105bcb49041612fa7e05906297816ac026e0585c2889da9c0b0c7b35bc5d816f40a56058483998162f0e46059abb85feaf40b40612d02c2b7cd40b17df2502c3624e40b0c012902c3434c40b0c432102d13e4f80b0e392e02c7c14d80b52f92602c2f0ce80b17db2a02c7f6cc80b3d7d2202c302cf00b0e0b2c02c232cd00b095b2402c7d6ce00b1edb2802c5aacc00b0e3d2002cfde4fff3175d2ffcc21b4dff361f927fcc2154eff32b672bfcc9bf4cff332e723fccc7acf7f30d692dfcc39a4d7f309c125fcc2d04e7f30e2929fcc2884c7f31f2121fcd67e4fbf31f352efcc7c3cdbf30d3926fcc5e44ebf36fb92afcc2544cbf308a922fcc378cf3f30d630f89567e6d2f269f985c1927e61a7271f98bac947e6107208ceb0fcc5ae483f30c013f7cc237cbdf332e7377cc2e0c9df30e373b7cc25f4adf30d69337cc39a48df30d393d7cc2704b5f31759357cc5d3c95f30b41397cc7c84107152f98b6e98be61c7a42f985ad9f3e61a165cf986ed9b3e6b1f24cf9aa7c9d3e619720e36aa7cc2154c9f30cb918f5513e6a1f278f98f9a8f99ab1f30b05347cc36a491f35601387cc2e1451b550f9841f983e6121a40f9842f9fde610aa5f7993ba9bde65c1a4f7992e69dde6651a577990ac99de6171a477997ac9ede614ca5b7985e687c0ad6f35579065a52de615fa73799f3e94de61a626379840990de61ac67d798f99975e619666d798faa87b529af30d5d3abcc22441c29557985d8995e6160a457992a59e5e63eea597984828c1c2d2f3173f24bccad9c11bd71798fd4945e610d261798594905e619921f00bf3cc2ec4bcf30b05373cc310c9cf331773b3cc7b74acf30e3d333cc256c8cf30b5b3d3cc5d6cb4f30c0b353cc342c94f30b0b393cc312ca4f317db313cc5c6c84f30a9b3e3cc2f0cb8f30cf5363ccc38498f30bf13a3cc2414729554798537991e61cde5bb8a23ccb8641ae178798489961e6162668798b89921e61ac670798471941e63dc660798fb9901e617667fb986f997ee65eb22d34b7dcc5e444b254fb984ee9dee619ea57b9871e99ee63d2a47b984ad9eee6181617eaaddcc24bcdb716bb9840992ee6718209d8b9dcc5d74a7730af731dcc5e44877309513edccfd3411315db98b4c82bdadb730c0126dcc2c14eb730d0d2adcc310ccb73775922dcd1ce4f37336192cdcc2f0cd37317db24dcc7f6ce3737d6928dcc302cc3730e0b20dcc3524fd7317492f5cc215cdd731f57275cc7c5ced730ad72b5cc222ccd73095b235cc5aacf57325a92d5cc24f4d5733f79255cc2664e5730ab9295cc27b4c573085d215cc279cf97322152e5ccc454d9730be7265ccad94e97308e32a5ccee54c97317e3225cc364cf1731f932c5cc294cd1731ed3245cc27cce1732159285cc5c0cc1730d7d205cced64fe730bf92f9cc5c14de7317f9279ccf6e4ee7308172b9cc5f9cce731eb90bec51ce618027b3985d896ce6160a6b39868692ce68db27339868a94ce613ba6339867a90ce61c7a7d3984ad974e61ab66d3985ad934e62eb675398605954e61c1665398685914e6161679398405964e6189669398ba5924e62d9671398415944e612d661398bf5904e62d367e39859d978e612566e398bcd938e611b676398645958e6179666398b8d918e615367a3996a0968e661c26a39b200928e617e272398606948e6161262398482908e68ab27c3986be970e652c26c3985f2930e61bca7439bbec950e61292643985a4910e610ae78398fab960e63e2e6839856b920e64b52703985f3940e6d8326039840c900e615727fd984f697f6613ce6fd99dca93f667c9e3114bbecc3004afb30d0d33ecc33348fb30cb53decc200cb7b317d535ecc2a2497b30a9139ecc7e44a7b30ce931ecc2d0487b33c093eecc9dc4bbb366d936eccf68c9bb30adf3aecc20fcabb316b932ecc24348bb35ed93cecc2a34b3b30c9f34ecc32dc93b30b0f38ecc7b3ca3b309ed30ecc362483b30d293f6ccb7243f515ed9849b9bb667ba64ed984f69db667e4e56d9a56c831dacdb30829040c51b6615be7ad9b56c8217ab5b3089105f85ab66b9b20e1ea56ccc454e5b308e3184454b66188662d98f8d90b6612b67cd9931c83032b9b34f59366cc5f7c99b326fd041f5d366121a54d9a46c99366151a44d984ff9e366196e58d9855c9a36613da2416a46cd0364e1b316b7286cd5da4c1b33d670b9f503665eb27f599b2797d6614ca6f5999f38c7aa9eb316990bfb5dd663e6a5759856f91d62ceb309053db451d661c3e7b59858296d6618866b59acac92d662f0a73598bdc94d6615066359aeac90d6617867d5984cb9f5a2bab3455936acc24dc9ab309993aacc337caab3))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0b2ecac5f6cdb2b175b1bd45365618027595858295656108a6595b84a9165616827995ab4a9665677e2699585d892656160a7195868694656188661959ebe9065614da7e9585e197a561c7a6e95848293a5612b67695915a82fc2ad2b0bb1334ac5ffc8d2b0b713d4ac5c44b52b3593354ac310c952b0a51394ac7b74a52b0e3d314acb784852b095b3e4ac356cb92b0c0b364ac382c992b098b3a4ac5f6ca92b0b4b324ac2f0c892b17a33c4ac2144b12b0b95344acfdc4912b0de51fd85c256188650958bff982561552409586b49fc564dfa5f1584af9bc563dba4f15871e9dc565bc2571594d899c5612b647158bd188622f62b6d81068456c561cea6f28b58ac235418694b1584f69cc561a5253159ee498c56112643158b499f45668ea5d1586b19b45615c64d15867e99452ea2b0d632a8ac2b8cca2b1ef3228ac2bcc6ce97915860096456134a691586509245617420d68b88ac2d04a22b29b1308ac32942ec94115849797852fc2b0cad3592578562fbe6e15b57293856174a761586ef94852ac2b0af5330ac7a548c2b0b953d0ac7e4413495a1585d89a85661c24a1585ca9c85611120bf0a90ac34bc882962158686908563f567c1592c7831aab82b0afd22b45b0562d3216f6a60ac2bf4e82b3a6d1f3e550562d320c0eb20ac7b7476214415859a9e0562dbe5b24ac0ac27b4d02b2215240acc454e02b08e3280ac5f8cc02b1f93200ac294cffcb1ed32ff2c27ccdfcb215927f2c36c4efcb08432bf2cee54cfcb170323f2c7c0cf7cb3b592df2c5c14d7cb080525f2c3014e7cb0d7129f2cc224c7cb08c321f2c3444fbcb091915ba57796160a6de58686937961aba75e59fbc9579612b665e586ad917962eb679e58605967961c1669e5858592796131671e58415947962fd661e58b4d9079612567ee584f597b9615366ee5840a93b96181a76e5872295b9619d266e59d8891b963fd27ae58f6e96b963e5a0cccb572df39495cb0b1f3972c227ca5cb082f3172d6c9485cb0a353f645f39615be5ce5a7ac9b3962d724ce584cb9d3961b1254e5873799396deca44e586979e3961bbe58e58b6f9a39680c248e5bf649c396433250e599be9839657d240e595609fd96730a5f6586349a982decb66a527b2c29bceecb0d2f2bb2d1d94cecb0ddf29b251d9617627b65862196d96136a6b6586da92d962e6e7365b4d283032a6cb7ec931b2c28d486cb17353eb2c24dcbacb4d6536b2cfde4430d4d6586009d5961a1a556586219959614a2456584ad9e5961ab6596585ad9a5962eb6496586059c5961c1651658685985961616416585959f99615565e6586759b9962d364e65856d9d9962fb6566584f5999962f364665846d9e99612765a6586459a9963ed64a6586359c99615365265b252989962f1a4265852e9f196104a5c65866f9b196ef4a4c65be529d1961786546586019919618ea4465a6529e196181a5865a6009a196122a4865842c9c19612ea50658bb2981962d824065a5bc9fe9619c25fa584509be963e424fa5841c87d3aef4b0db12bd2c2c14cf4b0c4323d2c5d14f74b32872dd2c2f0cd74b52a525d2deda4e74b0b0929d2d6694c74b0c7721d2c23e4fb4b0d8f2ed2c29f4db4b08ad26d2c5fdceb4b1f492ad2d2314cb4b3d6522d2c26c4f34b0dd106b85669677ca17f6b4d2c2a6c934b0b0b38d2c5d6ca34b3f7930d2c25dc834b3be506075fa9618865ea58f619ba9613864ea59a3c9da96c80256a5915a8256acd4b0ddf2352c5b7cf54b0d2f203056a9614ba6aa5841289fa2954b0b4520305ca96195a4f44a952c37d4c54b0cf52152c7b9410297ca585829729618866ca58bd199d62994b0b053a52c2be4a94b0c751ad4592961a1a44a586669e296195a6324ac52c25746ff168a5841283332914b0b053852dbc94a14b0a353052d5114814b0d993f92c37dcbe4b3be50fdb5bc9641022e86a792dfb24ee4b3b812b92c266cce4b2e812392c342cf64b0e4b320056c96a88a7ec8b592c24bc964b6325041f5cc96121a53258f668f25ac64b17df2192c29bcfa4b79452e92d48942fed6d2586d893496d24a75258f589549613626525849b914961b1e7925849896496146242c4b492c2434924b08433892c204ca24b0e133092c358c824b1ee33f12c26ccbc4b1ef33712c5bcc9c4b0b8d3b12c8564ac4b66453312c5df48c4b08c33d12c7af4b44b1f033512c5bb4126d4a2585829c8963d7229b4a912c337cc44b0bb12112c2c14f84b090d2e12c210cd84b0c432612de714e84b08132a12c304cc84b0e132212d2314f04b0d632c12c238cd04b1ee32412c26cce04b1ef32812ca794c04b16f32012c2e34ff8b21592fe2c5b5cdf8b664527e2cfde4ef8b0d7d2be2c5df4cf8b095b23e2c356cf78b08c32de2c302cd78b0e0b25e2c5f0ce78b0c4b29e2c33acc78b17db21e2c2cecfb8b09eb2ee2c2f0cdb8b0e0526e2c8da4eb8b45592ae2c37d4cb8b16f522e2c7b94df0979c586d8967163d6269c584d892716126e71c5849894716146261c599299071618ee7ec586ae97b167ef26ec584ad93b161ab676c58bad95b16181666c5870591b1616167ac5862596b1610566ac5849592b1618d672c5867494b16e98a62c586c790b1617a27cc586e8973167aae6cc586b8933161cb23d64ba62c2ec4a98b0b053262c7ae4898b08f93c62c5d14b18b0c193462c2814b5b148c584099c316142650c586b19831615c640c584b19fd1613665f458b499bd1665b27c18a7a2c36c4ee8b0b052ba2c210cce8b2be923a2cd2ecf68b0e392da2c26e4d68b0d8925a2c2b7ce68b0a6f29a2d9514c68b0c7921a2c29e4fa8b0b2f2ea2c393cda8b0daf26a2cf9f4ea8b0d312aa2c2bf4d77165458bef91516107e7945866f96516121a6945a62292516102671458709945161ac661458f719051613667e458f79979162de66e4585c69391642b27645b3229591615fa1f4eb322c24348c8b17033d22c7b341a055a4586f19a9162fc64a4586b19c91611c652458f799891619e66e90a122c33d4f88b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c8d90cc932361c7a748da030952364ea6648d84ad912362e6a788d8605962362d36760cb446c2274911b0c773846d6694126d508d851e9823612b6408d86ad9fc3616b65f0d8bad9bc3618164f0d87059dc361a16570d858599c361016470d86259ec362e965b0d84b59ac3619d64b0d8b4d9cc3615b6530d859d98c3613d6430d85e59f4363ed65d0d854d9b436c8024d0d8f729d4366602550dac868387aca1b08152286c3854f21b17c1071256436160a690d8621924367702710d8b9a94436d5ca610d8bc2904361b127e0dbb0697836104a6e0da30693836ea020bc2bb06c3434ac1b0ccd3306dca94c949460d86009e8361a1a5a0d8bc69a836104a4a0d9a8a9c836a54a520dbdb4988363f46420d95ef9f03614065c0d8b609b0361bb24c0d85a09d0362e420a88aa06c224cc81b16932206c358cf01b0ae32c06c26ccd01b1ef32406c2bcce01b21592afa540363ee63db4b006c36c4801b3c773ffac28c4e8e95ff586ae966d2dfeb0d0d27fac5dacefeb1f6b2bfac302ccfeb0d0b23fac5a6cf7eb0b5b2dfac24f4d7eb0a5d25fac2574e7eb7a35066654fd61b0a63f58b6990fd63da67df586b1977d611c66df584d9937d63de675f58679957d63e0665f5b8d085c0a8beb66753cfacc454b3eb221534fac224c93eb08e338facad94a3eb0d6330fac5f8c83eb1f933f7ac7b4cbdeb0973377ac27cc9deb09b33b7ac2434adeb0843337ad79d48deb0b8d3d7ad8bd4b5eb1729357ac5c1495eb1f79397ad8dd4a5eb1f5d046158bd6100242f5b33a9f3d6622a5cf5910a9b3d611264cf584719d3d656ca54f586b1993d62fc644f58fc99e3d63da658f584b99a3d613e648f5af3a9c3d612c650f590ac983d63e0240f586c29fdd63d225f75840292b62deeb0b61137e53dd61002777584b095dd618c21f00b3bac3574e98947758bc89edd611ba5b75b8ba82542d6eb080125bac3194e6eb0a6529bac2c947c196375840090dd612c67d758429975d655b21f00b6bac20049aeb0db13abacc224aaeb0d7132bac7a448aeb0d113cbac7c04b2eb0cc90bf45a5d63df21fe8a4bacae6c1219717586f1945d61ac661758619905d614667e75a43085c52bceb0db1373ac210c9ceb0bff3b3ac7ffcb4e95675924c8310acceb53b5233ac332410d17a75848887c02b4eb0cc9353ac244494eb0e51393ac3644a4eb0d71313ac5de484eb17e93e3ac7ba4b8eb0c5d363ac7f0c98eb091906c25d1d613a20d70aa3ac2f441361647585ff911d62ffe78758fff961d6112668758549921d61ac670758471941d6122660758429901d62fc67fb58b9997ed642ca6fb586c893ed6100a77b584a895ed6193267b5846e831528f6b0bff3ddac224cb76b087335dac2ea4976b1fa939dac2b241bd953b5840098ed6562a43b58fd49f6d63f665db585949e4d2db6b17db26dac20eceb6b0c0b2adac342ccb6b095b22dac266cf36b3b81061e566d6160a69b58b7c926d611220a18b8dac5a6ca36b099b30dac302c836b0d0b3f5ac38acbd6b0c2b179a5bad61bc64eb58b699dad618a656b585b999ad62dc64ab4a35ac9734f56b08552d5acc7d4d56b2653107a52ad6100272b586d894ad6d66a62b59dfc90ad63e027cb58bbc972d612224478b65ac2004996b090d3a5ac7ffca96b0ac9325ac3324896b0b8d3c5ac26ccb16b1fb3345ac358c916b1ee3385ac224ca16b09d3305ac2f4c816b16e33f9ac7ea4be6b1f01379ac2c84ca694f3584869dcd6162657359eb299cd6f0f2473584719ecd62f9a3b64ad9ac7c04d66b0843259ac2ffce66b0b29299ac8aa4c66b1e91219ac2014fa6b0e512e9ac3264da6b0b19269ac2ba4ea6b0add2a9ac7c8c1b0965358fe2821928a6b372504345e4d650b21f00ac9ac244cd26b0b13249ac358ce26b08e3289ac224cc26b0bb3209acc7d456297e35ac0a978d641ca2b64b71ac2c149c6b09793b1ac3114ac6b0e452330598d663ea1fa8a31ac357476897a358621968d62ed66a358fb5928d6181672358685948d62fb6623585ad8dea2846b0d6106dd5f0d61ac21f36ae1acfebc1cbd6c358f6e930d61c7a743584ad950d61816643584c5910d62fd63b10bc1ad78543f7d583586009a0d6160a48358bff9c0d64a6e503590cc980d669764035b9ca9ff56f72a5fd585fc9bf56108a4fd5b8aa9df561cd257d586b499f56972a47d58fa49ef562f425bd585a09af5614424bd5b7aa9cf56bbaa53d5af6a98f563d4e43d58f9f9f756197e62e4aeeac2004dbab090d26eac5ffcebab0c492aeac295ccbab171722eac7b9cf3ab56012ceac3624d3ab1e9924eac38f4e3ab175d28eac7b74c3ab0de720eac2a5cfdab085537dc57b562ffe6ed5b36a93b561c4e76d58b8f95b563e3e62e4b36ac20048dab0db13d6ac5ffcb5ab5355356ac5d4495ab1f51396ac5e9ca5ab1f47316ad580485ab0d893e6ac7a64b9ab0e3d366ac5d7499ab1edd3a6ac331ca9ab1727326ac215489ab17913c6adbee4b1ab0951346ac378c91ab17e3386ac358ca1ab08e3306ac7c4c81ab0c133faac22a4beab0d3906585bd5610024f5586d89dd563dc2575586f099d562f76475586c49ed563d325b5598749ad561bd24b5585f19cd562ec61792a9aacb9f4c6ab090d21aac210cfaab62e52eaad5804daab1e9d26aac2674eaab0d9d2aaac390ccaab0e3d22aad3604f2ab0d892caac7b74d2ab0e0f24aacf92c1abd71558600945561762615586869055618867e558bff979567afa6e5586549395614da765584b6959561ada6655855491956d32a7a5585e1969561c7a6a559ed1929561682725585b8949562e2262558bd19095612b67c55ab0097156d52a6c5586059315610fe7455873f95156160e64558bd39115614ae78558f979615619de68558f9f921562e3e705584af941563f166055860d901561c367f9585b097e569b2a6f9586bf93e56ff227795851a95e5656ce67958b9891e56d62a0e3ebdcac2c14b72b174535cad01845cf94b959df883002e72b0c4329cac7eacc72b0c6b21cac302cfb2b) (ReplayFast.packedGroup 6 0x71b4ad8ec3004d63b0bb1258ec310ce63b0c41298ec27c4c63b0cf1218ed5114fa3b73912e8ec3074da3b27c1268eca204ea3b0bdd2a8ec5a6cca3b099b228ec302cf23b0d0b2c8ec7bacd23b083b248ecad04bbd9711d85d8944761886611d8b4c904763d327e1dbc0e978761b6a6e1d857a938761bea761d84fb9587618f6661d85f391876d82a7a1d85d896876a88a6a1d9440928762d36721d84cd948761816621d8685908763dd67c1d87259707610766c1d9d909307617ba741d854a950761c2a641d856391076b5b21eb6bc0ec27dcb03b0c0f340ec31ec903b6c15380ed5114a03b0be7300ec2b1c803b0b053ff6ca204bfdb169b37f6c266c9fdb2af13bf6c302cafdb0d0b33f6c2e248fdb1f1b3df6cf184b7db083b35f6c303497db0c7517205cfb62d3653ed860598fb614d643ed8f7599a32fbdb4f5912d1577b618026ded85d8937b62fc275ed860883852abdb1ebd0461597b6160a45ed85cc9e7b6510259ed84cd9a7b61a1649ed841d9c7b62d72574ca8f6c2c14c3db0c4320f6c24dcfddb0b992f76cafa4dddb21992776dbfd4eddb40612b76db854cddb5b252376c38e4f5db17852d76c2e94d5db17352576cfac4e5db0d892976d3d64c5db72a52176df5a4f9db5f6d2e76c302cd9db095b2676c24f4e9db0e3d2a76c2974c9db095d2276dd834f1db0bc32c76c7a6cd1db0da32476d4b64e1db0e0b2876deda4c1db17e52076c7d2cfedb0d6b15ef57db617626f6d862593db62e96776d84b595db619d6676d8b4d91db63dca7b6dbb0696db6b54a6b6d841292db614ea736d86fa9d112a6db0bb131b6c2c1486db57253eb6dc334badb7dad36b6c5f6c9adb1fdb3ab6c28ecaadb0c0b32b6c382c8adb1f0b3cb6c7c6cb2db16ab34b6c396c92db0d4b38b6d9004a2db307930b6cbf1482db0a0d3f36c7c24bcdb08f53736c32249cdb16f53b36d31b4acdb0d5d3336de9b48cdb62cd26d65e9b6160a5a6d86869a9b61a9a4a6d8b739c9b62d2e526d85cb989b613ce426d85cc9f1b63d325c6dbf649b1b673463a40a636c2c14e8db0d0d2a36da1b4c8db0d4d2236c5b9cf0db0b992c36c37741479686db836921b6c59a1fdcb836c3774a0db0b053036c343480db0bad3fd6c21b4bf5b4d8137d6c29b49f5b7ec93bd6cfde4af5b094533d6c2e648f5b0c393dd6c5b5cb75b1ed735d6c38dc975b0d3739d6c375ca75b6f7531d6c3624875b16b92cb05f6b6160a5dadbe669b6b6f35a4dadbf649d6b617320936aad6c3434cb5b1fdd22d6c952c4ec179ad8621966b62eda69adaa16926b61aba71ad852e946b612ba61ad8bee906b617ba7eada66697ab617866eadb09693ab6400a76ad868595ab6191666ad85e591ab61a367aadb55696ab6132e7c2cb556c3004955b0b053956c3434a55b0cf53156cbf14855b1f1b3e56c302cb95b098b3656c5fac995b0b3b3a56d1cb4a95b3b813256ca204895b0ccd3c56c30dcb15b36b53456c5eb4915b1fad3856c8da4a15b09053056c5e54815b0dd73f96cf9c4be5b0b393796c2a849e5b08353b96c34dcae5b0d893396c2cd49829472d86009ecb61a1a5b2d84a49acb61a924b2d87409ccb62f02532d86a698cb62dce432d9d209f4b6113a5d2d84009b4b6160a4d2d85289d4b615c2552d86c4994b62d72452d859a9e4b614d2592d86dc9a4b61372492d8bf39c4b6102e512db76682f9ac25b0b052096d9004fc5b0b892f16c312cdc5b0a4b2716c302cec5b0e0b2b16c7c6ccc5b0d8b2316c7facf45b4a2d2d16c33d4d45b3e910406528b61a1a722da616948b6f85a622d86a6908b6deea3a40be16cee04b85b28813616d0b34186d4c2d871b9d0b62d2e2880aa16c3004c85b0b052216c3434f05b0a512c16d8b34d05b09492416c3524e05b0e812816c5e04c05b0d4d2016c5b9cff9b3a412fe6c2e64df9b089d27e6d4b34ef9b0be72be6c5ae4cf9b53cd23e6c3514f79b64012de6c312cd79b0c0b25e6c222ce79b09cb1b9054f36100263cd858290f3614a27dcd9002977365f8a6dcd868593736113675cd864595736179665cd870591736125679cd8570967361b1269cd859a9273614d271cd8622947361b7261cd84dc90736899a7ecd8bf397b36102e6ecd86bc93b362ff276cda9fa95b3642b266cd8f7991b3613e67acd86b196b3611c66acd840992b363ec672cdaa3a8a232a59b6f750b4b58b3651020936a166dbdd41c6d7ccd854c973362d326ccdaa669fb22999b16d73a66c279c510154cd85f39933651021ed6a266c3004f19b0d0d2c66c2524d19b0b492466c7fa413cd70cd84ad94336c7022080b066c7bac819b09eb3fa6c302cbe9b0e0b37a6c312c9e9b089b3ba6d90046601574d87379ed32ce9b0d1323a6c5d8c18a57b4da7ac9ad32b69b089d049b5ad36160a4b4da3469cd36f51a534d870f98d361b12434da7929f5362e6a5d4da0a69b536126e4d4d866f9d536113a554db472995361b72454d84dc9e5361b1e594da6229a5361c26494d91ba9c5363dc6514d863198536137a3374a0a6c36a4fc9b6c4d2f26dab94dc9b08012726c36c4ec9b0b052b26c337ccc9b5c152326c7d3cf49b1eb92d26c363cd49b6d252526c23f4e49b24472926c26c4c49b1eb12126d51d4f89b0dd12e26c28c44a116c4d8600931361762744d8582951361886644d85ee911367702784d86b2961362d36684d8f4d921361336704d86cd941361736604d8605901361c167f8d868597e3616166f8d8f8593e363f56778d8f7595e363e96678d8b5591e361c967b8d857596e362e566b8d8b8592e36c802738d8f7294e36142a638d840a90e361c127d8d863a976361bea6d8d85f8936361786758d8482956363d46658d866f916362fee798dae0a96636918a698d9f43926363e9e718d8f58946363e22618da512906363fa27e8d85a097a3610b26e8d854493a362d420a38bb46c358cad1b08e3280659a36ca1a0c00a346dca34f51b0a352d46dfb24d51b57252546cee041c3d728da84694a361aba628d852e90a361c3e7c8d86c497236d11a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e12701c32ecec0766032b01c3074a6796603bd3096c928c070b6131015e80e18165a0386859a80e2fb64a0385ad9c80e1786520384ae828f2c4076c3d2101de00cf80728812e01c5a6cd807099b2601d5c94e8070c0b2a01c342cc8071eeb2201c20ec76417803871e9600e16b66803904c9c33290070c013801c2ec4a0070b053001c310c800770fd3ffec38f4bffb095b37fec356c9ffb0b5b3bfec5d6caffb0c0b33fec382c8ffb0d0b3dfec2c2cb7fb080b35fec312c97fb16cb39fec25aca7fb17eb31fec5a6c87fb17db3efec2cecbbfb179b36fec236c9bfb0c8b3afec2f2cabfb171b32fec2a6c8bfb2d413cfecc384b3fb543d34fedc33493fb759d38fec2fc4a3fb0bc330fec241483fb1fa33f7ec35f4bdfb2961377ec37949dfb09e53b7ed4bf4adfb28c1337ec32d48dfb0bd53d7ec200cb5fb1795357ec7e4495fb0b41397ecf02476c152fd840098bf61b6242fdac7e9f3f689fa5cfd855c9b3f6488e4cfd8ffd9d3f6b64a54fd8ba8993f63ea216b0a27ec2d1cf1fb0dbb3172563f62ec268fda11a923f6168e7a60b87ec2c14a1fb0d0d307ec310c81fb176d3fbedacf4befb16e537bed50f49efb6f3d3bbeda2f4aefb44bd33bede5f48efb0c0b3dbec7c6cb6fb095b35bec28f496fb0a5d39bec3794a6fb0c9d31bec303486fb17ad3ebec2114bafb640136bec292c9afb0d4b3abec382caafb1f0b32bec5cec8afb0a3b15045e5f61886597d84059a5f61316497d86259c5f61056517d8bf5985f62fb6417d859d9f9f617865e7d8b919b9f6ecfa4e7d8bb0824daecfb0bb12b3ec2c14ccfb0d0d233ed96f4f4fb0cad2d3ec7eb4d4fb17ad253ec8da4e4fb1795293eccd24c4fb0a91213ec2fe4f8fb09052e3eda674d8fb0bf1263ecf9c4e8fb759d2a3ec5fc4c8fb0a21223ec28f4f0fb0d5d2c3ecf68cd0fb6dbd243ed01f4e0fb0dbb283ec21ecc0fb55bd04bd501f6126e7fbd840097ef63ffe6fbd855c93ef6615277bd9a3a95ef69e6a67bd847191ef610d27bbd95b296ef613c66bbd8bf192ef63da673bd84f994ef61ca263bd90ac90ef63e827dbd8588976f62dd20d84b6dec2d1c9b7b1ec73adec331cab7b0ab9258a596f6160a45bd864e9e6f614ba59bd851e9a6f61ab649bd85ad9c6f6e19a51bdbace986f61c1641bd86859faf617ca5ebdb4ce9baf612564ebd8b8d9daf6161256bd848299af63f4646bd86be9eaf63ff65abd84539aaf6126e4abd86009caf6133252bd855c98af6196a42bd85ea9f2f610065cbd8bca9b2f615224cbd8fc89d2f6168254bd8674992f6cdb25ed8a25ec3434f17b0c4d2c5ec3534193968bd842d922f614b670bd8605942f61a1660bd8625902f619367f3d85ad97cf6c8027b3cb79ed5cf49e7b0c0b3b9ed1cf49679573d8b4d99cf65102473d85b09b0f2f67b0c0d2d9ec379414796b3d85b090cf2967b2881399edd0f4ae49533d860098cf6188227c0a19ec3004fa7b0bb12e9ec3434da7b5a3d269ec3104ea7b16e12a9ec32ecca7b0cf1229ecb504f27b36b12c9ec5facd27b1feb249ec2eece27b0c0b289ec382cc27b0999209ec2ae4fc7b095b2f1ec7a6cdc7b0a3d271ec3574ec7b0a5d2b1ec7eeccc7b0ccd231ec32b4f47b7e35063d568f61a1a6a3dbc1e928f6183a723d868e948f6d87a623d8666908f62d367c3dab92970f61816743cb61ec5aec987b0e4729ee5d0f6993a0b04aa1ec2574c87b0c75221edd6741479783d8621960f697ba683dbfee920f6147a703d84ad940f6eb3a603d8605900f618ea3e88bfeec310cbfbb0a5d37eec25749fbb0bc33beec5f6cafbb1fdb33eec302c8fbb0e0b3deec216cb7bb1feb35eecb2d419394bdd86219cf76198643dca9eec36a4c7bb525d29b650f76d3ba7dddb86697776147a6ddd852e93776a1ba75dd860595776189665dd8bf591776c80279dd965a96776b9ba2004b4eedab7493bb0a5d38eec28f4a3bb095b30eec5d6c83bb759d3f6ec302cbdbb0b0b376ec29d49dbb0c4b3b6ec5facadbb0a9b336ed6d748dbb1e953d6ed6854b5bb0bd519a45ab76a1ba4adda66e9cb76181652dd987098b762fd642dd864d9f376596a5cdd86859b37614b60c9ca66ec2ec4e9bb0b052a6ed4374c9bb0c0b226ec312cf1bb096b2c6ec5facd1bb0bf1246ec2414e1bb296119a454376160a60dd86869037610b67f5d84ad97d76193a6f5d86a693d76596a775d840d95d7644e2675d858591d76120a7b5d8f9d8dad2b6bb0bb135aec312c96bb096b39aec5faca6bb0bf131aecb2d4ac29435d86009f5761a1a5d5d86219b5762d8a4d5d8f629d576138a555d842699576129a455d841b9e576193a595d84cc9a57610b6495d862d9c57614b6515daf70985761816415d87059f9761a165e5d86379b9762fd64e5d8bed9d97613d6565d85ad99976b4ba465d84ae9e97617ba3620ad2ec310cd4bb0815252ec28f4e4bb0c75184c54976160a625d85cc90976fbda7c5d873796172b8bb0843362ec244c98bb17133a2ec358ca8bb1ee3322ec7dcc88bb0df33c2ecece41205585d85d89a176160a485d86219c176bb3a505d84da981761b6a405d8bda9fe761b865f9d86839be76174e4f9d862b9de7615e2579d9b5899e763dba479da9ce9ee761a8a5b9d9a279ae76181a4b9d94409ce76666a1f1aa9ced0454c73b0d1d21ceca204fb3b0bdd39f657676b63a6d9d84cb9fa729b3b697505825d67612b6559d8bad996761816459d85859e6761896599d854d90672d33b0bb124cec29d4e33b0de528cec2fc4c33b56a5051e50676c8020c0cbf4ec34bcbd3b0b05374ed51149d3b0d1d3b4eca204ad3b169b334ec266c8d3b0c0b3d4ec342cb53b0a8b354ec29ac953b1eeb394ec7c6ca53b1f5b314ec38ec853b0e4b3e4ec20ecb93b549d364ecec84993b34093a4ec2e2478c1549d860099276160a449d86219e27614a2589d85ee9a27613ba489d85e19c27618ea509db34698276152a409d86069fc7661c25f1d87229bc76c8024f1d85919dc761502571d871299c76122a471d86489ec7654e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6813a6529204e145a701387169404e42e260139be49004e3dae7fe38b5b97f8e13ae6fe3848a93f8e9b3a77e385c295f8e13f267e38b4a91f8e11727be3864896f8e999a6be385f892f8e2e8273e3858494f8e151263e38fe890f8e1b127de3a0f487ac2bbc70bb136f1c2c149bc70d0d3af1c2bd4abc70a9532f1c2fc48bc709f93cf1da78cb3c773ed06665a78e1a1a49e385169c78e42e251e3840a9878e1a7641e38585837aafdc716992f71c2664ddc7711d0f6b53b8e108e76e3843d95b8e2d3254e2b371c34348dc717db3d71c20ecb5c70a3b3571df5a495c70c0b3971c342ca5c71f0b3171c7c6c85c70e3b3e71c266cb9c70d4b3671c333499c764013a71cce2c42e154e385829938e1a1a44e3ab319e38e2eda58e3bcb19a38e1b7648e39b9a9c38e157250e385169838e1c5a40e3adb19fd8e5be25f63b2009bd8e4b6a4f638f7c9dd8e15f257638bdd99d8e14f6476384649ed8ea81a0868adb1c2ec4d6c70af525b1c5dd4e6c70a9529b1c301cc6c7081521b1d330cfac71eeb2eb1c2facdac75f4326b1c302ceac71f0b2ab1c5eeccac70c4b22b1c34acd4857963868e9658e510269638b4d9258e1336716386059458e1a16616385459058e14d67e638f759798e3e366e638fad9398e1c767663872595272acc70d0d3331d59d48cc740613d31cca1cb4c7095b3531c356c94c7759d3931c302ca4c70e0b3131c2bd484c70a953e31c39acb8c709eb3631c24ec98c724193a31db30ccd195463841d9918efad2446386859e18e133621b4ac31c2194d0c70d210f805218e188670638b4d9418e13366063ab929018e18167fa3868597e8e1d066fa38f8d93e8e1c7677a3872595e8e107667a3b20091e8e17867ba3863a96e8e67160b22b5d1c300497470c4339d1c3104a74716e131d1c32ec874766033ed1c2f74bb47551d10da5b68e18024da385d89d68ef04655a3a7519968e188245a38b709e68e3fc259a386089a68e197649a386239c68ecc0651a390da9868e3d3641a387059fa8e3fd65ea3b8819ba8e2eea2d40a751d308ced476b23041f55a8e100266a3b33a91a8e1b227aa3844996a8e15266aa386b192a8e11c672a384b194a8e10a662a386b990a8e2fc67ca38f699728ed66a6ca3bd3a8394299470b053a51c310ca947095b3251dfc8c894708453c51d9004b1470a4b3451c352c91470e0b3851c7c2ca147173b3051c28ec814736b505e15fc8e3e365f2384ad9ecf2de47082b2791c28acee470c0b2b91c2c2cce471f1b2391c256cf647094b2f9e56c8e15ea4d42b591dcc8c9647099710da5cc8e160a5323ac918310ac64716e12191c32ecfa470c472e91c2eecda471f1d33015348e160a752386219548ed44665238b5b9148e2dce792390da9648e2d3669238f4d9248e13367123ab929448e1816612387059048e1a167e2386419788e12b66e238b9d9388e10767623851e9588e12ba662385e19188e19ea7a2395789688e120a1fa2b511c343494471f1d3911c3074a4470d1d3111c2b5c84470ccd3e11df00cb847169b3611c302c96794c238ffd9d08e114e6602aa11c2434c8470dcd2211c5b34dea9782387019608e90066823857a9208e2eea7023867a9408ebc066023a9819008ec1867fc3b3e197f0e2eda6fc384f693f0e89fa77c385a395f0e1b763a58b3e1c2d84978547c384219ef0e2e065bc38f819af0e2efa55eca5e1c2ec4e7870b0529e1c3434c7870c4321e1c229cfb8770c32ee1c5aecdb870dbb26e1c301ceb8709992ae1c2ae4cb874cc322e1d7d0cf38717bb2ce1c3574d3874d4324e1c28f4e387406128e1c9d4cc387095b20e1c356cfd870df52f61c302cdd870e0b2761c312ced8717db2b61c2d2ccd87092b2361c39acf58709eb2d61c24ecd5870bf12561c2f0ce5875ff52961c2244c58716f92161cd6c4f98731712e61c2454d9870b2d05915330e11fa74c3b2619530e1b1230e8b261c378c898717e33c61c358cb18708e33461c7bcc91870cf31b3a5c30ecc0650c3a25e9290ac1870c432061c216cfe877a03052d57d0e10026f4386d893d0e10867743a22195d0e69ca6743ac2191d0e2efa7b43847196d0e68ea6b438fc992d0e13e67343843494d0e11866343b65a90d0e3ef27d4384119750e3dc26d4386f082fa29a870bb13aa1c2c14aa870d0d32a1c35748a870a3d3ca1c256cb2870d5b34a1dc33492870c0b38a1c382ca28717f530a1c37d482870c4b3f21c2d2cbc87092b3721c39ac9c8709eb3b21c2fc4ac875ff53321c22448c8716f93d21c38b4b48735b118b85a90ebfea0bf0a521c310ce48748432921c2f0cc48717db2121c28ecf8870c0b2e21c7c2cd8870b1b2621c7c6ce8870d4b2a21d9004c8870cb517e25110e4cea78439f278d392b08726753421c8ed469c9484386009c10e1b62504385d89810e1a1a40438be19fe0e12ba5f83863a9be0e147a4f8384ad9de0e1ab657838bad99e0ee19a478386059ee0e1c165b8385859ae0e2fea4b8384059ce0e189653838b4d98e0e1696438387359f60e13d65d83849d9b60e15364d8385f89d60e671655838bf89960eb62a458385919e60e42e2598385a09a60e2d7a498386669c60e62e2518385109860e195a418385089fa0e11225e839ed19ba0ef9064e83855c9da0e61525683a79a99a0e11c6468395b29ea0e1ae25a838bf19aa0e13e64a8387289ca0e42b2528386c898a0e3e064283933a87adaf9070db12e41c210cd9070d372641c7b5ce9075f032a41c2a14c9070e852241d7174f1070d712c41c3644d1070e512441c378ce10717e32841c358cc10708e32041c7bccfe070cf33c2e57c0e1b626f03842193c0ef0f2770395b295c0e1ae2670386c891c0e1ca27b0386f196c0eb48a6b0386b192c0e2efa73038f798230aa6070c013181c2ec486070c433e81c5b84ba071fe13681c30449a070cbb3a81d980caa0771033281c382c8a0709eb3c81c7f6cb2070bc33481c257492070c752ef65c40e1a1a510386b59840e3fd64103ab8c9f80e3f5a0d94af01d180cdc07) (ReplayFast.packedGroup 6 0x5bf386859afce16164bf38f859cfce2eda53f385ee98fce1c5643f38fd59f7ce3dd65df38f8d9b7ce3e964df38ff59d7ce121655f384cd997ce145645f386a59e7ce770259f386669a7ce510249f386749c7cec80251f38566987ce145a41f387169fbcedc665ef3b5599bbce7b464ef3a2299dbce14ea56f385f899bce161246f3a0799ebce1d1a5af384c69abce2d3a4af386ce9cbce2e8652f38fa198bce3e0e42f384339f3ce1aee5cf38f9b9b3ce1c1e4cf3867f9d3ce157254f3ac79993ce11c644f385899e3ce681a70f2ac79c2004d1e71f632479c2a4ce2f170f386d8943ce162660f38fc989d1281e709373fb9c2004bee7090d37b9d59cc9ee776733bb9c2314aee70cc533b9c7dec8ee71fc73db9c273cb6e70b6f35b9c37bc96e70e0139b9c3404a6e70bb731b9c207c86e70baf3eb9c7bdcbae7086536b9c2ae49ae70bd33ab9c5f4caae7083332b9c358c8ae708e33cb9c7b8cb2e7091334b9c7bcc92e72c0138b9c7b4ca2e71e9330b9cad9482e721593f39c5de4bce71fa93739cc2249ce70d1906c25d9ced1666872ab39c2004cce70db12339c2434f4e708492d39c3124d4e70a492539c2aece4e70a472939c305cc4e717972139c7b9cf8e717a92e39c224cd8e70c932639c358ce8e717632a39c244cc8e717932239c35c4f0e70d112c39c5de43dd168738400921ce1b627073add9941ce13c2607386f0901ce108e7fb3843d97ece2f766fb3855c93ece7bca77b3847195ece2fc667b3852991ece61d27bb3844282262b7670db135d9c210c97670bff39d9c7ffca76776b331d9c21e487670c793ed9c39e4bb670dc736d9c290c9b670db73ad9c32e4ab670af732d9c36bc8b6731153cd9d99d4b36708e334d9c224c93671f9338d9c294ca367097330d9c358c836717193f59c3174bd6709633759c26cc9d672cf504f45dace114e56b3856f99ace107e46b3855c9eace18ee5ab3a2fa85fdad5670c012559c2ec4e5670b052959d7fd4c56708192159c7fa4f9671f112e59c2fc4d9670b852659c2d04e9670af52a59c7e44c9670c0d2259c2a24f1670be52c59c3684132968b38400922ce121a70b38421942ce1b1a60b3859e902ce2e7a7f3386a197cce16866f3386c393cce1ace773384ff95cce161e6733855c91cce16067b339f9396cce3ee66b33847992cce19e67333857994cce1ac663338bb190cce11c67d338571974ce12c66d338489934ce2f2675338739954ce2fc665338f69914ce2d2679338434964ce3f5269338694924ce165271338f67944ce3e026133af3a904ce2d927e338bbb978ceceea0c4eb719d1f4c9c670b611d205d8ce1a1a56338be1998ce12ba4633863a9e8cecdc65a33af699a8ce2eda4a33b4899c8cec8025233ae29988cebbc6423386069f0ce3e365c33844d9b0ce18164c3387059d0ce105654338b4d990ce1256443384f59e0ce1276583386749a0ce199a483394409c0ce145a50338716980ce42e24033a6529ff4e122a5fd3a6ce9bf4e12f24fd385089df4e7b4657d3bde999f4e126e47d38bb08b37af7a708012de9c2434d7a775d325e9dab4ce7a7084929e9c3124c7a70a4921e9c2b9cfba71ee72ee9c7ba4dba717a926e9cbfe42f2575d384869574e108665d38b4e9174e1b3a79d386bb9674e3e6e69d3867f9274e109e71d385f49474e119261d3855c9074e2f267ed397fc821a2bda70d0d3769d59d49da756633b69c256cada7759d3369c302c8da70a953d69c5a6cb5a75aa506665ab4e1b624ad386869cb4e2eda52d3b48998b4ec80242d3ae299f34ebbc65cd386069b34e3e364cd3844d9d34e181654d387059934e105644d38b4d9e34e125658d3849d9a34e19d248d386669c34e510250d387169834e42e240d3a6529fd4e9b3a5f5384bc9bd4e7b464f53b7299dd4ec6a65753a8a999d4e10e2475386389ed4e1c4e5b5384739ad4e168e4b538fa39cd4e2d8e5353855c91d8ac6a7080121a9c2434faa708c52ea9c3314daa71fd726a9c2edceaa7081f2aa9c2ebccaa70a8f22a9c2194f2a708c92ca9c2ae4d2a7083324a9c21a4e2a71ee30f495454e1b626153ac299054e14e27e5387389794e9dc616fab729c24349ca708433b29c2cf4aca7173d3329c7cf48ca709ff3d29c32dcb4a70c4f3529c5ddc94a70ab93929c2324a4a709593129c2c0c84a71f533e29c5d8c11e55c539dc09b14e1aca4c538b4d9d14e181654538f759914e3e364453840a9e14e152a0c0cac29c2ec4d0a70b052429c3434e0a70a512829d778cc0a77ee32029c3034ff271f1b2fc9c226cdf270c0b27c9c382cef27082b2bc9c5a6ccf270e8b23c9c24acf72709eb2dc9c24ecd7270ce925c9c3334e727288129c9c2b34c7270a2d21c9c38b4fb2721712ec9d3294db27091526c9d3674eb2709792ac9c27e4cb270a1122c9c3244f3270bf12cc9c5d04d3270b0924c9d0a4ce327419328c9c2cdcc32748931d205064eed267e93a44997a4e3f6e6e9386fb93a4e64a6169ebb49c2ffcad271fff3349c39dc8d2717bf3d49c5e3cb52708c93549c2ae4952731153949c238ca5271f933149c25cc7969429386d89f24e10865c93873c9b24e17ae4c9386db9d24e1972549386d79924e191e449384649e24e622a58938f749a24e11c61f92a449d584ce12740932849c5ce4c1270ab905275024e17fe7f138fff97c4eba266f138f8793c4e11ee7713ac9a95c4ea76a671395b291c4e11267b13864996c4e15266b1386b192c4e2ec67313847194c4e12c663138bc990c4e1ce67d13862e9b5d2ba2775133689c33dc9a2747630f5b5d44ec5ea551384db9944ea81a45138fd49e44e2e52591385948f55ad2270d0d2489c312ce2270e4b2889c302cc2270d0b2089c7bacfc27099b2f09c3334dc270a2d2709cb7c4ec270a95040a5584e1762661385829184e1a1a7a1385289684ec8026a13aef19284e181a72138f8d9484e1136621386059084e1c167c138ba59704e10566c138b4d9304e1d16741384959504e13d66413849d9104e19d2781386669604e5102)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51eba7ac9cbaac3d7080120f5c36c4fdd766eb2f75d39acddd70b012775c29c4edd70e712b75c361cd4d566eb840091bae1b627aeb8b8096bae10e26aeb863892bae1ace4a6ab975d99aca5d709df3175c7fec85d708a73e75de8acb9d774eb3675c2cdc99d70bd734755d3ae9cd654eb8b9a93daac9d766032275d39acf1d74d232c75c7f5c81d568eb8537923aebed670ebb301943ae9cd660eba691903ae196e7f6bbc11830dabed7173537b5c24dc9ed70b053bb5c3434aed70c4333b5c97848ed7089d3db5da394b6d70e3d35b5d018496d76ff539b5c8664a6d72be931b5c5e1486d709b93eb5c256cbad70d5b36b5dca949ad73eb13ab5c302caad70e0b32b5df5a48ad70ceb3cb5c5a6cb2d70adb34b5c27ac92d70ccd38b5c280ca2d70a5d30b5c209482d717653f35d3004bcd70c753735d156417854e6bb3019d9aef806566bae118a202ccd70da92335c29bcf4d708a72d35c7fece4d56a6bb6d185bea94d76da307135c9aeb656526b8bb6989ae1c7a426ba0309f1aedfea5c6b84ad9b1ae1ab64c6b8bad9d1ae1816546b8705991ae1616446b84059e1ae1896586b8ba59a1ae1056486b8bf59c1ae2d36506b8bed981ae1696406b86659feae12565fab84f59beae12764fab854d9deaecf5657ab84ef9e8aacf570d0d23d5c33a4f75775ab2dd5d16acd7570d5d25d5d742ce7576ab329d5c37d4c757730b21d5c3334fb5708a52ed5db8d4db571e9526d5c2f94183175abb301956ae19fe65ab84f687c7a8b570ba53cd5c5cd4b3570adf34d5c277c93570d0d38d5c3624a3570cb930d5df85483570ccd3f55c2b34bd570a5d3755c20949d5717df3b55c3004ad577cab3355c37d48d5751153d55c2d04b55717413555d8aac95570daf3955c2cbca5573c77196c58aae107e42abb72690452f9570bb12e55c2434d9570c432655c3034e95709152a55c2bd4c9570cf52255c2844f1570bf12c55c2f0cd1573c052455c2824e1570b232855c21f4c1570d632055c26ccfe5732d92f95c2e34de570daf2795c293cee5708f72b95c7c3cce5709ad2395d91d4f65708c905d456cae13be6b2bbd15928aa965708013995c36c4a6570bff3195c5ffc86571fff3e95db68cba571fb73695c5a7c9a5731153a95c8854aa5708e33295cad948a5717e33c95c7b4cb25717333495c27cc92570c553895c8564a2570d513095c254482570d113f15c2444bc570d713715c5a449c5717093b15c7c04ac570d853315c258c8c5716e9229a5e8ae116a5a2bb3019a8aee64621b4a515d032ce4570adf2915d3f2cc4570ba52115d50acf8570cb92e15c24bcd85717df2615c31dce85759a5041f550ae1aba642b851e910aedb6a782b84ad960ae1ab6682bbace920ae1816702b8705940ae2fea602b8625900ae16967fcb866597f2e12566fcb849d9742a9f9766033be5c32e4af977bcb33e5c35748f975b23221e5ef2e10025bcb86d89af2e121a4bcb84219cf2e17fe53cbab6598f2e10f243cb863c9f72e1cf25dcb8b579b72e3f624dcb84a19d72e1b6e55cb857b9972eccea45cbb7259e72eb1e659cb84499a72e161a49cb85649c72e11c651cb86b19872e3f2641cb8bb99fb2e12c65ecb8f749bb2e15ba4ecb84889db2e418e6374ab65c2004cd97090d2365c210cf597404b2d65c2cf4d597173d2565c7c34e5970a8d2965c27fcc5970b0f2165c5ddcf9970b032e65cfc9cd99758f32665c7dcce99708e32a65c358cc99717e32265c2c4cf1971f932c65c294cd1971ed32465c25cce19717732865c258cc1975e752d9a5032e160a7f4b868697d2e18866f4b863a93d2e1bea774b8ffa95d2eec16674b858491d2ecd167b4b856f96d2edf166b4bb30192d2ef07a734bb79194d2e1bca634bbf9190d2e19d27d4b851e9752e18166d4b86ad9352e2eb6754b86259552e2fb6654b87059152e1616794b85e19652e1256694b86359252e120a714b99a49452e2f5a614b9b9a9052e159a7e4bb4599792e19726e4b86d89392e1086764b85ff9592e3ffe664ba0259192e10f27a4b863c9692e1cf26a4b8bd89292e1486724b86db9492e15ee624bac799092eccea7c4b84719712e11266c4b8fc99312e14a6744b84b99512e1ac6644b862e9112e12c6784b84d99612e17d2684b84f49212e1222704b967a9412e5802604b8f4882c6280976da33fc5c37dcbf175f250b4f5be2e174a4f8b8b9a9de2e9316578b871e99e2e1b12478b865c9ee2e12b65b8b86ad9ae2ead164b8b86059ce2e1c16538bb10a98e2e1896438b84159f62e2d365d8b84959b62e19d24d8b86869d62e1b12558b865c9962ead16458b86669e62e159a598bb4599a62e125e4e8aa4c5cee04e3170e6528c5c5a6cc3171e9b20c5c302cfd170e0b2f45dfc8cdd171feb0f4a53a2e107e768bb72697592ad17081d3f0a59a2e1802468b85829ea2e1a1a5a8b86219aa2e14a24a8b86ae9ca2e147a528b84ad98a2e1ab6428b85ad9f22e2eb65c8b86059b22e1c164c8b86859d22e1616548b84059922e1896448b8ba59e22e1056588b8bf59a22e2d36488b8bed9c22e1256508b86459822e3ed6408b854d9fc2e19d25f0b85e19bc2ed5664f0b84829dc2e6692570bbe8599c2ec5ca470bb9859ec2e199a5b0ba1229ac2e13824b0b94d883382e6170c012985c3434c61708292185c7cb4e2297d0b9ed883432ba170bb13685c2c149a170d0d3a85c310caa17759d3285c2bd48a170cf53c85c2fc4b2170bc33485d7fd4921716f93885c2244a2170b233085c5cb4821735b13d8a5f82e89e60db0af05d63ccdc1708052705c36447d65760b85d89582e14ea660b86fa9182ed33a7a0b85f89682e55e26a0b91389282e3d2a720bb4009482e1cca783cb105c310c8417175d3e05c2774b8171edd3605d602c981754633a05c2f0ca817095d3205c31d488175ed33c05d218c4369580b86d89a02e1762480b84869c02e1a1a500b84219802e1886400bbb199ffce17865ff38bed9bfce3fb64ff3841d9dfce187657f3851d99fcefad247f386059efce1c16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbabbbdc5b9caef709e733bddf06c17cd477baaed9edeec43648baadbdc7fdcd6f77c1b053b52dee121a737b84b194dee3ec6637b8b7190dee1ac67d7b8471975ee3dc66d7b8449935ee3ee6757b84f9955ee3f66657b8fd4915ee42b2797b8b81965ee3e06697b86d6925eee64a0b8cb8bdc38dca2f7087730bddf06c17ed417b84869f9ee10aa5e7b92e69b9ee651a4e7b9b279d9ee14ca567b85c6999eed6ea467b85e69e9ee12c65a7bbb4687d8ad4f70ca7253dcd654e4f70b55293dc377cc4f70e6f213dc34bcf8f7080729ee571ee4086175ab63dd7eec98f74f753a3dc2004a8f70d89323dd0c6c88f7771b3c3dd4eecb0f71eb1343dc26c490f70d63383dc28c4a0f70931303dc2f4c80f71f733fdddd26c3e015fbb84b19beee3ec64fbb8b719deee1ac657bb847199eee3dc647bb8fb99eeee13e65bbb8fd99aeee42b2423aa5ddc2484e77708c10f8054eee3d6263bb84d890eee14627dbb84989026abb770c0f29ee5b6ee1a2a55daa6ddc2ec4eb771edb2addc376ccb770c0b22ddc342cf3770c4b2cddc326cd3770a0d24ddc3834e3770af515dc546ee160a61bb86cc906ee1aba7ebba6ce9aaeabd770d0d375dc7e0c9d7758a53b5dcd53cad772345335dca62c752946bb864f9eaeede4a169ead5dc31d442e16abb9aa7828f295770e2b395dc24aca5770c0b315dc382c85770c4b3e5dc5f6cb977089b19805b2ee3f764cbbbe0d831eae9770c012a5dc3434c97716c5225dc7b14f17709c52c5dc2becd1775b3b0637522ee2e8e70bb855b942ee106e60bb8beb902ee17767f3b859b94db2be771775379dc28349e772d893b9dcba24ae770dfd166a59cee10aa473b99469ecee4b9a74d8ad9dc310cd6772fc5259dc7c6ce677089b299dc302cc6770e0b219dc5facfa7717db2e9dc27acda777a3b269dcd53c6c41753b8582954ee17fe653b8fff914eecc76793b854e964ee155e693b8b5f924ee16fe713b8fbf944ee173e613b8731904ee16aa7e3b8582978eecbd66e3b86b0938ee3e6e763b85cc958ee113a69eab31dc35848c777c3b251d5e8ee12ba5a3b863a82052d47755db05fd528ee16c20e1eb91dc2b7ca4773ed9311dc337c84774ddb0b815f0ee87b65c3b8fff9b0ee3d3e4c3b85829d0ee40e2543b8731990eeb69a443b86ef9e0ee3fbe583b849b9a0ee160a483b85cc9c0ee1a5e503b8b6f927aac0774bdb0686500ee1a1a7fdb9dc092f6abfb70b1d37edc287419994fdb86869df6e188657db85ce99f6e2f3a0a3ca3edc2c14f7b70bff2dedc298cd7b70e630f7f52f6e11ca73db95c99a292a7b71f6b31edc2d14600943db85ff9f76e3ffe5ddb8baa9b76e12aa179ea6edc2434ebb747c31c405576e160a65dbaa0d9176e153279db85cc9676e1b3269dba56d9276e116a71db8f4b9476e114e61db85379fb6a83b70a3b05e15fb6e46ae5edb849b9bb6e15be4edb8ffd9db6e125e56db8bfb99b6e13be46db865c9eb6e18ee5adb8bef9ab6ef836083ea56ddfface5b709df3e6d54b6eb1e662dbaf0590b6e11c67e0abe6dc7a5cb9b70db1366dc210c99b7495b3a6dc21e4a9b70c79326dc39e489b70d7b3c6dc371cb1b709cf346dc5abc91b70a43386dc2f5ca1b71fcf306dc36dc81b70af73fadc32e4beb77a1937adc36249eb71eb13baddcd6caeb738b933adcc7d48eb73bf93dadc36bcb6b70cc935adc7cd496b73c7705975cd6e1002535bac7998d6eccea435b84719f56e11265d5b8fc99b56e14a64d5b84b99d56e1ac6555b91c09956e12c6455b84889e56e3e02595b8f489a56e12420b18a4adc5f7ce2b7080128adc36c4c2b77a5b20adc5c04fcb717512f2dc2d1cdcb70e27272dc7d1cecb70cc72b2dc3624ccb70cb9232dc899c13617a5b856f9696ec4b6505ab52ddf06c94b77c9b392ddde6ca4b74a1b048f5896e1002425b85809f16e1b765c5b8b7d9b16e2f764c5b843d9d16e1b12545b865c9916e61d2445b86f19e16e2fc6585b86b19a16e11c6485b84d99c16e15264134a82dc3624c0b70c77202dc5fdcff370a6f2fcdc24dcdf370cb927cdc387cef3759352bcdc899ccf371eb123cdc26c4f737559b2dcdcc7d4d7370ced25cdc26cce7370db329cdc2eccc7371fb321cdc8954fb370d632ecdc5d8cdb3708e326cdc7b8ceb370cc9375a5566e1002659b84869166e3ffe799bac799666eccea699b84719266e1126719b86499466e3d26619b8bf19066e3f267e9b852997a6e3da66e9b84b993a6e2ee6769b86b195a6e2ec6669b8f7191a6e12c67a9b86e996a6e10666a9bb14d92a6e161a729baf3a94a6e3f8a5862b14ddacd4853756a3204d5f26e1c3e5c9ba88d824dad9371eb1264dd80341361749b84009526e1b62649b86609126e13a2789b84329626e1ae2689b856a9226e2e26709b8b819426e3dc6609b86f988562813708013f8dc36c4be370963378dc244c9e3774750f805dc6e121a571b840999c6e1c26471b91ba9ec6e1ac65b1b8f719ac6e18c64b1b84d99cc6e3de6531b8b7998c6e8f860b8ca18dc2434fa370b0d2e8dc5c94da3708fd268dd246cea3708652a8dca44cca370e13228dc8dd4f2371ee32c8dc318cd23716f30b815246e17a6711bba8a87f4aa2370801308dc36c482370cb93f0dd64d4bc372267370dc7ac49c3709b13b0dc28c4ac370931330dd80348c370d713d0dcc7d4b43709d1350dcdd54cce94a1b8f9a85a7ae4370d37290dc7cd42d6d621b8bfb9086e18ee7c1b910a9706e64a66c1b95b29605298370ab93a0dc27b49149541bb1059906ee3d6441bb6f59e06e846a581bbe1a9a06ea702481baef59c06ebfd6501bb3759806e8fa6401b859b993aaffd70b61166f57fae18866febbef593faef4c277eb9dc095fae2d3667eb84cd91fae18167beb868596fae12b66beb872592fae107673eb851e94faec80263eb84ae90fae7f82498abef5c3584168d5deb86b082b9adbd745eb26f5d97acebd761eb2af5c2d842e2d65eb85b087c7a8bd7089d3cf5c7a5cb3d708a734f5c277c93d71ffb3d305c7ae3d2e) (ReplayFast.packedGroup 6 0x56673b33c2664126d5667b63d9d01acccf1fdf2333c377cf4cf0ca72d33c3624d4cf09372533c2664e4cf4b7b2933d3e9cc4cf0d632133c26ccf8cf1ef32e33c387cd8cf08072633c34bce8cf50672a33c5b7cc8cf70cd2233d5c94f0cf0e6f2c33dc19cd0cf5fa72433cfde4eef570679dc090b1aa0cf17353033de29c80cf723b3fd3ce384a7755fa7ab929be9e132e3b80a7d3c2004ef4f08132bd3c224ccf4f1eb123d3c26c4f74f08692dd3d2eec3f516ba78bb692e9e3fbe73a7858294e9ef34e63a786d490e9e17327da786ef9769e2dbe6da786979369ea8a275a787379569e100e65a786539169e132e51ecbcd3c2c14b34f66a734d3cd2e4934f76a738d3c24dca34f099930d3c27b4834f1efb3f53c249cbd4f082f3753d6c949d4f0b45260d5da9e113e56a784f6822dacd4f0ddf2353c5b7cf54f0d2f2d53c24dcd54f0b052553c2664e54f32d92953c26ccc54f0bb32153c358cf94f08e32e53c204cd94f0b132653cad94e94f6c9b2a53de29cc94f7ec92253c3664c43578a78b9a8337ab14f0d153453c201c914f35953853de09ca14f0ca73053c39bc814f09973f93cb9f4be4f20713793c2ec49e4f0b053b93c310cae4f0e633393db09c8e4f09b53d93c36d4b64f17b53593c370c964f1ebf3993c2efca64f0af13193dd89c864f54153e93d649cba4f09773693de49c9a4f17373a93c2e64aa4f089d3293de0d48a4f6c352e135e49ef8360c0eac93c2c14d24f0d992493c3574e24f5de52893cee04c24f169b2093c302cfc4f1eeb2f13c7c6cdc4f08152713c359410197627858f9589ed44e6627ba139189e2d327a2784cc9689ebb761736b513c2c14944f176d3913cd2e4a44f0b993113cdac4844f78353e13c7b74b84f0d451a275b09e1a5e4c278fef9509ae84f6c7b34035509ee04e642786ef9576a884f169904875e09e17fe58278bff9a09e14aa4827872a829fae04f0b052813d411cc04f51472013dbf1cff8f2e7d2fe3c398c40e16fc7973e93f1e948e77c7ab9295f1ed78e2070b3e3d5a1c8f8f0d0b3de3c392c97415bc7afed83432d78f0c4325e3d4db4e78f0da929e3c2664c78f72c721e3d3b1cfb8f7ec92ee3d3c94db8f176d26e3d271ceb8f64012ae3d131ccb8f0c4b22e3c330cf38f09dd2ce3d2f74d38f0c0b26515271e1a1a71c797e29471e3e3661c786059071eb28e7ec7ac7d97b1e1aba6ec7871695d1a9d8f0b053b63c2d14ad8f0d993363d6b1c8d8f176d3d63cee048a8d5ac7a5639ab1e174a4c2aa563d306c8a8d72c7857a94b1e19ea62c7be6390b1e7ef2621abe63c5db4b98f3b813663d2dec998f45473a63d131ca98f67473263dd1ecc80d44c785829e31e1a1a58c786219a31e1c8a48c7b2009c31e189650c786a59831e181640c78f859fd1e1c765f47851d9bd1e17864f4784ae9dd1eb5765747978c828f2ce8f0bb123a3c2c14f68f0c432da3d2aecd68f2fc525a3cc1e4e68f0df729a3c7c6cc68f0bc321a3df06cfa8f0c0b2ea3c7edcda8f0c4b26a3c20acea8f1ef92aa3c2fc4ca8f0ce9231a5151e160a794786cc9651eb6f66947b63d9251e3f6e7147be0d837daa28f0b0530a3c2ffc828f17ff3f23c5dfcbc8f0c7f3723c398c9c8f4a473b23d3f6cac8f0a993323c2e648c8f0d993d23c243cb48f08b73523df06c16ed4a4785d89c91e12b652478bad9891ec88e424786059f11e16165c47857a9b11e18964c47854d9d11e17e25447b2008c6e2c88f095b2223c5d6cf08f0c0b2c23c2c2cd08f0c4b2423c2a6ce08f640105065411e19aa6047b3c39011e2d327f8784cc97e1e1bbe6f8785ff93e1e1a1e77878bff95e1e9d0e0a0eb3c3dee1c8f0f1775173e5ee1e160a5b8786869ae1e18864b8785ff9ce1e2ffe5387a0c398e1e2f3a43878fce9f61e2efe5d87863f9b61e1cc64d87a8c39d61e2eda5587b8c39961e3e4a45878f4a9e61e2fd6598791389a61e1816498785c48f712e30f7407044f5461e68f26187bf52971ea830f7a873f43c36a4bd0f20713743cb9f49d0f0b053b43c398ca6d95687848599a1e3ed646879f58980eaf50f20712d43db41cd50f7f072543c5db4e50f2e7d2943c2c14c50f0d0d2143c398cf90f536d2e43dc334d90f57252643c3334e90f3b812a43c5a94c90f1edd2243c5eb4f10f70872c43c2d14d10f0a3d2443c35749655708790029421e1a166087850d9021e1a363654bf83c2c14be0f0d0d3783c310c9e0f2e7d3b83c398cae0f70cd3383d5c948e0f7ec93d83c3334b60f0b453583c7e14960f1edd3983cbf14a60f1fdd3183c7c6c860f095d3e83c302cba0f55ad1f445b41e160a4d0786869d41e2f1a5507852e9941ec20e45078bb69e41e5cfa590787319a41ea6da4907bf649c41e13da510785a29581ac20f0b052083cb9f4fc0f0e632f03d4db4dc0f70cd2703da81cec0f60fb3f645581e400a6607a35d9181e1a167a078f929681e3ed6222eb503c2c14940f091d3903dd01ca40f0df73103cc94c840f1fb73e03c3664b80f0a3d3603c277495f54c07b31d8b9f2e80f417b2a03c81c4c80f0b052203d601cf00f0e63173e5601e5cfa68078b6f9201e3fbe7007b53d9401e194e60079aca9001e16aa7ffb86ef97fee126e6ffb869793feeaff677fbb1fd8217aaff70b0533fdd4fec8ff70b453dfdc3664b7f774bb35fdc5edc97f709f739fdc3624d4b553fba1ae96c92c7f760fb21fddb7ecb6497dfb8f75977ee7cb260ccb6fdc2c149bf70d0d3afdc310cabf7782332fdc27748bf71edd3cfddebecb3f70a0734fdc2e5c93f75b7b38fdcdcd4a3f755db30fdc38b483f770cd3f7dd63ecbdf70c0b377dc7c6c9df70e3b3b7dcbf14adf70e45337dd90048df75abb179c5ebee2eea5afbb10d9abee132e4afb86869cbee188652fb9b9a98bee1c5a42fb84039f3eeabb65cfbb8669b3eeb1f64cfb86059d3ee3e3654fb97e2993ee101a44fbb2009e3ee18ea2f38ac7dc312cd1f7082b247dd9004e1f70ce9287dd2aeca37560fb8582903ee1b327f7bb8bd97deeeef66f7ba3bd93deed976))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7077b1db941de3d3a607784ce901de1b3a7fb7864397ede14ce6fb7855793ede3dde77b78b5f95ede1c8667b786c491edee19a7bb7ab9296ede436a6bb7870792ede7c9673b7b88b94edef06e0d5eb1dbc2004876f0c013edbc36c4bb6f0bb136dbc7ffc9b6f70d73adbde2dcab6f084132dbc29048b6f09f13cdbc5e1cb36f0d8934dbc32e4936f5eb738dbc5feca36f328d30dbc9734836f08553f5bd1ad4fdad5eb785829bade1a2a4eb7a15b9dade436a56b78b4d99ade133646b786059eade1a165ab78f8d9aade10764ab7ab1b9cade168a52b7b6d198ade13ba6ba2a15bc2c14f96f5b252e5bc2d14d96f0a45265bc2514e96f5f3b2a5bcade4c96f0c7b225bd446c140d78b7a6eb962dea16e68b78bb3922de135e70b78bf79b0daa16f0d2f305bc3004816f0bb13f9bc2c14be6f6fd7379bdb0dc9e6f16d13b9bc7b44ae6f0b81339bc36248e6f0cb93d9bd68dcb66f176d359bc7fb4966f21b5399bc5a6ca66f1e9b319bc266c866f0c0b3e9bc382cba6f0d0b369bc7c6c9a6f1ecb3a9bc5aacaa6f083b329bd58dc8a6f08453c9bc3514b26f0ac7349bc7aa4926f7a19389bc2f64a26f09b1309bc7ac4826f09c73f1bc34a4bc6f0c31371bc38c49c6f1fa93b1bcdc94813556378621998de1c1a463785069e8de18ea3fc0ad1bc2c14d46f5b25251bc2d14e46f0945291bc3664c46f5f3b211bc2b1cf86f08c72e1bd446c2d4d6c378582930de912e7437b866950deae4a643790da910deb64a783785a2960de3f0a683784a2920de400a703797e2940de9b7660378685900de3e367fd7860597f5e2fb65ebab7ebc30049faf0b053bebc3434afaf0c4333ebc5b148faf1ec53debc2714b7af0a2735ebd6cec97af7dfb39ebc2d14a7af640131ebde8ec87af0d4b3eebc9884bbaf1f0b36ebc277483b54dd7aaeb9d75e1cde4ad6aaebc2004cbaf0db122ebc7ffcf3af09af2cebc38bcd3af3faf24ebc3624e3af0cb928ebcca34c3af25cd20ebc2154fdaf3fd52f6bcc7d4ddaf6909276bc26c4edaf0a652b6bc238ccdaf0cc1236bc278cf5af17e32d6bc3544d5af1ff1058852b5e2fbe72d7a16b94b5e436a62d7865395c9285af0b053e6bd6c94b9af0d99366bc362499af0cb93a6bd135ca9af0877326bdde6c17ed44d792e69e35e7f5e58d7842a9a35ed21248d79d8b87adae1af0bb1286bc3434c1af0c43206bc26d4feaf0db52fabc5ed4deaf0d0727abc23bceeaf0dbf2babc7dc4ceaf0af123abd805cf6af1f1b2dabc226cd6af0a9b25abc302ce6af0e0b29abc2c2cc6af098b21abc5facfaaf169b2eabc3a2cdaaf09eb26abc5d6ceaaf21b52aabcfde4caaf097722abda55cf2af0ccd2cabd9054b869695785289255e14ba7157840a9455e1c2a615785128324282af0a353f2bc5b7cbcaf0801372bc36c49caf48973b2bd615cacaf1701332bc2d448caf17513d2bc32ecb4af0bc7352bc209c94af0867392bc359ca4af08e7312bc2d1c84af78173e2bc22d4b8af1f35362bc389c98af0aa73a2bc3624a8af0cb9322bc215488af09253c2bcc25c1361585784ef9a15e100e485787379c15e912e5057a1cb9815e2d6e4057865b9fe5e2e8e5f9786dd9be5e2fae4f978feb9de5e17ae5797b90d99e5e116a4797ad0b9ee5e186e5b97871b9ae5e1b124b97842a9ce5e124a539795b398e5e8eea1ed6a1cbc329cfb2f08012ecbd225cdb2f669726cbc2c04eb2f0b7b2acbc361ccb2f084722cbc3624f32f30e92ccbda8ecd32f08b524cbc7cd4e32f0de328cbc5f8cc32f16fb20cbc301cfd2f0d632f4bc238cdd2f0855274bc2494ed2f09b32b4bc5f4c47a56697b94b91a5ed52e7a97845a96a5e912e083eb54bd225c952f64970b4f5ca5e125e5297853798a5e912e4297aa4b9f25ed12e5c978f9a9b25e2fbe4c97a24b9d25e19da3e66aa4bc34bcb42d6497845a8387a892f48973c4bc9d9cb12f364f042f5a25ece7608dea44bc380ce12f0adf284bc7a5c922d609785829025e168a7f1785cc97c5e400a6f17857393c5e1a1677178bb095c5e121667178fb591c5e80761716bd8bd0184b62f6ff5358bc24f4962f0e3d398bca0f4a62f224f318bc5d74862f60493e8bcd53cba2f1717368bc2a5c9a2f08553a8bc5e44aa2f7917328bc7c648a2f674d15b25e45e1c7a591786f39a45e2eba28cca48bc277c8c2d7117a0309445edfea6117849e9045e1c7a7e17941e9785e449e6e17b0249385e6a9e76178f8f9585e1abe661786c48f92a8c2f17df3d0bc24bcd42d5a17851a9b6ead42f0a6f250bc229cb02d7217ab929485ee19a621794409085e80c27c17849e9705e7ef26c17941e9305e449e7417842e9505e14ba641786569105edc6a5834bc0bd576c2e4d5817a6039a05ea02e4817851a9c05e2d7240e6a80bc5ae4dfcd601785d89005e18867fe784da97f9e1b6a080cb7f3d039c9fcf51e73bf3c81c4afcf2e7d33f3c2c148fcf0e633df3c377cb7cf16df35f3c329c97cf099739f3c201ca7cf0d2f31f3c39bc87cf35953ef3c2d54bbcf75e736f3c36a49bcf1fdf27435d79e917655e784cc9979e3fbe45e7859a9e79e1c3e59e785829a79e9e4a49e786cc9c79eb34a0c76a8f3c2c14c3cf0bff20f3c5ffcfdcf1fff2f73c5b84ddcf08bb2773c5aecedcf0b7b2b73c23eccdcf09fb2373c381cf5cf0b072d73c221cd5cf0e872573c2e1ce5cf0e632973c2d54c5cf57252173dc334f9cf50e72e73c36ecd9cf0d892673c2664e9cf30e92a73c5f8cc9cf08e32273c2cd4f1cf16fb2c73cee04d1cf3f792473c5eece1cf3de5043d5439ecece60e7859a85bea81cf1ffb3fb3d301cbecf58a737b3cb9f49ecf0b053bb3d7f1caecf5b67103859d9e87b64767ab929ed9eb78e67c6adb3cd654d6cf0b0525b3c2d54e6cf6ba729b3d799cc6cf0da921b3c2e64facf0ddf2eb3c7f7cdacf0ca726b3c5b7ceacf49672ab3c2274cacf0d2f22b3dfb24f2cf09972cb3c201cd2cf0e6f28f65259efbda71678f7d9459e105e61678f8b9059e2f5e7e67b2f69980abccf66673733c2e949ccf) (ReplayFast.packedGroup 6 0xb672dd7c239cd75f781725d7c22d4e75f1f3529d7c389cc75f0aa721d7c3624fb5f08552ed7c2494db5f0ab126d7c204ceb5f0a132ad7c358ccb5f0ae322d7c32ccf35f09b32cd7c7f4cd35f09d524d7d25d4e35f0c6528d7c5ab4171961af8400906be1b627eaf848697abe912e6eafa7ac93abe815e76af858095abe13c266af85f091abe2d767aaf847d96abe3e0e6aaf86c392abe170e72af842394abed47662af845a90abe3e6a7caf8b7d972be180e6caf86c4932be10aa74af8492952be61d264af86f1912be2fc678af942d962be1ac668af8471922be146670af8be9942be2e2a60af855683192815f772f3f97d6a5cbe5f1f1d3797c22d49e5f1fdf33015dcbe121a572f842199cbe17fe472fa44b9ecbe1d1a5b2f8ba19acbe3e864b2f84ab9ccbe3dde532f8fbf98cbe2e1a432f86469f4be19fe5d2fad0b9b4be116a4d2f8f9a9d4be1abe552f8f8f994be127e452f86c49e4be10aa592f99469a4be124a492fb4ac83192e25f0adf2897dd99cc25f0ddf3717504be160a7e2f85a2978bec33a6400b717c265c9c5f1fdf3b17cd654ac5f08013317c36c48c5f0d0d3d17d225cb45f0b553517d055c945f6ecf3917c5c04a45f0b513117c7d44845f08d13e17c32ecb85f0bc73617c209c985f09a73a17c219ca85f0d673217c239c885f0b473c17d5c94b05f70cd3417c86d4905f3f793817c7d1ca05f0cc73017d673c805f20053fe7c342cbf9f0cdb37e7c376c9f9f69cf3be7c5e0caf9f1f8333e7c35f48f9f58a53de7c8d14b79f1fbd35e7cc234979f0ccd39e7c7b1ca79f0cad31e7c5fe4879f09393ee7c34a4bb9f09d936e7c234c9b9f0cd33ae7c358cab9f176332e7c224c8b9f47b53ce7c36cccc6959cfa55282c12d39f0b0524e7c3434e39f094528e7c2ee4c39f224f20e7c9d4cfd9f283d2f67c5e348fe16ecf858293b3e1a1a76cf862195b3e912e66cfbaa791b3e3e8a7acf8fbd96b3e19f66acf861392b3e139e72cf85e794b3e2ede62cf857790b3e1bde7ccf840f9733e3fae6ccfab929333ee19a74cfae079533e436a64cf84379133efd9278cf9fbc9633e168a68cf84a29233e176e70cf8f7b9433e400a60cf8bc89033e1a167f4f86ed97d3e2f066f4f8fc193d3e1afa774fac5295d3e468a674f852c91d3e3f7a7b4f984696d3e199a6b4f84a792d3e2dfa734f8bfc94d3e1272634f869490d3e17867d4f91329753e60f26d4f84719353e16127ae8baa7c24dcaa9f5a9732a7c2c148a9f730f3ca7d393cb29f08fb34a7c2bec929f0a2738a7c5f3ca29f08ef30a7c7bbc829f17af3f27c5c74bc9f68493727d4f6cfd914e4f84009d93e1b62564f84869993e17fe464fa44b9e93e8f1e5a4f8b709a93e13c24a4f86f09c93e1176524f85bd9893e1c0e424f8f839f13e1b0e5c4f86c49b13e61d24c4f8b7d9d13ee19a544f86f19913e2fc6444f865c9e13e2e3a584f9fbc9a13e1ac6484f84719c13e2f76504f84299813e1366404f85499fe3e18e65f8f843d9be3e562a4f8faa119de3e1bda578f855699e3e2e521f18a3c7c2434f71f08432dc7c2ffcd71f17ff25c7c7ffce71f489729c7d4a3cc71f169d21c7c7a74fb1f0d9d2ec7c7d0cdb1f0c8726c7c299ceb1f0aaf2ac7c5afccb1f170d22c7c3234f31f0d892cc7c7c7cd31f70cd24c7c32e4e31f171d28c7cfde4c31f0d7720c7c383cfd1f52db2f47c37b4dd1f08732747c31cced1f0d632b47c238ccd1f09632347c244cf51f08532d47c5f8cd51f17332547c8594e51f304b190254a3e1a5e628f8b6f90a3e194e7c8f84039723e160a6c8f86869323e1886748fa44b9523eae4a648fb8669123e436a788fbf649623e168a688f84a29223e400a708f86859423e3ed6608f86ed9023e3f067f0f8bc197c3eb14a6f0f91a293c3e3f7a770f866695c3e2dfa670f85e191c3e2fb67b0f860596c3e3e366b0f870692c3e552a0e1eb987c2e94a61f48f73187d75dc861f092f3e87c2c14ba1f090d3687c210c9a1f5a0f3a87c7a74aa1f099d3287c36748a1f0c873c87c299cb21f0aaf3487c7bbc921f16bf3887c390ca21f0d893087dc334821f57253f07c24d4bc1f21b53707c24fc9c1f0e0f3b07cf92cac1f71173307c357c8c1f0b453d07c2514be755a0f86979a83e1cde4a0f84039c83ebbee520fbe079883e8dee420f86df9a7daf81f176734fb5703e160a6c0fa44b9303ef01e740fb8669503eae4a640f90da9103ef06e7ec8bc07c2ec4b01f0d0d3407c310c901f09b53807c36d4a01f17b53007c7dc4801f0af13ffbd805cbfef1f1b37fbc226c9fef0a9b3bfbc302cafef0e0b33fbc2c2c8fef098b3dfbc5facb7ef169b35fbc3a2c97ef09eb39fbc5d6ca7ef21b531fbcfde487ef69573efbd905419995df786539b7de2dbe4df785829d7deae4a55f790da997defd9245f785a29e7de128a59f7af9d9a3dad3ef71f724fbc329c8ded71f7b00b947de1cbe61f78f8d907de15367ef7860597bde16166ef78b4d93bde2eb676f790da95bde7ef266f79fd7825da8def0b053d7bc3434b5ef4897357bdc33495ef5725397bc86d4a5ef7ec9317bc2d1485ef09453e7bc8014b9ef0d0b367bc376c99ef1f833a7bc5e0ca9ef58a5327bc8d1489ef1fbd3c7bc3334b1ef0dfd347bc24d419bd48f78b709c3de117650f785bd983de11f640f787039fdde3e0e5f7786c39bdde1b124f7798749dddee19a5777ab9299dde1bc647778bf19edde19725b7790da9adde1ac64b7784719cdde7ef2537784d998dde152643778bdd9f5de826a087aaebbc36c4daef0b0526bbc210ceaef48972abbde1dccaef1fb922bbc31e4f2ef0a792cbbc39e4d2ef177b24bbc5f1ce2ef0dcf28bbc5cbcc2ef08af20bbdc334fcef57252f3bdb0dcdcef21b5273bc28bcecef5b252b3bc2bdcccef0b45233bc2514f4ef17912d3bc8014d4ef0d0b253bc376ce4ef1f83293bc5e0cc4ef58a5213bc35f4f8ef23452e3bcc234d8ef0e4f263bc24e4e8ef0d292a3bc7b64c8ef0b19223bcbacc15a578778582961de121a68778421921de912e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5d9f90da9b67ec12e4d9face79d67e507a559f91279967e79f2459fbfc89e67e1a16599f866d9a73ad33f080124cfc2c14e33f090d28cfc2ffcc33f17ff20cfd225cfd3f6b1f2f4fc7e24dd3f0849274fc3124ed3f0a492b4fc3924cd3f0abb234fc7aecf53f0a472d4fc251cd53f0c17254fc285ce53f0d17294fc5e5cc53f0a57214fc2d5cf93f0cd72e4fc2d54d93f731f264fd5c94e93f70cd2a4fc86d4c93f3f79224fd673cf13f0de72c4fcf68cd13f2005244fdec5ce13f0d0b284fc2514c13f0b99204fc5e0cfe3f58a52f8fc2b9cde3f0d7d278fc8d14ee3f308d2b8fc7f9cce3f0939238fc5fe4f63f0ba92d8fc84a43db16b1f973e92c7ec63e2070b98fc7b6ca63f7ba106ed58c7e160a431fb8979f47e1b525d1f85cc9b47e485e4d1f85d89d47e3ffe551fa44b9947ea9de451fb70f9e47ec43e591f8b709a47e13e2491f86f89c47e1976511f86fd9847e190e411f85439f87e3f0e5e1fb7778311adc3f0bb1270fc7ffcec3f48972b0fc2d44cc3f16f1230fc7bc4f43f08bb2d0fc2c9cd43f0a67250fc399ce43f1f67290fdbbbc19cd621f8fff9087e912e7c1fb40f9707ea7de6c1f847d9307e104e741f8be79507e3f5e641f84779107e3dde781f8ff79607eddde0c1eb40fc2c14903f0d0d380fc310ca03f4897300fc5d34803f0a9d3ff7c2e74bfdf179d37f7c7b0c9fdf09c33bf7c221cafdf0c6733f7c5bbc8fdf0a4d3df7c2bfcb7df412f35f7c5ee497df1f1d39f7d109c585d53ef9aca98fbe1a5e43ef8fef9f7be160a5defa44b9b7be8bde4defa8f79d7be1c8e55ef84d3997bee3de08e6a2f7c2c14f3df48972cf7c5aecd3df0e0724f7c211ce3df17b9390b547be912e61efa777907be18ae7eef84ab97bbe15ae6eef8f8e951429ddf48973b77debbcaddf1f1d3377ca2048ddf1fbf2b925ebbe160a5aefa44b9abbef9de4aef8fdf9cbbec02e52ef8bdc98bbe193642ef968282a6af9df0b052e77d225cd9df65912677dc85ce9df17b9067f553be146a64ef9aca913be2dbe78ef85d8963be912e68efafb7923be13e270ef8643943be150e60ef8fc3903be188e7f6f845a98c8abedf0b0537b7c34349edf0c433bb7d225caedf5c6f33b7c2d348edf0a9d3db7c2e74b6df179d35b7c7e7496df088739b7c319ca6df0caf31b7c5bbc86df0abf3eb7c23fcbadf1f8d36b7c29349adf0aff3ab7d3f6caadf17b932b7c7c748adf08b53cb7c7cd4b2df095b34b7c356c92df0b5b38b7c227ca2df0d3f30b7c302c82df0e0b3f37c342cbcdf0d893737c25ac9cdf17eb3b37c39acacdf09eb3337c2f2c8cdf79153d37d9a34b4df0df53537c7a5494df0b5f3937c2154a4df09253137d109c84df2b673e37d1dd4121d5c6f86979b1be912e4c6fa4379d1be16a2546f845d991be14ce446f8fb39e1be19ce586f8f8e9a1be116a62e4a437c2004e0df0db12837c2434c0df48972037d86bcff5f17012fd7c5d44df5f1f5127d7c3344ef5f0e472bd7c209ccf5f086723d7c359cf75f) (ReplayFast.packedGroup 4 0x20efd225cfdbf6edf2f6fd1f6c5cf96edf973e93b7ea9be76dfb36f95b7e3d2e4b1eb36fd225c8dbf5cdf3d6fda37cb5bf52df356fdd4ec95bf0cd7396fc22d4abd552dfa44b98b7e11ce42df845a9f37e16c20e26ae6fc7ffcd9bf0b9f266fc349ce9bf0897331d5537e17fe64df85b39137e2eae78df8b7f9637eea76631eb46fd3d7c91bf17a1386fdfd7ca1bf665f306fc269c81bf1f973a9d5fd7e153a5f5f86339bd7e1cae663aa7afc2ffceebf475f2bafc395ccebf631f0bbf51d7e10027b5f858296d7e121a6b5f85ff92d7e912e735fa58f94d7e3f12635f862490d7e14927d5f855d9757e3d766d5f85239357e128e755f860b9557e142e655f868b9157e2f2e795f8fcb9657e16ae695f866b9257ed33e715f85aa9457eae4a615fb8669057ee63e7e5f90da9797e3f066e5f9fbc9397e128a765f9ed19597ef62e0de6b32fc2ffc8cbf6a5f3d2fc259cb4bf0b573a9d5a97e16aa4a5fbdcf9c97e90be525fb42f9897ec8be425fb62f9f17e98be5c5f85e39d4ead8bf0b513a9d5317eae4a745fb8669517ee63e445eb22fc209cea75445fa44b9e17ee0be585f84739d4ead0bf0cbb3a9d5217e1c8e753ab82fc2c14a0bf21b5302fd673c80bf20053fcfc342cbf3f090b37cfc7dac9f3f0cdb3bcfd00ecaf3f69cf33cfce4148f3f0b993ff55ee7e912e5b9f8fc49ae7e3d764b9f84a39ce7e142e539f868b98e7e19ae439fab929f67ee63e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| pos 87 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| pos 87 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| pos 87 ||| pos 106)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 84, 152, 174, 212] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| pos 42 ||| pos 76 ||| pos 87 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 212).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h84, h152, h174, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b42 b76 b87 b106
