import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866092675) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341569134595))) (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 37935634358277) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 108311895646339) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541129293829))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 110510650499207) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183188128672001376388))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))) (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))))) (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 1237015) (.fork (leaf 30238650327047) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 84122774184073)) (.fork (leaf 88520954929289) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (leaf 88520954912905) (.fork (leaf 101715094446217) (leaf 123318403422882320981606548))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 14698127515))) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 125906229502117))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104984289417))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 59926403915789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 34637770711055)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416605737) (leaf 35737416605713))) (.fork (leaf 35737416572945) (.fork (leaf 132504104607919) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 33538661720085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 135802505322675) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681115943860034904130)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (leaf 125908377247941) (.fork (leaf 136617030286623793684693124) (leaf 56630151012359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 98531217821735768226848834)) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 114912455614601)) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 128107132035209)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132458688525)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749))) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 130306960662733) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087))) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 52232104501263))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945487) (leaf 131405532717255))) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 53331750412305) (leaf 53331750395921))) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529)))))) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981))) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426915254295) (leaf 65427317907539)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804653084887)) (.fork (leaf 135804250415303) (.fork (leaf 118211661586583) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 66526963769429))) (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 53332690018385) (leaf 53332555800657)) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 65427854647335) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107185))) (.fork (leaf 132507191877809) (.fork (leaf 132507057856689) (leaf 132506789224625)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393817))) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))) (.fork (leaf 4358525) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424073)) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 116559507521576)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))))) (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 14698332214)) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 38119047188)) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 39058980934) (leaf 39327498320))) (.fork (leaf 5210681) (.fork (leaf 5292669) (leaf 5374599))))) (.fork (.fork (.fork (leaf 44162933309) (leaf 44834103871)) (.fork (leaf 5472915) (.fork (leaf 45639508545) (leaf 46444913219)))) (.fork (.fork (leaf 5751477) (.fork (leaf 47921488455) (leaf 5931723))) (.fork (leaf 5939787) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffc532a2c8c969f50a020739075781dcac7843ff8a65459142cf203f6c0fdc0e8f03a401d981d9c0eff03dc03e3c1f8e07e903f503eed0fa4da634c06a28e91ffed35444fb01258b425697214748ffe07ffb4d510cd85912658e0faf851da3ff80a9c053c2d1a227ec09f80f476cf503d591474d5ae026b16928265286da46db01c1ad0f428e90b6c8fff69aa219b02d188670433b219c419dc069006cd0361847085397063fa30ec187c47f642e02147809591c0a1474d5ae2c8c81358b45a90834e5d06ea87ff156b808581329436d236e91b6c0dbb06e501c080e0c06ea02b7168741e8ed9f9a6a90a3b47ffb4ca8a6a8d5ae2c8922c5c163459192cf82296a42bc28e914768fff69aa218f00cd855ae026a0297814ae0a5b25fb215380a780ffe29aa356b808581329436d236d80e0c056e2cf803d1d4e9e867418ab21a501a5c0d4b06c701b440bc9534eab5c5912458b96464119438336f590a3a47ff03ffda6a8866c24080f47acdc16774b3bc8e5f039e03a5acd6d6752ced43ab81eb60f76b35b59d12ce6a1cc40e9c077403c1592c861501da00f95655a1d16076407c583f5ec9654ca8ab5c59192cdf16710b2ac8eb603e0352b47bdd4ca8ab5c591903b481f79a95a3e9aa65455ae2c8c822b81d7cd4ad0eb9532a2ad7164640be40746076503bec0f6c0fd603ee352b43e84100511dc8a3a47ffb4ca8b23259564208821bc10ec087a024083a1c1d1c0e9703a0a1cf9092c5999021b57b3851d34d5113ec04d62cb514d51ab5c5912458b9646408585971073fa14f00ae0274f433a015100d280d2e06a5836380da2387642f20405d17ae54d30715238ad0e2c873646db01b701b7608ca070f01c301c9e381170f70a3a47ffb4ca8a6a8866c2c8922c6a472c28ed09a80a5f02940295c135c0e6b4216156b8b2248b172c8c94f401cfe8adf029e0ce01202e8c1e0d460e2a851d228ed1ffed32a29aa356b8b2325936439c01d601dcc0f6e07bb83d991ebed3bd426a01360135c04960787a3c9d13ec042c0994a81aca7a006da43d8a2b7c1b6c070662ad532a2ad716464b2588e5e039883a2c0e9407406a568e7bac8c964a51ded62b6b23259242c9123f2c23cd5bceb23211e6b22f592008f3591aa995156b8b23207e107db352b47cf55e6d1ffc538e0fc90ffe03b11585876743ff8a655643e1ffc532a2c82a12600e640e9e03b881de81df40efe43c083bbdb0c63baa1ffc532a2c7c21cf01d6c077407ad83e181f160f8f43e501f01b0c63dee1ffc532a2c75214040e720eaf03b903d9c1ed60f6f43dd01ec9ab5c54ad1ebd0a3a47ff14d51b1c40fdb07e381fa4a48161caa654538e2c6ba17c80e8c0eca077d81ed81fac07dc6c3187d0a9951633518540e9603b481e081eec0fd703ef3618c7d354ca8b1868e8703b103bd80f6807e107e583ed9b0c63e7ab1580a3a451db4ca8a6a8d8b0439c03ab80eb00ee607b703ddc1eccd87244fb03c3d09b055ae29de8f5fac54a1d280ed011e6af3708ee424083a5c08028a3a451da3ffda6a8863c0336161c913dc0a4704fb14828b128841104378397c1d1c0734473fa136015bd3b0a08008a3a451da3ffda6a8863c0336156b8b1085889420451e5aad715e6d115c076429e007508200a28e916dc8fff699514d510cd80937024e024e81276073103a703a7c0efc05c403bc35e228d9447981ffc532a29f61618910de0e5e039881ce01d0c0e8b0747a1d280e808e7b6ad754ad87ff15e84b0b68e66077303bdcaf363bfe14748a3b47ff03ffda6545354431e019b0ab5c57ea03a403b380f7007e403f503eed0fa4d826426a0295c14b65827078f32fd90a9c042c0994a1b699a800db6266f81bf00e0c460642f20da8c12dc849e051d23ff81ffed354433609af842ae893e06bfa3d1d0ce208ca0275236692e742598c06c3ff8af5c0a3a47ff03c790b2857ec42a7014f012ee09aa051d21919191c8ffe07ffb4ca8a6a8866c2ad7010b02652a74f535f01b691b74867426a0036d81b76069406970352c1b1c06d10383038781c9e57ee07a3a232870220caa465f8326d142e05264289118190bc836a3025b29afc0950079a460bb08aaa69a179230343ff8a7823ebe191cd38e2bf2a329c1d1d5e6eaf868966051d228ed1ffed32a29aa219b0ab5c57d32bcda1d601ecc8f5f69dba135898e489ae998308ee451db56b80902073e6be421538a6b684d404d7158f4735c28e91ffed3544336125b073fc23b91476d5ae2bd9a1360af728481039f34d6ca78239fea65455ae2bcda1d601eccd3b71ebf532a2ad701e290e680f0faf4753c107d7b56b825ee86da46dfa36d80dc0070607178e1d230341d44a95a3c5e191c8ffe0328819481d2e07ee4200a28e916dc8fff699514d510cd856f3449b812701274093b074f81df81e0c05c403bc35e20ac123bba0a9c0eeb42ca015c00a78571b021b028e91ffed354433603b698d1689f6026b11bf40858535442a215c8c4e9e8674034a034b81a960d8e036895d24aec4872646db01bf00e0c33a542f21534c1dbc88ca139d0a3a451da1919191c8fff69aa219b0200e31b242f21534c1dbc88ca04e7237e91bf686dc06dd838181cae0531534d014481954b78e0a4d08ee451d228ed1ffed35443360283c14b40a4e02932c6c90bc854d3076f223280a1c0a1b2b97a36d80dd006fe1c4a824190edcc098226d0edf851d237280e0408eb4d6c223780dd28edf436e028980df22b4b0edd0a3b4294814b008e804720e028ad2cae1c1dba14748a3b69aa213500a500a57052d81360135c0eda43b7227d808580a3a69aa29d3d0ce80cff068701a501a5c069a06a5836380da254652a69886291dbc86904465019c4139c86702a0ea1bf1144c0db6076fa1bf983742db9191cd32a2b0b15b5d0c300619030d03ef9adb88fa742ca014f0ab5c1329436d236dd1b6c06dc070f01c480afc847172550a3a47ffb4d510cd856090fb30a3a45b7232391ffed32a29aa219b0acfc8beb02fb02fb817de05c207dd35a50ad8c56091f5d07d1451d34d51ab5c05942649015c00a781aa643c7332540bc809f6051d228ed1ffed354431e019b0ab5c0450026b15ab113f60f464216390e8477228edab5c08670994b5a310db48dba46db036ec1b940dde06f701c281c7606ea1c4f83099120c8a5a046d857cd11d688ca129f0a3b452d81364135e07d16b42a15c00a7855ae043384ca50db48db606e301c28d68c28e91ffed354431e019b0ab5c48d91f5d5663051d23ffda6545354431e019b0ab5c567264b683ea9a95a3e6ea6a8d66e25f5127587cdc28e91ffed32a29aa218f00cd855ae2a5683ea996384d3994530a3a451da3ffda65453544336156b80a9c564c6a56815c0ac9c0f1744fb01358ac9e4d4029adb337c135d3382ab5d587e1476d5ae88430a3b6b1c2135009b004d904d701e291474d32a29aa356b813ec07ce4795b589c14748fff69aa219b09a8134921474d3546b0f2259813ec0a3a47ffb4ca8a6a8866c2ad701f39ac4c8ad702b8931c909ac0b17a90b0a3a47ffb4d510c78066c2ad7146e1162f524eab5c078a663c22b5c5fcc18e11821072966974100511dcd32a022c81168116c08b7076581da810340ebf6b04128303a8d2c729d4428e91476d3546ad70259813ec04d6075d21650ab668570029e1578914bc0528052b8296c135e09ae29a1237291b968db6036e01b680dfc0ddf06fd0387c0afc8c370216073d866d4875444eb0279d0950575e14768c8e6add9570513f653424298014b0ab9248130274218a4ab9a8e2b438b335790db80dbb02a501c481c9f35b2ab5c10170d5e8683c983556b80df88dfa46db01b701c540726038f1dad851d23ffda6a8866c2ad711ee43aa556b81b9486e646db036ec1c540726071f1ee7851d23ffda6a8866c24d9875e8200a2db91ffc532a0299029ac0a6c0a6e0537817241cee0e7a03ad03adc1dce0f5a03d703e1c0f8807c607c701f211f2c0f97040d8207c171607c148f3028e91476d3546aa6a135014bc0a5f052b8296c09b004d904d7826b80f128f2a44fb01ef90b28555242a7015c0aabe85e4060f010b014748c8e69aa29d3d4368218a433a01a4119fe069406970352c1b1c06712a69819c0a83a8f3f45130232839440f4f446f1549c381632aa191c854c4383238391b6c06dc070b81c981b8e0e160d68a2ff81837535214748fff69aa219b093663dfe0f7cd54a02ca5547851d34d5113ed243292188a3a47ffb4d510c78066c026b154f890e53e7e1ffed354458d152bd0a9c05700216154a00a98870647072383d1b6c06dc06dd81c981c2c0e3e0803952c9184e8bfe614505e4aa430a3b446f018e80a3208eb48191c60851d228ed0b6c864647ff03ffda6545354433609d3da8a40674067f834380d280d2e06a5836380d9006d1036c1534c1e7e89fb04651538c1e9ea176434821a451a4c86710673033ac0ce00d7f03650367861c085b02a78a1478142e541d064dabaf50c5c0b6f384d0476451d219191ffed35443360149989b405140513812e4193688f750be30e1851da323911bc1c0b08038dd9c11d6852c0841a1ba54b8e86dc05ff018300e18387c19550a3a432323ff81ffed3544336024f80a1044d944b721a411a4c86710675835fc1b3c54bc0ae9a30f8187605fc064da96d0df0c28e90c8c8fff69aa219b089b40514025c8326d42f86f86184c855942d0b0a2a9aa32bc07bfc28ed0b284145452f814a014ae04d904d7081ac08601329436d236dd1b748dbf46db01b701b7606e0038301b900e180709071782b7c67014ffe14748a3b69950114009ac548503e723ea90ae05488452fcb51851db2d510a51051a08ec8a3a451da19191ffed3546a0b039ec1f36d4552a2b9514d15ae05b120cc151690a500a5b04d703cad0858274f433a033fc1a1c0d2e034d0352c0da2546510c5350b8348428e91ffed354433608e111afe8d864338833b80d2006766d6f5354431e010b1bc6c28ed14bf1ebe0bc854482a26c7afa9aa29d3d0ce80cff068753b4851da26b81e56842c29fb5354823b228e91476864647ffb4d510c780ad7056d016c46ec05417452f014a014b609ae0795a10b04e9ea18a50da019d00d208cff06870352c0ce206702a0ea147814560a2a05130f0f9193688f743d42117019560907046f0dde1991623ae14748fff69aa219b00a4c8a167c01042c6e5553fe456b94fcc14768e7e29cea26b840d61329421801b691b6e8dba46dfa36d80db80dbb037001c180dc8070c0384838bc153720d21476d35469fa039f8a77a89ae03cb210b04e9ea45e52850570103588d2883303160451db4d510c78e2fa14768ffe2995022b81cbe074e075701d680ec2076403b321da01d7cd3c003a834ef909a809ae03a921d7140d6042c0994a1b691b6c070629e81181875dc3ffd15b6044202db34d513c36867e467fa19c40ce80d7f034908e102ec2a1a9096d054ea7510a3b426c105143ae54eed0858e382a77287b4828b53b747bb4145a9d7281ac65b7181a1ffe8ada2252a91380ce086718aa30adf08f314e74a74453a8021b0f16851d23ffda6a8863c033602b6e517428e91ffed3544336121ca9cc428e91ffed354433612c700f62de4a147485b669aa2317c8ff285c04285012888ff54cae11dc8a3a464723ffda654059602cc01668166c0e8603a201d841d8c077a077b83d9c1f0c07c403f101f981f9c0c9e07dba125814748fff69aa218f00cd80f9f42ca010d81e34d368456b815c09754cb0f1f575360429e06d68a6a8863c0385038780e40cb9614748fff69aa219b093663eae14748fff699514d510cd8054e02b84dba851d23ffda6320ffe299514d000fdc0748076703bfc0f7007c803f201fa81f768fde45950479a4cf41005653023ba14748fff633e125ec14748fff630381ef00fe00fcf07ef83b580fd80fda03e603de81f340ed7074d03c1c092d47ee89d8a6621ffe8574297222c5c1636531b298f318a41ffc0efe07b781fa698bc1ef00fd80f07a62f0a3a47ffa1cc4092d19a61ffc530a429901cf01d6c077407ad83e181f160f8f43e501f3171783dee1ffc52fe03f701d201d9c0eff03dc01f200fc807ea07ef31d683e9428e91ffec67c297ca125a55f428e91ffe849624de134c4935e497a2699126b890084b1d22fe119bd1f3452e524d4859e1a1b0c44f25c893b1a3024979851d23ff81ffed29f4335019b0147e0522029202928149649bc253c14358950c499607ff14aa4a5a0c9ad0fd352bd2961b34c4957c45fc24d7934c8935c4a79224403e68a1b0968c65110ffe03f703b380f7007c803f2497687ff02b5ca5640fdb03f701d981d9c07b807c781f200fc94a9e9a624abe22fe125e89a6449ae253c92c741f354a961ffc48040fd50ffe24bb317f0935e15fa254781e45a4fe1f5208ec8a3a432323ff81ffed276428081408140c0e6f039c81d581d5e077003b901eb01eb40f6707b503dac1ede87b903dd149e50c780496293f22b5c1ebcd27f0787227da69c5108451dd49f09a7149ea147489f626308f0e851d23ffd092d2a1a08ec864647ff149250b2c0b2e059781d081d0e076003b101de41dec07b403e103e1c0fc007e107e3a3f281f960fff421604798935e8b67431e01af11af68671033a019c01afe0692036714940a496896698830a3b456b9492d09b044201f3d078c4d724791851d23ff8a36289ee0523948fc0e904a8e451d227d8c06c2db9a47685c82768c75c851d228ed191cd224432a03a180e880761076303bdc0f8807e207e301f9892f4d20a031e027d81f568f1a426c12ebd15af3b3a14748a3b6315146dca42685f2074501d181d8e0eca03db01f180fd889f6078da1360a3c32ebea4145210076b5209851d227d8a4128e5f03ad145f875dc153a5c4428e908a05204658ea27da4b7547dc1fbe49bc253c143581fb407cc07cd03b5c8c080791686c22b5e865c28e9147685b644fb147a516fc0749074b01da41f2c0fd7078fa1360a3c32e861476d1e04437839dc1d160e67426c1318515af3a62a3bccfac0f1d0a3b68e5a2b5ca3ac84d803c4131dc9ea83c5aa3a28532039e03ad898c61e2298ee0ade25f083dfc1e2c875e96e90a3b68dda297814be0528052b81360135e480b43c481d440e68078a4216081aca15ece16a3704b3525b98f1682a74ece851d21e1113ec0eda421b0eeba59a8eee851d23ffd092c040047ff03ffda2f6840a040b022b81cbe074e075701d680ec20ec703b201d991d9e0768255f218f0a3248ad722d8228eda3260750426c110803ae4259a8c6d3191a2fc896628c6a15c03ae54618147484d602160d4890bc832790eb90a3b426a0297c0a50042c1a912179067761d7214768750426c4c60851da16d90c8c8ffe2796944dd16fc0b7f064b81d241d2c076903c103dd81f2c07e607eb816e00c900fdb64d7272511b348d9b4367219c419cc0674033801a580d8c0cff06a594538a2a8d156426c5155a63c05a3078fd453c98f00f1f451d21359915c13518afc28e914768ffe056b944e81e3e968c289f21350135c1e1b079b217f067722687428f3e0087ffa2b6c0fb0cb541f4d0a3b426c110807d341001147685b647ff03ffda1d28817024c0126409340936039801cc81d3c0771077381de80ef80efa077f216e816f44a78431e144640ed884d825d622b6c9d921dda12cc5110263b81dd9085833d6276721350619c25aa15ae50fb051d228ed1ffe84d6056d82b6839868776676721a410d2289ae0338833981db6d0eb434b01b1808a52d9e14748a3b47ffa135815b60ada04530229c0eeccece44d703b6da1d6867106958362e5b3c1a601b1ea0461ffc50c824de143741d9c0eff03dc01f200fc807ea07ef31d6e337d19f0963a497a2337a2b7e86ad25e4975e1e460e6319a68cf849ad2402119a48bf84a79269903e68a19646040f230a3b426c11082337c16d90c8c8ffe031e141d90b7c05f205f302f9c17d40e8a03a303b281df607b603e301f880fd2cb4e03eb228eda0ee8a5f02941054c3e842db910ce04300994a1b691b6e8dba436f236fd1b6c06dc06dd836f80dc00dc606ef01bf00e0c070a0713838ec0e40072a0377039680dd40e4f06fb838bca1149c0f060d82fec829a85ca44a70476509dc23b916dc8c8e430827428181e0caa42e5229e83a1a8b4704832223884728acb0567015980a9888e709294b540fa10400423b23ff8a0d08409021c010e41d1e842c073da28e9086c0e67426b463f87ff141911f1e842c67a30ffe280181d201d9c0eff03dc01f200fc8505842a7126b1918f287e301ab39e24b203ff80fa48a3a451da3ff89922cd40026b05a304b4e8bca11c222f2c3a84464246bfa1b010d84867403388339819d60d4b036401b440db0069e06a7835981b340684035081b301a7606b2280a04c480b240544270983d1d09b409fb271603d5911bc04300994a1b691b6e8dba436f236d80db80dbb06df037280e2406ea03870420c15ce08eb42c4216b08a8411d91474864647ff03ffd912e8b5f059d82ce811eec67b064da14580c80866445751348c30353df09f104f9427d713ff51f1d3e7e9f724ff107d581ec41cfe075e078b2ce789f5e0f9b66f82179193cc2b7811dc8c8e6761214100a0c073a03ac0327c1e1eb39e051d228ed16dc842c2648a13589be08f5f588c2179026528d7f4360a1b691b7e854402c9019c40ce80db60370034ac0d280dde037e01c181c76072007178153114f4062a02e52303c39588c2742fc018000a5c4cc1585882638139e04b91230879e85b72323917d60e8e076583eb90f1cb39e26f821790d5342b5e648c25989f5684360fa308ee67cf93e949f3a848127498e7f856b82b781f5607b1073f81d7a5d4c1eb89f323dfe9f3088ee447f81d7915bd3b3a975e8ad724ff93a4e5b9c100516dc8937024e03b981dee077e077733e1d9f128bdf1dd74c5663854f111fff040145b7224dc0938093a049d839981d3e0ee6077b81dfa697c28ed1ffe84d4052f814a014b604d804d713d9c9e224f6f476d33cd43b753db00f1207349ec5339e27b413d899ec639ae9ec63caa0ea28ea659cf121c89a81329e9eb64f5e03cb33cd478b526b192e2c677504b0fff42a713d4d9936878e43cca2b6a79a415c03c5410b09e72b39e24b2134b46230b52245e502f2c9e5c8d7f436021b050bc81d4202b8019c419cc0674033f034ac0d324c7a666093ccd6d6e3cbe0f14c437078783c6a0a353500673d329e9e6233bb0f15339e26968ceec6741338616dc8c8e47ff02e3c0b900c2a030c018640c340c360328819480e940e9703b501e040f940fd605c301fb98eb8cecf03c833c4d0a9c0ade9e2107d96463c9ac856dcc77851d210b09d9e079047d3a4ca510ce06da46dba36d80db84d40026b0cc591bbc06fc03891337c9dc0b1185a91325909a5a4deb06bfa1b010d848bca05e5819c419cc0ceb0ea1016480a88069e03520353c1acc0d9a036601ac80b1493120473011c49c26263b1e950fbe451d23e9d0a7805940994a1b691b6c04d60383038780afc88ca07a52e4e19d2c28e913ed2166086c3e9e9d908732074f03b9c0ef44b541dd54ec2429901cf01d6c0f8625aa0f7b8200a2db99d488a6b029b01f10157407be451d210b0086c0789426b027d899be4ead66f8217900b24054c4b26b1b283e0a16509d4c872646db01c189b2a1532200e4d9571370a3a6749a27d89d2cca010200a23b99d308876043b821e89ce81cfa941844209d17073403a883c6a646536e90ae8042c270193a180e7c0eba26c7ce8a8c704d8e83c5228e9157404d66e550401447722db99c0c4e6b443b021dc10f44e74039a2ce789be0859202f2132249ae44e6c0c7e918c85b722f7c99124d7227360172917f60a7a9ae10c0f64590401447724ca508b2045a045b022dc086c0a3a451da2db90ea2b39e24b2134b49a804df0426b132450bc80bca05e588e119bd64c890ea1119091afe86c04361219d00ce20ce60675815100b240d4b036401b440db0069e06a7835981b340684035081b301a7606b21c3b24c4814f44e1302e521d5109b40c0f04fd938b09b888eab471da31d909e428e90c8c8ffe07ffb387118740c7a064da145009e089df44ab812a411ac860602d506648200219191ffe864043170326d16740578498d057a861f819010c583947051d2191918cec7b14331012a00a4c896a42509ef286dfb2dd90dc1256e11dc8c8e42cc81668166c07440763019401f3e932946dba1b700e1807120391136bc0a88059226f694d5851d213582d18d48a0b1088de18ef464a051d23ffd09ac168c1a912c46117940bcb244ba35fd0d80cdd405af82ce80ce20ce6233d836681aac0d6b032022a1a678c11d914748fff426b05a306a44b118644ba1b0116be0b3b0673023dd2f8a0d1a12c2bc4f851da1849184e8a5a0803a1c991b6c06fc03900703c274423b9191ccd9442cc02cd80e880ec6047d83edd1f3e853c9b5d0a8a97570b6e458f13679265a92d1036d236fd1b6c06e0038301c281c3c0e2f02a62156550d24c660802cd9602aca15690c000837044726d686e346d6838541791af2535bc9b0a4d8d03c523ae89858281837894d88078ba1d440a78206b674d0bdf0c7e92eee5bbc100511dc8876043b821e80e688741439f214f017be4d7045fd82ff816dccc890e5c0172915140569470bb159c386499f855b425989acc85e49ad30caa42c52332c2c4428e909ac4d409a770a3a4c7e9357c0e7c04d626a0134f1b9552dda6a9432391c548e2b438b236d80db80dbb070f038ec0e240e4f1c08c9678200a23b914768b6e669f221d810f40741429e016500a98cc8905450c5210b948cdb066f02fecd4c43ffd15b532462652c6061d7f4cdf2d194cdf0b4635e48df40faa851d2135827a2a3f211d4a5cd8352517f076bc2db90b911d720b89322a89482dba0d788d7b4338819d01afe0d9f036711909470925a299bf329e080085b64323334281936cd1102e021b010d828d864673019d019dc0d5606b5819d80b04b88699e105b64603819910db0ccf9433a02eee5d1c11d90b6c86d04368a369919cc0674067701a641ad606c10687816090b8088f745db02eede10411d91b5e86d94673033ac0d0c0d361e1008f7857505828200211d91ffe8cff068701a281a360d7b03688f13916be0b3b047ba9614112f0eae994e3cae994e3cba08ec8a3a42db219191ffe867043392339d0cecb39e0338833980ce80cee035201af00d920d9a06bb81b441b0c238413e1819090c8285c05c410e1e018b4249e0c450a3a42db23ffd1e1e8f2744fb02b6c15b44ca743382339d0cec8671033a033b80d02068806cd01b441b0c23841af229f0c0c848641442da7c98b460d7914d7c274f51c222f283a840674067f834381a5c069a6d6f0a3a451da1360991e878e44fb4c82851da14c06e1e420e17be6a9a147489f698e50a3b426c119883c752d443c54702dbb3d1a2c76d438a90e2c8db606dd838ec1c9e1007460306704673a19d90ce20674067701af01b35319e1ffe8d7b48f309669759054e2517271346134305695030a3a426b12d4c8cc486704673a19d90ce20674067701af00da20d8611c24b62a5170ebb83ac81f0a5d6410b262743ff8115c0eae03b081d900ecc8768262ba2f7c3ae52dd43ae41bc91bce8db606dd81c981c7c1007056f26b4851da19191ffc4c4146150193019340749074b01da41fae0fdb426c4baf87ff1309d12de4c3b47b7a2f7c7af43ff8986407ee03a403b380fd4378f497ba4005c3a42f7c0e7c4c2b472f03a2c0e9430424cd90eba07d383e7897612ebe14768ffe25ed12f84980c4c1d475783dbd0f7404d898014c16472f03a781d6c0762076512eb43af428ed13fc043625f5039ec1f3c305025fb2136098008fd607ff01e041f9607ee650f07d9828081ce00ee20f5b03da01eda5d7428ed13fc043625f512fc460a00e7b07cf12fd90fa32fb21ffc0efe03f201fa491b23ebe1cde077003d603da893701ec21cf60f9e97590fff458d03dec1f3c0e7b07af01f401dd449ac1f37086f039901ce40e780e8703a312eb473fd27fc14768ffe25e7221bc1cbc0e86074583a3d0e9404d825bb8e7b8c06a28ed09b04bb825e192ef90b2c0e8703b103f2c96ee3e7a0e720eaf07b381ee896ee3d7a977884360e7d0436977531561d7f0eba07d3cbaf874703b2c976286da46db038ec15bc711625ee1f4617be1f4693ff2eb20f62cb1c945d4a0197530c0f159f4a1e1f570a3b65d0a3ded17be4ba244ff114a835b0582821612e4a5c7a2c5c966c4b99051d228ed1ffe89fe96b10bdf051d23ffd9724866c021b03e9a407ce31e337c15c04694c44214748fff65b812e250cd804368cdf4b87933109ee966b063c25c1a3ba9883ee20e0b6c864665bca2f9817ce0bea03e832d3817be4b750fad4b7442a74a1e897ba6d91fdcc15c1911d2dc8086c3e6e96de85708841496b1f4d0a3a451da27f85fcc4b5d04d592d6c1dd52d860c8c8ffe0261213010cb217f28c56190a0858085f0c650c3a19ea428e996ae3ffe14748fff458b92d590cd919be31c20fa6607f057096a30d9a4b9b315f8994a81ac46948f4614748fff424b011d914768fff659bb2ce109a809ae03cc22b6c27f0b0d9444b85a310ce08ce74338819d01a560d0e62b941450fa10f1b421b07d087ff12b2996528498039881d380ee40774077b03bfd0f044b1c8cf90ffe258d92c390a020738075701dc41eb607b403dc23dd8963845fc1ef54b101fff0ffe07ffa21bc1cbe0732039c81cf01d0e0748474b11ec90c780b1a92b30ffe258201d981d9c0fc703f201fa8960a49a61fbd063c95590a3a47ffb2b510c7809f6027d013e016344a7d257592bdd0b2c0f8795cb4af02572a3a180ec2077a07b381f9a4d6439dc0eb40ee707ad03e5a4d6422b81cbc0e9e075781d880ed326b295be8e8b03b203be81ed607e1955b4adc43c6210d87cf52b59086c075c07af039ec1f4d22ce1e1c0f1f93c549af253c12a188cd249ae22fe03b580f980ed724d4c9988200211d91ffc4abb42050205808f408f603a701d991d9e4abd22fe0ed6831e06fa2517428e91ffc4aaf43a101de41dec07c207e3b26bd13ec078c421b49b787ffa2b6e55043f5e4b4c3ff81fb60e8f03a403b381dfc0eff07b781ee01f1e07c803f24969a542926f094f04a86254632a399528873103ba01e0860ac47b33c37466924d7117f0612207cc0b46460287ff01fb9dd1c3ff895120ece9331467c22fe03b5e4cc43ffa4dfc28e90c7809f625284a80a53a0eefa53d929f42fb928ba1ef684360f110f0e421b0f5ea2fe07cc87ff012601dfcc5fc1e0f040042db23ff809300499024d024d80e600732074f01dc41dce077a077d03bf90f0208070407028e91ffe859c05b5a1af11af48d7b46bf219c419cc0674067701a140d2c067c06a71293d13ec4a390ed90a3a651c128f494888521077532915085c896b42f238c7a51c9aef823b228e92c2c05265000823dd088213021874064242f20e31c775410d8775428e9147684d404d703b6d088404c0445521478112e80629452873103a703bad93d318261ffc4a1e074781d200ecc0ece03dc01f200fc849e924b68f1ea50ca21bc1cbe073e64f4c3b2851da2db9191cc9f5426c127f0941a8b8f0328819480e94076a92db4a0b421b0eba85b723239940885c606530329c1d1725b6940484360f7d4a00421b0f9fa4ff210d87afd27041cf725b6115c0eae03ad01d840ec8076824b5875ca4eb327a193d649c724f4a22b81d5c075a03b081d924eac1d280ed048be92e7075103c703c680f200f0f03c4c9d5851d227b813ec04fa027c0399c0ea0075103c703c681e1e0789916d46740f1549c7057f926b10ea0c145426a010b03c36867e467fa19c40ce80d7f034938698200211d914748438021c918f0733c28ed09b125ae0ee40f6f62fe07bc8200a3ff8082247b20e91075c057f83e981f3c0f5e93590fff64b9a2c6837d122fa8bf83f3e8bf83f7e8bf81fb214748fff43364973851d23ffd092d181214748ffe07ffa1fb80e9007c80593012588bfca6414727a36ec1b7413298cdf0ffe24cab19f077fc3ff8931007ee03a401ee00f9007e403f503f791e3c8b2622ff2bf95320d25f423cc45fc23ae11ec892f20fda07cd03de80fa8c44f91cd0a3a47ffb18203f4517f03f4428ed8bf804d80f230fde62ff21645bc7c18f092b321da1e340f0f03c4c8d9a1db0f5fa4ad0a3ba439073485ef82b7d911c27ba46cc7128323432a9200e1155184f064646872343d0ce80cee23432a08d8c848da638910e2f202f09fe91b30fff458b82c6c15b648d4051d23ffd092c0401451d22db91ffc490f449b812701274093b077fa1de11dd68436076d227d815be0feb43ff03fec1474c8e5426b0e1d42d18885a042d819c10ce48ce74675215100ce20ce6033a033ac0cfc0681034401a901ab40d56068701a501a760542240c013681fd48ede423081fd11ff408ca03f8a1ff00fec8ff707f723fbd92288ff691b707fa03fc81fe01fcc89670fe5490a43df3242c086c1e260859239614768ffe247d81d201d9c07b803f21236513dc09fe04fd83c79147484d61c3ac820851da10b091c484362472123a491d648f1246ca296e4785239478d5236513dc48ec642987909035c8e7851d3233c3a8c28e9919e1cd291ca12c9876748cf14750a3a64678f0f851d21cf81d740f5f07cf83e9c919f22be1fcec5c109730fff645e3232c919c8b1b03e8a28e90858043603c7227da429c1f45086c48720f1d0fff458d01f4515b723021ffe859c233b919615046867406d5280aa45f010d83c7428e913ed22661474c8784523827d809f404f8245983ffd0858ce1e1ffe8b17058d82b6e456c28ed1ffd22a614768ffe242c922980fa4878a426c480f851da4ca5086c06da4785a1e191e2e8db624312232811bc0dca052f08eba440045ce4415220047088476451d219191ffe8d7f4360a19c40ce806bc06cd01b4416ce8b4f05a7023dd1936850c061d11d9c320491d44709197a1a1c8d0f433a033b80d822823634323699c4142bfc90de0a3a47ffa10b0092cce1e14748fff424b467e851d23ff81ffe8b17058d810b090a24853242c921880fa48496056dc80f87ff010d808601329478f21b691b748dbf495112c687d3a10d83c8428ed11941ad845273868851d2135a414c28ed09a84827426c81360135c48486423b20a43c8520a43c5410c0265292a2036d236dd1b748dbf46db01b701b7606e0038301b900e180709071782a6c90521678447722db90a880adf19d2a29ec0b948c0f02b4a2b3d124c227e1474c8211fff0a3a47ff03ffd0fa48436078f21259c1b43ff81e8eb9624b46219c10ce206a406ad028e91374461c4c7c228aa26cc28ed0a1c062809d10ad790070a3b43c52638413fcc0fe1474c8070785a13e83c8c28e913ec04f91e9745fc1fb50a3a64002135a3fec3ff80adc467d1f5f0fff458d91fb63ed4276c4b5c19190c5c46fe19370a3a432321a901b340526463fa1450187c470a19370a3a4284024f8147495cc1cb5a5a3110b60670433b257e9321e867106770289c1b340d860b0928e110be428e90b6c8508049f0e5ad2d18885b03382339d19d486764338819d019d60cee034081a401a56069e035201a500da20d3b06c31180d136c2384045fae21c12d6844002e022558b3143ffd085839381ccea2b6c674e1d7a710a5a328bf83a6a8f4a47ae8c09042c712d44d963d521a910ce2c24e14748508049f11365434aa18e147486464289014780cc44775461b819198f208c7b061d8c24d193686710368a1a401b340674067381b042d18c83a08028a3b45b731e0512760edf43c23050c09f804f4437f236d81c8c064445958eeb87ff11dec0fdc0748076701f21dcf517f01d340ed707aba3e688ebd19be0b6cc75d45d791d980c648d974366219c419cc069e034e01b00136c30b50b81475f1fff238446bfa1b090ce20ceb034f034ec966c2cea3acd1cf051dd1cee3a4d17f03f842cac763517fa080085b647ffa353c1acc06bc06d38c30116ce8cb642c0815e10af4841802e70154053b42bfc0b6c8c6646cba1b310ce20ce60348019c80d80473a45dd05a3025b413f0ed951cde3964319d8e2a96141b2f0fff46bfa1b010ce20ce60348036680d980642458d11c34633d1c710ce20d3706cb826d88e4ac71d8e1b05b647ffa170118ce84a2058d0271961d4190a127c574e1ffe8690034f036680c848b1a2386816d90b808c67425101b31138c8ce6034e09b682db22ee8127c25ae0b6c8d9f4368a19c40ce806a4067381b0634cc26ec09c009df527f096ba37486d1851d228ed0a5c0a4f04fd813f01dbc8edf426b0191915be46eb431f018b818be0c7b235e11b02363d1b988d9a8674067385a32368411d914748fff4655830ec0a14469c433a034381a960daa029331368144e076e447bae255182c0b3f126aa36d80bf0973e0d2406c111c22248851d219191a9606d1064da145226cc19190c7c062e062f831ec8d7845de58510c9b4368a19d019ce5a32147485b6428511ac10ce80692069f81b040b8084a21c43a27684b5c11d9147485b647ffa34380d280d4b06d50149989b40a270276012e411ee8b3f126aaa0280bf4093e0b3744a1836081b38470831fe8bc80400451d2191912d6882b04df013800818852642108145009e2a8a2193746892305c685851d23ffd0cd919f20d83193214748fff455d119f10c7809f61403a2b6c710b198a8c541e120b6c8646462f0316d04f43ffd0b380c3a8cb10a3a47ffb19b50cd80eeb07ff1197c3e943ffd15b60ffe233387d287ff118e8747c3bac1cf6075c18489197d147484d60b463316a2fe07d48e268a059384a8641435e24559c41419198c940c9b47ffa316c169c0b67435e235ed0ce2067406bf81b38470819061b3e86d14338819d01b3406c1232128e1133bc16d90d82338e50470454588c2717433f427d88c7228ea8bf81d3209ac08aa433f233fd0d008671033a033ac1afe0d9f03670a08d0d7c23841c388641831e028e91ffe849622fe212600e62074e03b901dd01dec0efb03c111828775c11d9147486464b462339d0ce80d0e035601b4411ee8a9a0284890f9088215fa45fb873a8b9942b7c775d1810086c3b6a092d17f223cd17f20a78056e674b042c8c054601147545b81475455c0284024f8e2e43ff877321f4a08028a3b45b72337c8bb885320535814d81cee075a077383d680f5c0f8703e201f181f1c0f9607cb9179509a804d822ee87899d4645e3825605c0851db177c0a0043df0f7d05ee0f7d11570d21042c8b5f45d847470ec510bdc1f461476c55d42f7116dd0b2c0e8603a201d841d8c077a07b383e180fc407e607e70140016560a3b5f7621350135e04d8226d8f1a823b23ffd08840adb045524dd5112e0b5e168d88f7826b45af85b7232398b5c8618074b81da81656eca215b63aee12ef0ec20b224599428081ce00e740eae03ac01dc41eb607b403db03dd808580a3a451da14001356459b21d84454851da26bdf76428ed8ac0c582426a026bc8b16886f072f81cc80e72073c074381d181d2d136e36a488ae072f03a781d5e0eb603b103b280ed3136e8ac6457e439e03ad8da9487c08aec886f072f81ce41d0e0746074b456da2ba222b8da9515c90ed26d4a8ac2456c0da9239781d94042c8ad70eaf36a50a3a426b10ec115bee58e1b6c06dc071d83938e2341cc81d3c6d4a0ec46d4a8abc84360ea343b236a545378a9f0a3a43232142089b2893e226d027290a2804b9064da1959230c19f8491c92328a880a3b47af84b981f4e0eba039f03e7c0f9c878a426c305884b301f401ebc0eea07bd83e781cf6075c07d3010b0147484d604bbc3aa87d3913a517bc0bce14b2a1c591b7606ea072783d781f4c0f9f03ae039ec0fa0161603c5228ed1ffec51842c603dec1ebe0eba039f03ba81f3c050002160b08d135f0eaa1f3c0a3b428003dec1ebe0eba039f03ba814748fff6275913e48910168c2280a28fc0a440524155c0b03d6e5485a6185844a5987d811591156c460084183e6d621c0ade89e50fff456b82b6815b60f9b4841810b01474b72a427c827bc0f40c2600f5115fa2d190a3b44d7c4db851db135d09a809af026c03dec1dd407d007af03e781cf6075c07d301e2908590ec22ab228ea147484f94b674499458b83e7c1ef60f5f075d01cf81dd407d007af03e781cf6075c07d3010b0898a8ad71885c477851d228ed8952078a426b0140088ee8a3a47ffa2b6815b62821159c2dca91f369083071da1c7909f209ef06db01b700f4087a8439303958875e34cd83b70fff5885a2b6c89463e6e6ee2100229ae995615bc23d13789064647ff034ac0d3c0d8b0df0a27190cac17f21f3c4490456b828ed1ebe0f9f028008b3448aaace21f4c075c2244a3ae81f3e073e07afaa18821644868673a911985bd11f11ef60f5f075d01cf81f3e0eea03e803d781cf6be121ef607d007af839ec70d80400451d21e290e7c0eea026b111a5147e0522029204bf12bf42ab8222d372a985b8c3ec619c30e818af822ad08acc46018fa0f9b87ffa16702630087f05b5a989dc49422ad1b4c88960677010311a1e913a1ffc442e62279112d15be1faa1ffc158403c8a2f7c7ef43ff8888a0adf03f703bfc0fc9110e1ffc0adf0f910ffe221da2b7c0e900ece03dc03f79881e3c7a1ffc4430621a22b7c3dc43ff81e3c8570670b0ffe056f81d201d9c8d021ffc0adf1fbd0a3b47ff110780f080f9a03f403a680f228fde47bd03f681dae07f0026c0c3c5881c401e14768ffe0ac2110280fdc0748076703bfc0f7007c803f201fa81e3c89ff2205a99051c9e8dbb06dd12f782c8c3b18200a28ed16dc8cdf21f6224dc09380ee6077b81df81e0c05c4076d2136013fe04b846f32379d0de886dc06dd836f81c740e3e07250185163800c8e4300a32de1e9c100514768b6e61e9229ac0a6c07ae03e203e381f2e0789426c027fc0b220c8e42a621c191c1e870846db036ec1b7c0726071f0392914141644645c2db9191cc3c945f5817d81d1c0ecb03c728740308428ed16dc8c8e61dea18600c320e9703b501e4113fe268e50e78e46a1d9028ed876a84d8078781d441e348d02086c3c3e086c07516761043639d904360e6911ba25ef096687550a3b452b814b0149d076e789ef10e08028b6e47ff0ee5082884390449d839981d3e0ee6077b83bfd1dbc878460a183bad14748b2b02f7104e113de0edf451daf245149c052846d90a3b45b723ff88326c38345c783a5c0ed407ee466f83e9d165605ee77533ba6451da337c8650887b21ab01ef886c68bce07cf81f4452ca8e2a4715a1c591b6c06dc06dd81b841b9406f1037c837f80dd40deb072783d7c1d740b26022810bd9131d099e08a0044207cf82c9855bc07d107af83ae8147687a0439f03e6d77990656147485ee0595904e113de432b21a521d101d8c0fc603d0b07b83d4c23b9191c8442056f90d0d0a0a0506851342ac0200a23b914768b6e619908d0110ee087a047d01cd91cdc8e7f51663073d0a500a57848b0a3b43aa23aad827e875e452f0c2a20e7c11081efe857085314310456b82b7c0f7c0f9f07af81159164c07d1075d0100514748a3b609c21e810e7c304c44f78aa690f508a5e02940307c7799069285200450215e81ef81f3e07d10200a3d7c85a68bce05eb0a5951c548e2b438b236d80db80dbb0370837280e3806f90375037ac85c84269039f0420c097408ee451d228ed82708f2b43d0227bc135c07a85827821b9145e08c70e0ba9a3c475c28e91476c212209c23cad0f40873e04f7826b8210607a8451783058382e9d084287097e8300c28e91476c2c3458b9084882708f2b43d021cf813de09ae03d4228bc5042108320edb3dd83d0228ed1e5689ae1165a41a1430c23b914748c8e42f702cac827089ef214c10ac4855a850502833ca58477232390b32059a83df42ab474739748200a23b91476c2a0214e221dc08780e6b4737226b8145ec3fa147687544753226b9f36c28ed6760a41d04d707928200a2db914d6053603d701f101f1c42081e7f08ee46472263885088505028303d7d147485ee0595904e113def29616dcc27e42e303a380fa285ee72e90b6e612d217b8179c0bd603df017291c548e2b438b236d80db80dbb037081bc41bfc0e4f07cf8100508a04267440d0207843741cf81474c13844f781ea138e20aff84bf25fa4c2d0a3b5611a31bc11bc052813d70401447721140843e4211420901208081c07366127a2cac39f4ef300e7c8a3a451db04e113de0e6e6113a29780a5108ce1c8c8e4746db01b701c2e0e2a070b01c5067004239453d0152109ec32391ffe85ae02ad22ad919761692203e8e4646db0386c0e22422c446524938573831bc11bc058a45459c6085b728b34459690680613a303c0b9485d4655504014477228e9147688b6024001d518424413f4294904e113de3c911d570b2b1d75040145b7307e514d6053603e203cfd84108b2b0f7d0a3a4647304e10f7c89ef02a623d3d0e0c870846db036f80e4c0e4a064530234645c23b914748c8e60f1216640b34413847cfa27bc165641e50f530b6e4595873011b6c0e4606452322d18dc0c4b31d10c6f046f092542c4d0665483a41c619c403e6d83300b2683a90a3b541089acc4c2285314607814392f6428ed779822cc42940295e0e44322919168c6b06370189018961cb882a51b591e0daa28851da2c5c779841bb4294814b014bc1c17155108b2d77e66de208028a3a451da3ffd833a07ce42c6104e177e609ef0b482b08d0f508e4a4294031bc11bc0dbe1233a23ad0dc404290463886e86378237836b224674475aa2bc0852767e0802920104650f0619bcc8d003d0428ed14bc376f21073bf31e08a2cc8200211d914748a3b47ff03ffd1f3407e8074d03d2d1fbc8f7a07ed03b5c0fe0413843ea21490147c052020a2a297814be052804d701e7182a88adb0f0da1108715e283242c9019f919fc86804a59019c419cc0ceb03428355c0d120d5b035f02a6882ba88970a8a24dd511ee8b5e02442106055343ffd82aa859c05af02cf81f7ea62344653eef9bbc8fff83ed215c20a342db90b94a57b071524768308432390db48dba46db036ec1c760e4f677b206b67770adf6f25157d14770a3b47ff03bfd19be1e12080288ee44130209c08b2045a1de608eb8200a28ed16dcbba66029224dc0938093a049d839981d3e0ee6077b81df81e0c05c4076f21e111dd689fb066f817b8165641194294814b014bc108355510375d0dc1018214768c8e607e21448149c05280a6681de180be0eee42b81040881c486e846eba36d80dc00e3b0e67a1ca4184e8bfe06678caa851da24580a34076e5fc3101ae055c28e98188408c2071b033481bc8edf451f8148825f8a16c06cfa1b410da286d250bb219c419cc06740675834ac0d420d3a0360834aa02bd019411dc8a3b44832286e04bc28e9122c40cd076fb03551b6c38952043228983b7428ed1b9407020723014c5191684e6046d88eb851da2368813086fe46db037280e040e46204408eb851d228ed191c8a5704d701db97f0c4065204ba2458814c8db606e501bf01c8c09ce44e7a322908e206242055a28981dbe89e74635b3db823b228e9795ebe09450b100a851d232390dfc0726204c03b7d144c3caf4b48251f11c8e8cbf036e098f4655423684f3c23b9120c846204e721bf11bf48db6036e01c981c8e5a420c4856ee1476850e03120aa88dbd414c509cc322e08ec8a3a437c101ec11ee8a1602200aae0795e04544b35876e851d21a151a1c8671033a019f80d2006a40673886050a4cbcc9050781db9554430b3712b0dca46e7a36d80dc007260725969083742375d1b6c06e0072301ca4b48428e91ffe9e1b456d8aae160be0a16050bbd3a826d08e0043941d1c425ca32e8200a28ed16dcbfc84535814d814dc0e7a075b81eb80f880f8e07cb8206c170e0f9a479fa1ef90a000cdf02f702cac191cc0290f0d83dfd0ae0054c438321c211b6c0dbe070b81c981c940c8a4645a189019548ccb06650acf8200211d911dc85b6433f233f919fe86710673019d00ce0067a03428349c1a6e06a006bf8367c0d12069603490860509b412fc1ff70aae167b41c7d4b3621764175e0bae02ec024fc0818bfef047ba241c08800adf1427015310f828706438427bc01b6c0dbe024421ba01b9c045c08418241911d688da0233013c47a7c935c23b411d911dc8a3a432323239141e0a16050b823dd19368916065f8ff511c8c8e4746db01b700dd0072606ef837e8120c8caa44a7011880c4813aa191c8c8b5c45018900f828caa5e9d01c991efe8db602b801c182a6428ed7f0607e8074d03d2d1ef40fda076b81fc00fa889fb11a5081ac7f70129939dd057047a30400451d228ed0b6c8a5e0294026b80f38bf861fc92147814540a261fc4a19f919fc8cff4338833980ce80670033d0341c1a4e0d7f034b01a484302b3da1e208170112d485d8049f810310894084e457f88d78e7721b691b6c0dca1fc4a19f90ce2067002c93e098f0d81f690ae0ceee14748a3f02913cba8477228ed191c8500066f8fb510b300b36032a01d101d8c0fc607e7023ec0f428f9f42f702cac7dd60fb7451d211407ed68a3f7dd10476451d228ed16dc864647ffafc990ce086724673a33a90cec86710673019d019d60cee033f01a401a5606a4068d01a841a1c06d1069d836183c360fab42b80fcd42bf48a16050b823dd193685aa1f9b03cbd4314bc32444b887280950091f59d6a1ea508cc0b961d93a14a048ce8c6e31d13ed514770a3b5f6b211d914748a2a047bacee50bf008670994a1b691b6c0dc603850223855bc28e97e343f1f0797afc750a3c0a2a7c290a3b44d73eea851d2f2bd142cf8121476867e467f233fd0ce20ce6033a019e80d0a0d2706bf81a240d2c069210c0afbb114bc09ae0797afc107c129b5a1b950400423b228e90b6c851e19ed028a814563c4102e0223dd264a096a42ec01100127e04884206211700894084e4994a11986e561b6a15beec9e1194a1523c363d371f570a3a451da148825f8b05f4afd085b01b3e86d04368a2b5c0ce20ce6033a034ac0d3221815e2c03cbd135cec9e080288ee451d228ed1ffebd894208021dc08780481074703a5c0e6c873e42f702cac77983de01f57228fc0a4412fc582fa16c842d80d9f436821b4515ae06710673019d0650e8d2b034c88605135c3c581cd73e421f548786c1cfe857045990400423b228e9147685b64323219f919fc8cff4340219c419cc06740675819e80d0a068c069381a601a6e06a006bf8367c1b5c0682034481a580da8069210c0a1a987cd60526450b0285c11ee8c9b4e188f9bd7c1288971e1b287280a52091f425402558095404b407372119848ce9d1c4206218b0172e087e142286648735a2b7c459690682c630400423b228e90b6c851e19ed017012cd885d905d701760127e040c5f2c012e449b0b0e142fc02b7d165c11d91474864647ffa28a81456044a047ba326d099c8440059f825ec09108cb64230a30dc15de1b7a541902b7c615039fe08008476451d228ed0b6c864647ffa2978135c0e6b5f04a147814540a2b1f0a219f919fc8cff4338833980ce8067a03428349c1afe0d9f034481a580d242181447ba326d788233da022002cfc12d485c04244224fc0bb0045c0206223ad08940466109d0400423b2f8290d2086914338833980d0a0696138308f79e52218a851d2f2bd142c0a171efe0f8010ce206901e64a18a8200211d90d0a06987a370400423b216d90cfc8cfe467fa19c419cc0674034281a603862067803490860511eebc36444b82558095404b41311a74710818846605cd021f8728220da08ec8a3a451da19191ffe867043392339d19d486764338833980ce80ceb0677019f80d200d2b0352034680d3206a1068701b441a760d860f0d84bf01cfe85701ed2857e9142c0a17047ba326d0b540cbf1edb839ad135c8b321476a18a5e192225c439404a8048fa11511cdc8466025f08b31133c852803010919d18dc23364c6f0476451d21919191c8512028f0f62c1cd6a18a4515028ac73a41d1c447ba326d0bac33b9465588cd80bf006104e85072e11954a326585a0726851da26b987f423b9191cbc904282014140a0c075807b703ddc0f3c8f5f42f702cac2aec0f66451d228ed7a5a0f2744d70f4d87a9a851e051f811d90b6c864647ffaf50d0cfc8cfe467fa1a010ce20ce6033a033ac0d0a0d2706bb0367c0d2c2181435f0cf683a388baf05d707bc07a6e07b1456d8110861f6af9a42da255c40b1808ef06638b5687ffaf51c7a8cb05f42d902b5d1764f5143384f5090ce2067e0f0dbd3b851d21a147a5eaab8450b0285c7a743d370f630fff42ce02b6d7d0c15c1d93c1a410d248671033a019c00d0a0cff187022b5dd93c100108ec8a3a44c70f2f50a44051e050b0285c7a2c86904349219c40ce80670034281a6019fe08f7444b8115110fc04be2aa50476432323ffd4314bcfd4338219c919ce86710673019d078648d1a068701b44095004a9047ba326d0f4c889702d50247d08cc1db013cf0400423b216d979a6867e467f219c419cc0685034601a601a6e06a006bf870c40cf008f75e1b28728112e04a804ab012a8096807a6448fa74710818846605cd020a810fc083644f3a11700dfc8dfe46db01b701bbc06fc06db9cf68200211d979928671034281a6011eebc36444b812a9e21c10010b6c8d2b1e1922558095404b40e8e21031172e087e0e6f8454851d2f2c1147e12fc50b6057e81b3e86d050da219c419cc0d2b034cbc589e53828e90a4ca16c0afd01a9143148671034c3c4b851d2289879221e9a0800847642db2f24c0818844a02550115112d484400250025e811ee9d1c434322eb819cc7466127e087e50890c6f756504764477228e914768c8e5df681e811f4e07d1075d0f1650bc8296550c0a38a91c568716433a036d80db80dbb067f834380da2072a037701ba81c9e12fc08418f1750a500a5704d703cad3c36218a47cdaaea842d88a26051501ea111eea51244838110019560906422a29e146554dca91ffe8ada17c2322b85933c1f8200216d9786c89560255012d03a38840c45cba3238467891f8200296c8471a767a08008a3a42932f0d95570240c4255013200818887e08a9095604c788cb8e8e411d90d2086914338833980d0a0689182188f782002ce3512d4844a27213c2e44b5211280940ceb608008a3a42db21a400d48218a44b5214990940093f050b0747108188bae3a310897133f3bcc02280efd8782e3e6e1c8c8db603933c0e841d198e851da3ffd77e62f82456d0dca914bc0528052b8100511dc8c8e4dac8a8a129bc0e464723a39291b6c06dc06df0376c0df4072c06fd039580dc429ad14b6021b91954884f134425d087ffa2b6c5f0487264727a36d81b760e46038b2a2882f702cac76263be843b53ba98200a23b914748a3b47ffa6d4908b2045a03aa2ef3011d6852c052f0a1601d7ebbd3451f8148860be85b2056bb28787ffa2b7c778aa2cb456d841a046021d7a1b948dcf46db01b801c5407260725a27d851daef000ebca2cc452f32ad851da3ffd3c36b8af0221016700cfc8680587da19c419d6058c034281af854461b590ab8816d111d6a4551ca4829782c623a9a16dc8c8e430c3b2887ff01fb80e900ece077f81ee00f9007e403f503f790fa48b2b1d8d06d4931ce0b6e42f482f682e5428e916dc8ffe04dd013e40a10093e1db3a17904302896e433a085b11a1c0a3f1dbd01fb80e900ece077f81f200fd40fde43e9217a417b463a276ee878442f70eeb851daeda80fa20f5f039f0edb5135c372a47ffa2b69ba3c11d91474b5e71e5705ee07cd03a69c9c423b914768c8e47ff0ed010b30059902cd02cd80e880ec6077b81f101f8c07e447e7023ec08fc0c9e03f42337c0a0033731ce203e7d15be0fff42280ed0d15b60fab597c8e7b41f6e853c197c13299ccc0e90066383eae14768ffe1d9321ce80eb00ee603d703db80f708f7707bd2337c0a0039c407afa2cac15be3b27451da26b81e4e959e1d74230dc43b26dea45304ca61ffc3b1903f701d201d9c0eff03e401fa81fbc87d2459586d493976990616dcbb1242e302e381d1c07d1456fb9748200a28ed16dcbab11d45a12701274093b078301e1119be050019b98e7101dd68b2b056f810011ffebac7456d83bb975c830a80645a30dc75d0959e03b7258c51c768db6037c0ad2d39c48512022405641557015a7422a2255d7c1ca18d2ba606740e34bac9851da32390a500a5704d701db92b3c39ff076fa1de1759c8c370dbd239191c8e8db6036e01bf80e4c0e56027a2a370addca18d2bae95d3033a0255812dcb9d23a390a3b5ba3ae66074800eee5d5fa26b873541dba615031c84645a33f919feaab8461b833980ce80d3e03490a18d7284e4ea713aa5d208028a3b45b7229ac0a6c0f9707cd2337c0a003a8c051da323966e639c403df22cac0a9887064707a1c211b6c0dbb06df01c981c7c0e4a0645aea401e5489ae030a2309d196e59e62b3c39ff07a7ae2803e0c2b7c3df4ea1915ae0adf039f0e661cd8428ed16dc8c8e5d3ba18600c320e9703b501fc119be24924723236d80db413291f4f04014477228ed1ffeba55422c81168116e08fe023e03b5d19be050019b98e7101d748b2b1ccea2b6c0ebcba58452f026b811d68ea646e5256781b6c39ff07150479075fcca98446839ed1d7f04014477228ed744e8876043b821e81d348cdf02800cdcc7388073e459583ffd74888ada73310fff5d1f839fd15b638af72b50a3b45b728afd135c0e6b4acf0e7fc1cdc874159be056c00a7838a042a6239191c8e8a8a06db01b701c540ddf038c8172951bcc1361ffeb9c559b98e71015b60ada1d0f8c9e5b95428ed14bc0a5f02940295c14b609ae1d0081f511f368f2b4acf0e7fc0f5087ce4595048042b6038a047232391d1c968db6036e01b801bb40e5606e78db5051b898da73fc33bb276339cd73b939ef5cee2e7b50d2086914338833981a6e0d3e1cf8826d82ba68aef09c5159e191d87969c9f8c8ec7d5411d973b886904348a1a4942d886710673019d00d0a068c06cf81a241af62585047ba1101ca04100112d49c6904b7274710c4239d2433a034fc44eea18e1474869406970352c67b4149a147486464348285b12ba68671051581880b324e661cd8c28e9147e12fc50b60367d0da286d24e34825b90ce206740675874711a56069e069d034a83626a274136d399e051dadd1d6e5489ae19b983cad5280867e467f233fd557086710673019d01a4e069603490cf69c4e4c17c08a0396502c90e5ac72e8e61e14748508049f0dd1d66e6315b433f233f919feaab84338833980ce80d37069f01a4838d2e5e61476b97c43af23b5d66ca8cdf02800707d654c89ae122f0ea691a50e5e036a41f6a362e747214748508049f0cdcd9b2c28ed16dc8c8e45f5817d81d960fda466f867f8308424f84e9e9cde033a033fc1a1cc382715e0aba72b528a344870fff458d02c6c2f1e887f022086cd04708e4f672980a3a4284024f83c369b6a42210598d557084ca051504d2c27b814c72a03064647ffa1679c5a41108289e531e14748508049f0e4e947e489d712d5045c11d708bb71350a3b466fa21b8beaaa09d2b70cf9e14748508259905e405eb817b80b240b6e46472e4790c300619030d01da80fe0b5221c948fbe82a2058a8994a2a580a9406da46dba36d80db80e1e0389015f908e2162a080288ee46472e43908b208b7076583b5d202eb522071523afd1b6c0e1e039002a58c5b428ed16dc8c8e47ffa81ad17d605f605f702fbc1fae0fda5a9103ee971da0adf0994a2a5810d60867036d236d81b8c0dde06f701c281c76094f06132296813143747456d86b447d7428e91476864644d701e6543680508049f056784314a91f451587168ae9c3ff80a64073c075b01dd01eb60f8607c583e3d0f9433d1458b8426871a2a06b1ef70f7b47ffae2f00f988b1b03e0228ed718c114a452d82b7d93cc2b5c14768fff456d83df90a78389b452f014a014b6cb2e14768fff466f817b80a00114a456b82b6d9d74326d147485080db52e25cf0dc100108ec8d9f4368a36990ce206740677019f819ce0d0f0455a4c6008acb72011ef15be191d05a20223055c8df10c8a8e349d1c98d8b3a5851d23ffd0a1294661456aae21574dcaa191c86f8039328f58200211d91ffe9c2b047ba16d1089215c00d790a3b4313013f8645c30f84e34108854343ffd15b6c2460e64c3ca0b6c8646462d831781936861c0b8105442ca50c8e4655272e0b29416d94d3a191a31fa153270da28ea16dc85ea05ed85ca832323ffd16d691de16d504d66f710a3a47872135921dc1b39907423b914748ffe07ffae0cc265286da46dd21b791b6c0dbb06df010b0086c0dca0376037780df806ea0727837dc11d6b834446d823780cd4100713208241909b80f5647ed83a3c0ecc0efe07b783e3c1f8e07e907ef23c79139c84e8427c0125809ac06291858a72a81f5e8adb1bdc1b699c123814854584ca516dc86da46dfa36d80dc0054806e5038781c5e08eb42e522c380c5215fa701e04360994a10c010ce06da4ecc24a881b6c23d1140981c180e38307a02a6229ed09dc3ff80fd4380f6fd1062802d08afe851da2db9191c93294218010d8152e0549036d236dd1b7486de46dfa36d80db80dbb06df01b801b9406fc038101bc41c6c06ea0727837dc1c5e08eb4d6c2237809b804e84314018a4195485ca451b0333c0ccc534611dc8a3b45b723239265284300435810d80db48db746dd21b791b7e8db6036e036ec1b7c06e006e501bb01bbc06fc038101b900e1806ea03848393c1bee0e2f0475a6b6111b608de048321370139c84e84314018a4195485ca5858a28d8199e0a8b0e550227cb25c5d986f5e968c43382c2450ce21539033f05a6045546d952a72169866fb08ee45b724ca510ce0436036d236e90dbc8db606dd836f81b9406ec06ef01bf00e0c06ea06fb823ad0a9888db046f0241909b81caa0e8389ce8994a10c02544a0621ffc1f4a197e74da14748ffe07ffa2b6815b607d103c523dec1dd407d007af03e781cf6075c03e921f511f4c0f9b4df0027d9b4bc531c2da4323911d69c0b06e5232a91b6c063a4acd08ab52271af0837421ba91bae8db606dd81b801c7607163c390c8e46e52372d1b6c06dc072b09a69b03c23b914768a5a0297014c0200e872647272393d0e528db6036e036ec0dc00dca037601bb80e1807120391036e81bae373c1b6a04210e05c11d91474850810c0a24f80ce8096e4b7b233fc1a1c292242d904014477228ed118c0464023882419082885ac042782a384d108ad6489b02c590a300c0f18ef0db6618507be075d03e9c1f3e370c07cda28ed6e3807d4466fb71e8224821fc20646fa05f08c15e14748fff43360dc4147088d7f4338819f815b61318022b221fcd9a4d489b8749a7837443ffd15b66da611dc8a3b42a702b786d2e866a0295029680a5c0530066f8336c200e87d44393239391c9e87284394a36d80db80dbb06df01b801b9406ec06f701bf01c7606ee037c836e81bec06f606eb8dab80974274f433a033fc1a1c0694069701a686da635221af221f39162e36d404832236c0b581c0b424a2119133541689483c23b90bc8238446bfa36190ce20cee0348019d86d6e0f2b425c83058353484d144d3217e04af684a8044f0918412bc309c448321e8109b8049e023109ce823b228e94e12851e050b023dd112e0454443f33a38200a23b90c0036a842f206a69b4dcd4880f9cb69e0795a3059b51493292dfc10050b201bcb150084148200a23b9131c265d42230222c6d16241a14748a3b47ffad3ed0c78066c1ab28d765141e0a560296025ddb44c10514cd49a221474a74f433a033fc1a1c069406970352c0da20daa02932d8150bc835221af221f39162e366d4374a1ba91bae86dc06dd81b801cb40716039484e95b15c28e916dc8fff5b21a1c991c9c8e4f46db01b701b760dca06ff81c081c760df60d6c026dc0f40893e04b7273780d20b0e04338816c40b60364d061323058177e0f2b547a2a9b8323217e050b29ae71230a241c193684b944cb01988e82c2db9191cb62b45fd82ff84afc8caa42a30178016ae26b8535aa2aac0aac072c472da36d81b760dca03810389835b00b1642389af9851d219196c428db6071d83099389e8c160655873a8795c100516dc86f006f501be00974360f0795a305809a295ee0e3d230990bc204b2420e038f911bc676214748646464722898145607a8464da32ac1954863a38b10476451d2a08450302301471da38f91c7e8db606dd836f81bd406f8071501c980e5806e60382012e86bc4352203e72d791162e13a50d6c066140f408f2b449f028981454257711ef26c4135f273b91c2235fd1b0c8671067701a400cec346513848f2b851da25dc4e9e8674067f834380d280d2e06a581b446b7828211180a420c1c768e3f46db036f81bd406f80382014c513f604fc1ac5a1e810f50a384524033e3851da2db90bc8352203e72d62c6b3a860c05fd82ff84afc85e11554028e9147686464647232a9197e0c9b450b814994d5a10830298a1c090e088db606df076b01c7ed63214748a3b5ab9014c5210686e846eba971c1b6c06e003d0238ec0e520508061321499182c341e1e570476451d228ed0c8c89fb027e01e810f508508049f0567851d6a176425c8289c0a2806914df0a130111ee8c9b46730195809080d3e13950b6e470321c114c4286dc06df016841cac0e3f065f23099189c0bbf4afd0a3b428902938149e0529023b228e90c8c8c8e53a7a19d01a1c0d4b06bd81b440a4c8508050b0285c0f4088f7464da2458197e354143742375d50428db60370017900e5407291a91032a943a21f3a11dc89065a900ae750d2086914693219c419cc0ceb0365036786a4407ce50b5abaf5119605a2058b82e584afc8c0f12b00c210184c871e471f21b701b760dda037328ed87ffa2c6d09c41005191c8fff42f208e115030230146bfa38ed0e3c867106db01b701b34071a0393037681c2c0e56065529a6817fc0b4703e7299f0197c8b1b020a230dc189e064052bf218b00c5c0c0f05478ce903d4428ed0fa8a5dd1359825dc68a634971a5221448149e34ef42f22b9c940c08c051c76871e46db01b700df40e2a03930371c1bb40dfa0382838580e280e5605b721140490a07ce5a5b81e8169780f2b50c52d3340f50b4c8425482fec613885ca425001758e8e423b914768c8e428c814612dec1ea109b804a9184e21278139c89cf4463811880c480c4b053f26308477228ed191c8a36028d25bd820021005147485b6449f0142038d2159044b7257e83a3885cc0ad3a11780818883f04ab8105160f01ea21476b45b1180a38ed1b6c0dea037c0d26113f404fe03d42cf8c3d04704051dc28ed14ac0a4e1a2d8c2a046028e3b438f236d80db80dea037c038a80e4c072c0390812e868ca0f2b50c522db968d8347603d02cf8c127c1c6903d4225a93a3884a805cb0c1b42e5423b914768c8e42870286c195489064304894c04a54742216dc902705fd82ff80b94a537120f253b8477228ed182c1c7455a5a227809500906584e2286cb174179052ca84b650c5038ad0e2c84a819f60f2b851da1a410d22869250f8019c419cc0674033801a140d180d2706cf81a240d2c0cff06a5835ec25f8341142f20a595179c0e2a4715a1c591b6c06dc06dd838ec0e5406f1037c837ac1c9e04ba08418c38168288a0f0527085b1683c0f2b425c8305809a295ee0e45a12c90bf025fa123087a0823b228e90c8c8a2b05150326d11ee8cab19dca17e0e27c28ed0a62851257670a3b47ffa8c051c76871e46db01b701bd40726072b012e8581eaf824841892140f9c858c19fe014c55754051242d90400423b228ed1ffe8a0f0527085b14b0a08f7459d876794b64044802062c3f808943cae0db80dbb037c837ac0974ad2e0b6c896e425b2128931fc12e8127c159e184e23cad0950ad2e1ffeb3871f371c84195505b645cd88cb95cac25aa0eec85701dd51c1f18670c57d906414c80e780eb603ba03d6c0f840f8607c581f2821360f7b503588d281476b3b4429404b911ffe8adb19dd8f7e865522ff8308416480a88cb0e14748a1602200c3856750149a25c88fff456d8c5807bf428ed0a00c43664763dfa1474867e03520739d62ba1152099411520a7818fd058f132a84af8bc78200210310954ce361ffe8ada617705b64323219c119ce86764338819d019dc0d9a036883618470806424320a187818749a2a0c3c170212d4899a44bd012f0557011521ffe9e1b456db056878b23c6c1e3e07500db43057829e0151065a4153261a09d3e1476a3ec452db2ac851da13f80c4c28a14645a295d84f419c119d495fa4338833ac0d20069e0e73a34ecd8bc3b280ea28ea643aa25678755c28ed667089ee052d814b866a621f019a68a06026528a3a47ffa3b281dae866c18740c33862bec6fa14768b1702800cd3447d82818654708ee451da32390b320b3603f101f981e3487e858b5a19f919fe8671033a013f013f60d7f034901ea50f42a384585108ee451da32391ffeb2da42cc016640b340b36076301f880fcc047e064f019401e34b31c43350337c0fd0b31f458b82c6c1f6e854465d930e818670c57d915428e91ffeb2f9198881fa10cd830e818670c57c64568674641d0a3a451da3ffd0c78316244d703cbd5280b05f02a2019f919fc8680587d892640ce20ce6067581ea50d0a06b9035f027bc4d46c3b2162ecbca10ce06da46db037180e14088e0ab50fff42a20cb900fd08b1b07dba14f00a988e0e436e038581c3e07210d760559851da4ca508600db7514c21b70135c06e4038614d08dad0706851daca59162e32a11953229780a5032b26597070647072383d1b6c06dc06dd838a89dac100511dc85441961a116408b432a2481508eb85b7272ec265286da46dba36fd1b6c06dc037001c181c760e5a071781531274a0a7a081986108200a23b964768459022d0a88c475c1c192c9c4d460a88054c4383259389ddca06047d823f80994a5944b3ac100511dc8a3b42980401d0e4c8db606e5072ed08b2045a11d70a3a47ffaca150cd4066c051f814880a48328b5943ac9e851dcca2160be876964770fdf60bf226e02c9231698740c33862be322b433a028ed64d2326d19370c9e164f289ae64c1281826530a3b59268115910f6327018c2a336c19bcc87e14768a5f64c731a814750eca03b481d45641c3b5e14768cdf191da3b280ed2315742940295c135cc96e0b6c864645f302f9c17d4c38a64a6875147532c83852808ed7587d8c90075fcc8ec649a324e59070a5003ce4a5007854c3ec648eb20e078ba14f00b286aa61f7e853c02ca0151039dc854c4b1b06da829e02c9c0a8830cc09dd854c920e82cac39761329436d236fd25e011cd06db01b801c7607200723038bc46121842151415a61a1cb0aa64448cff433a010d8642087e859070f1a940c12f7822b221ec086c0c8e590cac83d147487e858d28f1a8dad023b9191c870a190821660166c0fb7429e055a8647272ec655428e913ecb56e11dc8b6e46472c7d10a0a0a0e077301eb81eec0f7707afa15c0621e0f66429e01510163c054c43832383d1b6c0dbb0715038f8a6c42b7816dc8c8e58eb22e3c0b900c2a030c018681d2e076a07d3a3ffd63b28680587d833ac1f7c86be058f014f00a880b6b42a622cdc1c1ca4630af919fe0b188a50079bc100516dcb1be424e024e81dee07820775ac72161f60778458f014f00a88c6ca1156844814a001db92c629b6639c50a3b44ff04b883792c2986f3c100516dcb1a44535814d80f880f9603df2c6bd61f607c1458f015310e0cb0a61c1f08ab42240c381528030b0479522d2d23043c7d1fbe89f6392909f66231318507cf8a0844602b0a8071da38fd1b6c0dbe039301c100e7c0eba08418c42c1f4c0a3a43c52bcd913dc09f6027c827bc0fa887a043d429845181e0c6e12f621891249423b962ae3178424103a5847d823d11180ac2a01c768db6071501c998aac23b9191cb16042cc82cd80fcc3165021b03c6962d68cff433a0b56d8b1422ad528004480797a3058621058c61474b16244fb188283f42c41c994c8f44994c3669585a1b3a12fc149a61c223de080088ab422b2225949e41da589c42c78b28c100511dc9329443b021dc10f43142074d2c5200e828436039a2c4fd88c42db90b28053c02a6268191514417a147685000595a2bf851d227b813ec04f9074d21cd9165689f6080288ee422c822dc090023015854038ed0e3c8db6036e038a80e4c0e1f07ffa10d80ea2b117188e216500a782485057d215f91dae8b37061b8589d411c28ed1d7ea462076ba8e1109c428e913dc09f6027c83b5d0ea88b2b459923d125ef30fb62051b5d617713294595a29883e803d7c1f3ec3d6264c15aa0db4a50846db0303c1c76309e11568448187f0a500793c3058134c9b66184f0fff433f21a010ce20ceb035f1c9697f303e9861e08adf133812f7982b83e6d15bc267037890b6b58608b6a869f233986cdc35fd0d828671033a01af01a1c9b1661b21e62271e28ea08ec8456492da1001115684564224a93c851d291785280867e467f219c419cc1d03434b138f833a033fc455c1a41585a1a4a191c8e2a4715a1c591b6c06dc06dd81ca81cb40e4f56bd0dca11d712105f1f0fff45b5a2da916740b3b4c4d0fff45b5a2da90b50c2ca19ce900848ff0b9b138d0db60e310624191705a9264b26ae08030fff4342a343d0ce20cee035e0369825f82daa1c8c872446db036ec0e4c0e3e4d690c8e438881c982cf432aa1c8e94c809d50a3a44d5096a834821a490ce2067403428367c1af6912a187c0c3b4f9106704673a19c40ce806bc068701b45225436dd1b7486dc06dd81be41bd663fa191c86da46dd236d81b76072a0727832a91476850e28a70629031406018477228ed191c8a4e0294814640a300caa448322ff933e423784f3c23b914768c8e58328621538d888da031c9c66851da32390a1c0a1b0655218e4ee1428e91ffe8cd6066b828fc0a4405245e5f0b2a54311321433f21a010ce20ceb03428367d41341f08972428ed145e6f6217f672360cfc86804338833ac0d0a0d9f035f02b7848943e6e088012221c5e86e006df9bc487ffa3ba81ef62fe617d281f395f468b1a023b228ed0c8c8c8e47ffa10b010d41bc4442f821980db48db746dd236fd1b6c06dc06dd81b801b8c0dca0376037b80e040e3b072d01ba81bd60e4f07178420c2c2c2fe842a70bf89166e059e059f02d7860022fc004478be990cfc867103428367c11ee8c9b448b032fc501a8caa446301440debc11d91474864646472283c0a3c2fa6433f219c40d0a0d9f047ba326d122c0cbf1406a32a9118c048a4475a223d08cc2acc1311a225cc7c43e6d15bc8c8a200e8e4f46dd836e8de24bea80ae8040047ffaa8600fa8afa64221019f919fc868043388339819d6068506ab8367c0d12068e034b01aa01ab606d4035f016d126820a9a098201551154cafa145fb029dd0830122214768c8e57dba2938143e0caa430482d5c262a624214748a3b4647214c53c368512155c213e009f407a843d021464559832aa5f440a3a57d32285d7d0c10b0990c3ffd16362a180fa90a1614750fff433f21a010ce20ceb0e1881af82da411d91ffe867e43402aae10ce20ceb034281af811ee891e0b69047647ffa19f90d00aab84338833ac0d0a06be047ba24785b542c5d6ddc1058206411d914748a3b464723ffd12cc2f3642940295c14b609ae0795a91785280867e467fa1a010ce20674067581a141a6e0d7f06cf81a484302a74f035f04bf00fa8af5346558285c1954aab845150289811ee87a8448382cfc18d60b6b458b832291c8c8db64c6d0a3a45b721919191c8fff464da32fc14560caa555c2a10c142c07a04e188189016d485b4458b82cdc19168e464723a36d80db80e2a038d03958197c8bfa57d90a3a47ffabcb919ac0cd7051f8148855708ace14748fff56dc22c5c5b7607d4458d02c6c0f9cae9a434821a450d248d264338833980ce80ceb0338019e80d0a0d27069b835fc1b3e0696069f01aa00d720d87036501b5019fe0d4b06bd8367847082ed40f0d8bbc95dfe8c3b0285031fd138c95d34276216c823b228e90c8c8fff464dabbcc0b68a4e102d0226d80a12048509c52e3b38630476451d219195dd02ebd46478285c42d888ab448da933823b219191ffeaedd02da2b95411eeae3b064da18700bf493560800aed702d024de149b6882e0a7504764487896f10b6411d91474864647ffabaf15d8684a2176222cf80b3c08f7464da9f200a2c0c7f4270052697608fff87ffabb00385616d21ffe859e025009f217524100108ec85b6432323ffd1f36aea0449f810315c982ea30250017015d4a8b3f032d032b811eea16c463fa1230123605dc109d24d103110c7f84dd022ad08946b3a08ec8fff42da2b95411eeae3b52670400423b23ffd5c6a2e7d11c206c09096c893f173f810310ce08ce74338819d00cfc06a4035e034380b68ae55047bab8ec094005b642e0212b10d1c16d912b44efa08ec8a3a432323ffd1afe86c04360a36190ce20ce6033a033b80cfc06810344034ac0d4806bc06d3833d81aac0d0e034a01b440cec05b4572a823dd5c760c9b4286014990800ae5304b52b9300818888602602263c25cc11d9091c22ae080093904200210085c9804b645e52e4b8b438400823b23ffd096c8c7e1721823dd0b52054149a90a3a43232b8ec1936850c065b225fc127c9e9608ec8a3a43232331c0a4c848608ad0400423b228e90c8c8ffe07ffa2d785b7a2e0842010b8315c2404b651c222f2c1afe86c14338819d01a5606a406c581a500da22e140d9a2243c121c0b3f02932326d0bf80a2b27f30fff459f1b3482db22568096813be46bfa19c519fc6c091afe8671033f168a8200211d914748fff56e7a35fd0d8086c146c3219c419cc06740677033bc0d020d2b03520353c0d700d1f06d781a500da206760206224fc12d4896e4b3602f2c0c7c2de4459f0b77d11eea4ee4b670476451d219190a7224ec49fb0476451d219191ffe8b3e02cf023dd08c00c9b428b01991110e083642a881309099212e60800a3840d81212d9127e040c4338219c40d920d9a0250016d90c8c85c045dd031fd195c093e0c450d0e433a274f851da18f00a00aa6a14768fff56d021a151a1c8671033a01a400d780d9a036082dad16d4ad5b03ea21400581e9c2505a782d381f369325056f092143e743ffd5b368671033f01af0901c100114768fff4338019e81a0e068c068f034dc0d4006a20358835a81afe0d8f06cf8b0a90ce80679068301a481a7e06a9035a01b385ab607d442800b03d5ac2ac50161ea10085ae00b6b435f233ac0d0012ef02db2b4440b8084a02d150400423b23ffd48d8048505b5223dd117e86be446782bac19d60b06434001090455c100159a207a844db0b3fc5aa810320b6ca3840d812a08d0c8284b642e8263e8200216d90c8c8fff431e0b03d5a72096a44b7259b0109408470213017010b980b9a027201e81492807ce457ba91b016740b3b02c22326d0cc4988e080085b647ffab49948d80b6a435f233ac0d002d2716960170117368cf20b6c895a02a0012d9175e16125a381002080085b647ffa2dad0d7c8ceb03400b4600b80ad11442308ab851d21110142c12220b6c85d002e88128815ee07a0524a07ce823b228e90b6c864647ffa25680a8004b6442722ebc0b088b4f05a7023dd1936850c11bfa11285174100108042cd703ea2b03d59c0093f023b228e90b6c864647ffa25a912dc966c04ada17010b980b9a027201e81492807ce457ba724016740b3b064da23dd0a2c0897123f047647ffa11a9169e091705b521af919d60680115705b651c206c090c8284b644a3263e820023ffd58de040c566182dad16d4a44a0e4803e6d0f9c8ade124289d3c3ea428ed1af48d7e4673033b80da80d4e165b01f510a002cb35607a11a0b2548e103604894640d50a3b42db218f00a002c0f5643013682aaa0f2b5653a25184b4a170208ec8a3a42db2191912dc966c02e022e5c0b980b9a164b214780a280a27064da23dd49d832da14748a3b4323232390a4c84f04507818c019368cab032d032a915ee0a3603e722ca9556411d9147485b647ff012845850896a4b36012a40b8085cc04e5213910a3c050902850276811ee9c310e7d2161129d485600c0d0400423b228ed0b6c8fff42010255c12d484b645cd88e100b8087d442ec02ebc0a002c0f423482c1d0b0884f142b9291b049a804da44df02dad11ee8af7435f2924053b428ed1ffeac3303ea21400581eac3d42348255c588aac290d2505b644b5212d9173605c045d7813c509bc136a08008fff420621058586e8b4f2c73047647ffa23dd090a92360800a3841327025b9096c882f36490671033a01a141af69b160ce891da0b6c896e425b289210944a4de14748a3b46472b03d148c04f904f78ae310f4087a8452702c9818de051911b6232a952ca8624071526c94322428ed37c02b8c4289029380a522be314b28b015164c537a57da2c014703a36ed2284afe81e568b26154d0a0c857dc24841f370a3b451781ea1489e8e464723a36d80db829fb037d037e851b41e825064ab7a15aeacf20b9485b642eb018d8181e05460e8e22f1d17364e461c548e2b438b238b91c5e8db6036e036ec1b7c06e006e501bb00df80702071d839180e5406f1037c81c040e180e5a0375037ac0e120df706df8ae6115ae2bb4047723239459a86144613a333c19548bfe065b82a6c190e8c6f02c3016140ad08c160249051c82f203ffd15b60f9b55cea1a4142d8867103428367c08ec88ee451d21919191c8508050b828580f408c9b447ba32fc122c96f61476a17610c501ea1145e3cae572285e405e702c9853b4a911155a0f2b8e4d81f39164c1b5914f907a095c221ba10dd48db606dd839180e2c2965489f2b4a42f202f3852ca8e2a4715a1c591c5c8db6036e036ec1b7c0dca038101bc40df20dfe0389039681bd60df703870479808582b5d03e722c7c21061c1754b90a61452c40a0f026e01e81522e0f2b555ba91f946e296d82ba02b9c164c10830e0baa5c851d00a0f03d4213700f40a91714cc2aadd5188195e025d012c8182c134614748fff558381258566a842c159ea2b5c164c1083151186d6456765a4256722455388d2aa24507aa8185931b5987ffa2b6c46023e6e147487a0427c82c98191caa231592a38a91b6c07020390039182ce40c8b462ba32e9584c45311c8c872446db036ec1bd406f8037d01bf80e580e07071f0711915ae042c051daac25141e052c158703cad2b3c29720f5128c4025d0ab7552e42a6a0f510a3b55220531851d22c7c2146154d0899aa28554460e464723a1c9115ae0db6036e036ec0de006fa037f01cb01bf40e07156681e81136e04f908f3010b055a8898e060b0184555c405f80e3a224f80a1004480d8008ab85b7232392be41bcf0c230ade1f370b6e50b60564153489c6902540747109a28b9620310f2b5565056782b2087a84254031bcdf84420d45b42ffc3968184608ec88ee451d23cad556e8a260515017580c6c07a84df8227a9095004700defa24190ce209072c27296b14750a3a4795aa4ed54dc28e91476851205270a4500f4084f90284291f851da705c554410b6439321ca51b6c06e003810375ce08428ed1c8c872446db036ec0dd00e0738210a260f510a3b464722bfc532c07ce54ed0a88c548a8a0f0296029385430078a5540a38a90e2c9b5906db036ec0e400e4607278322d2ce40cba18af0a3a522a8537854b68e464392236d81b7606fa037f0386c0e22072603960381c52e40ae7147401ea10f40a917026b0a7ed14748b6e451f8289852740f2b5462024f838d2217644b52747109500b96080c1dac851d22db919168c8a5514031bc0c6c07a0548b81ea10b948ba70308a135854968a26548d216c0afd0a4641156a9fe060b0f2b9520228ed0a5210834e0b94de851daa8e0382e053143812381d1b6c0dbb45850512151226d6429bc2a2847232391d1b6c06dc036d01be80e000e1b0388837e815cea6da16dc8c8b46452312c82fca8703d0437291b9e8db60370038a80e4c0e4b22990a3a550c01e2909aca842378886da46dd236fd1b6c0dbb0370038ecdb0428e909f20a3a4284024f853f6216c03d4225b92cd808de0e8e223ad0c42045c2b4f0401441d020dc263410010952044a35c10400451d21420127c216c0afd0a4642d14241f08190400451d238a90e2c8db606dd81c801c8c0e4f0b390322d19148c37062ba31bc195607a84284024f842d815fa0ad3a566c2d1489d614748a3b42f20561152ca8e2a4715a1c591c5c8e2f46db01b701b760dbe0370037280df8070206ff01c040e240e5a03750393c1bee070e06df8420c15ce04d614d1a1448149c29b603d0213e54d3c100511dc8a3b54d681051085028f34475a1468814410050838083a0475a273911bc1372147487a04284024f921fc28e9382e8a0f14b90a3a0522e07a843d02a661147e293a42ed216c0afd2248851d215d052c8058e43c5235b91ade8671033a033fc09ac04564455aa5881e56844a044ba8a9851da23281436297954b2a38a90e2c8db606dd837280e0406ea35b108ee4aa68479029bc108411d70c6f046f09ea86378237813d488eb44e589b78655231a935ac19f90d00867106758367c0d4c561a25482dba17bc120137890b6e54a4a2f58179c05ca4715238ad0e2c8e2f46db01b701b7606e006e501bb00e04072a037881be41cb406ea06f58393c1b7e10835223154d0899a91541c8c8db603930a295458419d019fe0400422b222ad0894087e08190c6f4d790a3a428a0289d499c19d909580cee06c305c0823b23ffd0d2086924338819d00d0a0d76067f835ec11ee88ab422b22438515285b4444b0b568220022ad123623de080095fa10b6025b9096c84a1464f0a3a4aff8fff851d227bc09f23cea0c4c08ca12d186448477228ed191ca9060298a28d80a340caa448322d18118ca3b608028a3b4527065780828841c0475a23b914768c8e54678236c11bc04ba0483212c80a20216d195508de4a3904014237010a80b10858a4637a6768200a663c245428e90a10216c42ed08ee451da3239149c0a1b02870a2f1120c8caa446d91558200a20e825341684188e7d7a11dc8a3b4647214c546d80a36028d0137019548906423126988477228ed191ca8c44527028d80a340caa44832311c17fe4e4a11dc8a3b4647214c5143c0a1f048326c7c655423b914768c8e4298a286c0a1c7192147686260d6c2232849280a4e2d170c16488306da46dd236d81b760e460727914c8200211d90ce0068545810ade1180a8b3522ac5410350ca18008a008ee46472a1cd0b30059a059b0327812ee0f9f5446857740c288c275438a36d81c3c071c143486018200a14f050f68db607150a1fd0e3c86dc06e3838581c3e055a457d220dd33941851184ea1d84997108f8200a1c180e140e1e0e5e8156915f4841e0829220a49948f5f85b721c441c5411334723a1b701c3e286645b722e9c0ba8581e0b9485e205e314d5869d034fcae6c3058613c1b691b7e8db60370038ec1c8c0e2f2a0511db191d04014477222d8299a1d5211dc8c8e42cc016680f42862648cd040145b7229ac0a6c0f3f42a6218980e1094cf191704c90985202b12d50a3a42db214202b20a83a50b602558431485cc0b810a3a4acf024f80a1009b60293227193632352a505c86be467581a01413c3ffd50540adb0adb244a8342a19c40cfc1be82c6b06be48950fff456da816836081b3940a41ba10dd48dd746db036ec0dc00e3b038b01ca4e23436e936c64afe389a1bfe11c2064286dd26d8ce20c28e91ffc099a540584ce8200a4220477428ac302c28e9142e0bf7196d0eee4df00a00c4f483bae14748fff424b09f784f880476451d216d90c8c8fff53ed05a310ce086724673a19d90ce20ce6033a033b80d4806bc06cd035180da20d860321219050b808c5a062f8326d3e428caf065701499123c2d9e47088d864677019d8b4649f100b6c968c442d819c119ce86764338819d019dc06810344036680da20d860321219054f6217020b6c864646bf8367d34545a310c8c8fff43382339d0ce20674035201ae00d780d9a0368819090c82861c030f0326d49a2066116cf05b643232255818b405da097527461195e0c3a061d832b80880046109110400423b228e914768fff53c221350135c076e424b09d3d4d7c26c4433a08e1117940cff0687034b81b0c9d420677019d84e128a16047ba225c08a8897e043f08c9c4b541121311428e91354274f433a034380d280d2e06a5845cc4d7c27781362273b851da179047088bca06c32750819dc067613b309d4d0a60108343742375d1b6c06e0071d81ca535a4100108ec8a3a451da27ec09f80ede476fa1420127c159e0293225a909720a2704ab8130111ee88860819271f03b7230584e7e9d360d82238443030a3b535f09ced0bc823844b18a1b051c76867406db034380df026db452704d1851da14a8200e9a7c09a30476451d216d90c8ca1815035092c042ec1f2c033a07b301a8e0d4b035d01b440b80a69506bfa1b010a4c867106730366843740642464da7c85123c86764d8885e411c2235fd0d8286c246c3219c40ce80ceb0677019f81a56069e035c034380da20d3b033b045cc4e128a0f4e05040051f92950d088004544225013291a6c28ed4dd88cde0803a1c991b6c06fc038301c804dea0778429e01650995428e90ae8062a04e783b790a10093e061f85678ae6c28e91476a6db46db01bf00e040e3b0390014c50c28851211f9214204d2a8ede42ba0703c4e7c11d911dc8a3a451da1ba00e4c26b4438f238fd0db80dbe06fd01c100a62851211f9228580a1008f7476f224582050273a48803ffe430286740687045cc4d7c25bf43150bcb0e9d257f8200a13d113d4885709630609135aa9a70b2941824de648b5464741c114a448dbe05e7038fd180c20e84a741ba10dd286ea46db01b701b760e3b072d01c58274a309a14748fff450b828580b40741a23b4309a18769a2e0e5c8dbe1c350a3b45ff25be851da14380c4813a214748646450b82858193685a04aa50a1b20570a3b466f82f78643c30f819368c5a0b8108df206d0476451d236690d9c8671033a01a141a9611732115070a53300e168200a2228168e048a441f1969862f06418477232390cd009270a3908ee4244888e86dfa4afd0dc00e2f05b7217a1328c100511dc8e4f4394a36ec0dc00dba06eb81051089c241a1b6c06dc038f26588803a99410e50897646df06f6871501c98200e0b6e461321851177e05ec0b950a3b452d1ca9832321a411a4c867106758367c1b3c06424320a18b818be0c9b430e1d42851da96a4647425582e042ee82e0437e80c48273e14769cc74274a28684a7495ec308423b9191c86e80393098b14a46241a1ffe85ae02d2022382ae432390e4c072c0655231acf4d45e7c35e411d90c8ca6181fff261b08ed08da4a4907024382236d81b7c0726071f9c4f834281a30123e23de169c0b4f23d508ee451da2db94a4425d90477228ed16dc8c8e5180a87081c76871e471f236d80db80dbb0715039580e4805ca46258321d18d60caa4287094b8395c14c614768b6e45ff02fec397025ec12bda17290a320c6b0715a705d0db80e5a4b9b0a3b464722f3818dc2301471da38fd1b6c0dbe039301cb00e080caa428c89734298c1ba14a308db605e7231a85eb017294a568e2a4287036d80a62872a028c094b8483438ec613430dc321423b914768a4e050d819a516b6241a0dd08dd746db01b801c76072a03948727ce27c81a925841438e4fc94bc483411d91474864647ffa2cfc121c0c9b4260228ac25cc1420293411d91ffe8b6745a782d3811ee947c045d02218244419b819b432aa3a74259f3daf04ac031884f1851da14c509d084f209b90476451d216d91ffe850810c0a24f80ce8096e46870346c1a960d7b036881a410d22a16c52c2819c419cc08f746bf834f8167605c0527b0b67823b23ffd0918091b048f093a45b3c93290d242db90b949c7046390b6e464722fec17fc684a08ec864650c0a86294a248674034821a452ba68d2e0338833980cac0987469b834f80908717211dc86e8037d01bf8120c89b7394d0c8e45ff032a90e4c8e4e4727a36d80db80dbb037601c301b74046212a4848a823b23ffd1afe86c14338819d00d780d0e12210b678200a2228155c041445478213c2b4c11d914748d7f4360a19c40ce806a40687108a8647232a918ae0634190f08ee451da32391436050e0483232a916b6539619548bfe031202d1c65f472e0e84428ed191c850e0625832a918d4321e16b6125216b632aa0e04870446db036f81c540e3f49f306f106ff071c44f3c2cec24441ba10dd48db606dd838ec0e2c93e608ec8a3a43232860543680674064da34381a960a2b40210b6e436d236fd1b6c06e0071d838bc0b948bd605fd8614914e0690847ba168149dc065a0a4d0b6e5180a2f582e5428e90c8c8509045d8149913948cc7031012ea851d2289cfee411d9090a090e106d0476451d219191ffe8b5f059d82ce82c6023de14748646464da16810a2805090a4d06464657019602e9423dd1236048c109d131314750476424702468427411d914748646464da16810cc4090f0a4d0476451d219191ffe86904348a1a491a4c86710673019d019d60d9f035c8352c1af60d9e0321219050c380c9b43308198816ce8526448785a0823b228e90c8c8fff434821a491a4c9d424338819d019d61ec846bb0352c1b3c0c8f032128660195e0cae029322d9d123c2d5a164c0c6f046f02c59364c322a16548d5e11bc23ae14768500190f0ceb03401318822004568b250b6b823b219f8263c88ab4673a11300ce86f6648be28ee164c22cd122a88fd8983471646bfc3ffd0ce08ce74338819d00d7806d105b5a91145b5435ed23743ffd1afe86c14338819d00d7806d105b5a2da908ec864647ffa2d38169e4b2e23e8720e19168afb4723a1b7070fc1401227c24f8df0c30589944140120f411d90ce08ce74338819d00cfc0d0e022b24970455c38ed1c7c8db606dd81c980e480b2622990476422b222ad087c8ca208ec864647ffa4bf0dfa419d0b2ec11d90c8c91771fff05aa11ef1bc20c231c9916d7216c12dd0fff422082cf82aa411d914748a3b4323214040a040a06050381ce40eac0eaf03b801eb01ece0f6a07b581ee40f740c9611c2a904913dc09f6027c81ef11e768cdf120e8f5e843f0456859523fc859584ca50db48dba46dfa36d81b7606e007230393c1c5e89f61476a3e751f901ef119be23401ebd040042db21a911a948d4b4338833980ce80698034b01a484654232e02062747109548cde439a22cd0613a8ce09834164447d6872650e1236d80c6c47ce14748fff433608e110a4c95c11aff19000e0d05911166845312af476b6147685b651ce88ea40f788cdf10f803d790ae023c211e7a19c10cec8671067701a401b0c04b642e0225581e4c89ae47550dbf4806232291d521001147689ae0793286050ce80d2e034d08ca8081884aa0225099a851da16d91ffc0fff45b788eb547588671034c0363c475489ae079322b68430284a00302819d0133c8d2e022904c091cda3aa8348034ad19741645168428e91ffe866c029321a911a968671033a035fc0d2406ce11c19b02858b88e307af41001147689ae079328605431486740348233fc1a5c06710455a8ca80ce0044a08190a3b51c401ef119be6d4a14748fff433621b591bd87b08aa105b682db274b50ba0190a449c16da14748fff429326b785b5c28e914768fff456d88d3113dc052404fb01ef119be235907af22cac4674859c385908ee451da31bc11bc0b260645239190e488e4b46db036ec0dc006e807038373c210608eb4298a1188e5742c5c36a43d7a18de08de0465032291c8c8e4b46db01b800dd00dcf37ff232a08190f5e51a4a72ec803c786d14748fff4340233ac0d4c0526433601ef10b226d4a0800867e0348022ad108e12da0f649201265316372c3f0bae13370b6e471da1c791b6c06dc071501c64464c172a0b6c84a004b722e5c260c24fc10fc1302089823de0954103214f40bfb0625a319843f0987836d236e91b6c0dbb071d8393c983438a91b6c0e3b46030b9605d5a1278e73c28ed45d8a3111187a140076b428ed0a001d32461aa1f00f790a3b517fa3c1d13fe8a7e16dc8c8e45fd82ff80b948c570655218d06434309d43a61852147685000abca27ec09f80fdf03f603d2d1eaea16c0afd04bf144908d9f4369219c419d60d2b06952274916803a681f7e87bc03a603de81dae0ed607ef81fb025f88d9f46d3219c419dc067e035e0343c191ca2b003ed272ec45a60c2748108614871da36d80db473ba4530229a115628a2464748af80c288e3b471f247501b6c0dbb0e4581c980e4889f60e4c072422991c9a081922ba483402fec17fc1cb8184f06144d03238ed23a8054806db0385c2b4c115910fc0440361f0fff42ce02b6c38562d9a454a8e464392236d81b760726071f12228645a322945368e3b46db01c988a641df00f00216c35df06710d41228c16dd073a03ac132985b721b691b7e9d9846db01b801c760e4607178309d1916a28a19150c27430a21788da9c38a90e2c8db606dd838ec1c8c0e4f0613a185119168c8a465b905985b72323919168c8a4625818908584272912ae045e081905b6449f0567839ce84b905cb9be1851da3ff844cc0748076701ee00fc8221b1fbd04764323289310a020a0707b381ef1164e042c10f808734184e86144b0fa17e01c8c8db6071501c98260c07b042210786d282c261a175e05d913bf224143db01f8844181fb2080084b644b72255c09421032184ea1d50c29042c0200a23b91476a221422c822dc11fe0480023e03b5d164e0500064723ffd0b5c21cd0613a18512c3e8e464723a36d80db80e2a03930387c0e2813060b1182bed19762d2a44328e9607bb01f981fbe8a3b428004bc0994c23b925f88d9f4369219c419d6067e0695834a844068481024103a69164e21f010e68309d2c3e8e4646db038a80e4c40b60800847650ff210e00872115243de8a3b50f803c1c13f604fc0abca3d2d1eae93294ecc217e0127c159e35f50500147721df0c73887901ef41329436d236e91b6c0dbb071d8393c816c2c9c43c221da184f0e3e46dd95d883f422c9c2bba0c274c738423d36b4391a16dc853c05fd9cbf85ff817f8e5c42ff817f672e217fc727e1c768db6036d12f788340539123a8722e0b6c84a90acf025a909b40b9b04efa2ebc2e042db90e4c8e4f46db036ec1c760716082f0614851d219191a940d9b1021852690d40f0e82db2367d0da28671033a01a400d822181425b225b91cd48956277d0e6f09e8a86050ce8352e094025ba4302a18a033a0351c1a9606d13e4305b6432323ffd195c061c3a3f05b6432321a411a4c86710675835fc1b3e0d9e064da19090c82861c062f05c084b721280080085b644b7212d9127e09560255216e867381a480d82096e4250215782db219190bf4065602e02317c63fc10010b6c896e425b224fc094004ac04ab874d02e041828268c563051d428e90a102161433881a400d920d9a04b7219090940188a0c8c8fff46bf8367c38620c9b45b3a85551b36a1420d9d05b64e9a85c082db219050c848c5a10a4216e40c4486ca46cb233980ce80cfe035d213e82db217010940096e4348a1a4919cc0674035c833fc3c361682206615a62ae4162a1bbc06fc04a704ea8200211d9147485b6432323ff81ffe89770e9d07bf442088499049b01cc01d36080e0d77a1a410d2286924693219c419cc067406758341c0d0a068c06cf81a580d8c0d4b06bd836780c828642461d0326d18b6062e03310198408d8052645b3a2da9142c059c047ba17f0123e845209850400423b228e90b6c8fff5033a2058115c08af022c011e41cbe074e075701d680ec2076403b402018080c04781035082ac41a68671067d01a881afe0d9f06d7017013da2096e425b22ee809580bb704ab019050d9c8674067f8352c0a4c9f2144bf019910b50089b08a90a3a451da16d90c8c8fff434801a901b34096e425b214990c828642424f024f809500a0f050b818b017740c370753a17013dcc89fb0360a16700ce80ebb43688326d0c5c0661075522da911bc0ad703ae223b93f5628ee0b6c86464289082690ce2069006cd012d90c82864245dd01988187405c0464da1b050ce81b46147685b6432323ffd0d440d7f02e027b4438d2096e425b23a9d093c04a805dd012b012ac06414755228b90ea48d9b44fb8331c135c0ce605b3a2da90d500d6702ce02b5c1d768a7603ae22bd9182c0c370ed6236d81c76206e0f15210c0ed5428ed14b40c27421812a282db21af13a4e35ee080085b6432323ffd3e5885320533029a81cec073c075b01dd01eb60f8607c581f280808080f02de07cd9186e0c3a061f83cf93ff4200f10152810816ce86bc46bda19c40ce80d9f03670326d0cc4190608ec864646638326d1b3e86d046d3219c419cc0cee033f01a401acc0d9a068f8343c096c85794320a23dd13b6048404ada265c22a428e90c8c8fff500c02d9d403e064143308326d28f815c21b3f0a3a46cd21b390ce206740e18a352ca1c411d9147486bc46bf219c419dc068506a7050e047bc11d91ffe88ef1002219c438620b6746bd233980d040d674005068106b3022f82bcc11d91474864647ffa24780a2c15a916cf0a3a451da19191ffe8b3b02ce03df93f960c9b4992a367d0da089160338833980cfc06900352036681a340d1f04b7212d90c82849e025403ded13f61fdb44ed828a84adc28e91ffe85264507825f83fa88b5f08ad08ee451da7385095204ee03ca2247d135c04483bb304764477228e91476864647ffa7d740c82862c03308198818b6062e07a7227dc3f4a08f74342a19c40d2006a4035e025b9096c852645b52127809500a0f07bda2b5c11bc1db242c9014a00a52052a028c1f6c851d228ed1ffe89160fc2812d90d2086924338819d01a0e068c06a5835ec0a4c8b6a450782b5c08d80f7b446f0247d0b24089703ca226b8145e1db24f15212b8200e9150381704a80fc0025b90d2086713ecd08ee451d228ed1ffe849e0fb3219c40d4806bc029322da9141e0f7b456b823780b241db24294014a40a541e5e04832118809d488eb4aa08dfa868381a301a3c0dae04ada11b03e7c84c8123f0bfe197d0476451d236690d9c8d9e4338819d019d60d07034281a301a3c0d370350036b839200cff06a58349811ee84da04b7212d90a2c0526425e025f83e7c862e02782245c22a4191912b69f3a43301d038e748199108d804cc123f064246cda367919cc0ceb03410359c1a4c096e449f1d468200211d90b6c9f1c4f68812d93d988bba021c010e43de8190614748646464da28b8142e149a0800847642db219193a8405c044b7212d91afe86c04360a24f80ce20ce6033a036681a3e06990368819050c848c3a064da19880cc0062e0ec8a10e40874040504cf095b82db22df816fe0749076782ddc3a84096e449f1d918367219d0e8d429d8137e2bda08ec8a3a47ffa2cec16741c90047ba4ba90a2c73ea200e76b60b6c864647ffa19050c84861e061d017011afe86c14338819d00d7806d108ee8b6782db225dc3d7e8b7605bb87b311a4c9ec84675830e81b3c190a0b6c84b64e9aa2ee8e11419190d208d264338833ac1b3e0d9e064da3168320c28ed0b6c864647ff0764516f605f205f302f9c0be80bea03a303b281df607b603e301f880fd28fd6032501e8913f61e094338819c019f40685069b81a800d440d6a06cb813683c321e994f1402b783eb41824334c10013c5007d64f3a810313d1c90074727a36ec1b7413290fa104764477228ed3c9807d04f2f079c10a241e7e047ba241c08800906422a2146808941e6208ec8a3b44778740c0f308a2f03d52255c119c277a127e087e04b721309282a1a4611dc8a3b4f152283c14361bd0023b223dd08800986422a21a5919cc069106a5035e8096c9dbf3cb906e848ed1e528200211d91ffe88f7459d8110016d68454456d0211c44dc1ba91bae8dbb037001c580e5276b608008a3a451da3ffd19fe8680433a033ac0d2406ce035301af812dc84b64320a1909127e040c4213021280954095703cc21ea918ce8a2f03e8278a9141e0526451722d3c16ce8aea160d1c17080b9e2387ffa167008840adb0db11e1b8ee62420d0dd08dd746db01b801c760729260d0fff456d9321851d228ed135c07984e81a285808800986434b2339819fc069106a501151096c89970a4d0400423b228e91476867e0348034ac0d480d9a04b7212d90c828642424f024fc0950062c061b876e4081886724673a33980ce80d1f034c834380fa09de644d701e613ba6851e050b076e84cf411d911dc8a3a4ee9a283c142c097e047ba1151122c0448044b81e61182c1af604832118809d49b5a0df90476451d21499130c89db0220042244adc28ed382e0531480b81c090e088db606df01c981c7e4c1a11dc86e808159c83823b228e9132e0526450b0225c47bc28ed0954095703cc21ea9145e07d0446f027ad1bfc86dc06db9329880b930686f501be0c7f4100514768a5a0803a1c991c9e8db606dd81bf01b7404ea44638414823b23ffd16ce8b4f047ba110022a41b691b7e8db60370038ec1c5e10170c290400423b228e90b6c864647ffa750812dc84b6449f875a50ce206a4035e0366839280641432121701187406c04360a361919cc06740677034681a1c06d1033b0326d08188662033082128108e052645b3a247c121e23de080085b64323219c01ad40d7606bf810310b8084260425030ac0c2c0c2e032487251160e0d9b4367233980ce8068203540359c1af61d46453b211d91ffe859c05b5a2d9d39b0856c04778b5687ffa15e115ec8b3b117d05b64348234990ce20ceb06bf83678392817020c3c04a00321272b44b74285c64dc74c42004361908188cee0ced096e425b224fc12b410320b6c8f6a03dc84f450d488d4b4338819d01afe0692036701701096c8bba0c830b6742e02717435e416d91ffc6c7619fe11520d32133a08ec8a3a43392339d19cc0674034c8343811ee88970515099f85b7232f9189e40ce15bc06090c211c8c16dd0ba6129d1c3116cf04764e7e0a3a823b228e90d0a0698047ba28a8112e267a0d0a108903232367c1b5c066419370401447722db9265288b60274227391754253a0f080ed726530eda03a8932985158c9b8200273982db43ff8d91c299c14d407ac03e1103c860b04d2822a2225c4adc1320261419c10cec8671067701a401b0c730a1b348d9b4338833980d62068206b387278117c15ea147686fc071d81c80139e8614466f8337831542db9191c8618061b04e88d711aef851d21358d8141b68994c1729178c15320802842a0a990e4f46dd836e8994c2db9191c860906079a1285b72303c182c097602e52252c4c5414604834454869342b78181e184a088c64061316900748a38dee846d09ea871da36d80db46f120b4206280cd4945382d0945382db21919185c2b9a163e5536087c23de1ffe8cff06bd920285b5a72405b5416d90c8c8c2b030b064087ffa2cec167470c618942eae0b948e2a438b236d81b760e3b07278401c61346038727428ed0df406fe04f5a13d913ee26de0b6c87c607cb05c08200a1b681bd406f8020a212e8af7437a80df004ba134d1c5b08030b6e42f8a17292c9c38de0df406fe04db84f4851d226a8127c59b2120c8510195509064655231a816b419a60de006fe025889eb83388d7f84db04e2821484b1861d8c9b83388690851da32390e4c072c0803832a90c120b57028c866986472401cb1dc3ffd1b349c380d9d06414321231681874326e200e40b616dc8c8e45f5817d830941b691b748dbf46db036ec0dc00e3b0727838bc80a419c40ce80d7b05b5a2da9167c059e023b219191ffe868506cf91758b0a8b6b823b2115911568441024708f78303066487ffa2dad23e42daa0c82867043388d9a87ffa19c119ce8671033a019f80d780d0e24070a3b471521c591b6c0dbb038101ba8210614c616dc8c8e45d3832dc31541c990e528db60370037281bae6ffe0df086f946db01b701b9406e9084188eb823b219191ffe8d7f4360a19c40ce806bc068701b4416d68b6a459f016788bac28ed13f41be74aa6844cd136e8e4646db06fa856d8fff851da27e809e8954d0899a6c9437f46c6051d4135851d43ff80d200d8a04b5212d90944179a1a1c23de3284100608ec88ee47ffa2cdc167c048a047ba245848342ffc0b9495aa19550b570cd304014477228ed085016554475a146882e4100510cc650208028a3b45b72323920d00c274dc6239191c8e87244725a36d80db80dbb037001b680dd006f006f501be00e580dda071d0381c1b9e10830d9e8105136ea0866020e020dc097408eb4dcaa29380cbc04d144d3232a90c028aca02e0819a513cc12ca11dc8a3b4647214c52c560a360483232a91976122a16dc8c8e4dbc26de91c548e2b438b22e9c196e0db6036e036ec0e04071c037c81ba80c02908336eb0a3b42800c8b851da32390a00414e11dc8a3b464722ffc19548a360298a287809880906444f09a6822117328221178f87ffa2b6c78b4603c71dc6d44aa8436e92c2e401e19fc90340aa90e460727838bcdae41130d53c28ed13fe4bd233f84ca61c54871646db036ec1c8c0e4f2d210ba70b951b3f14770400423b21af10d7c86710675819c00d0a0680022b222ad10fe044102260225811ee877003d6040c8994a14008dd4100514768c8e42148213c2caa84d2451b062e025d4100108ec8d7f4360a36190ce206740677019f81a1c06760455a23dd089210320e228db61c8d09570819069006c5059b00bcc25ba16b4060a265f05c042f3235fd0ce2362a19cc34fa0a10130609441b1344b52275c4db416d9094409c642e6096e8200211d90c8c8c9b4afd0367d1b4c840c4338833b80cfc0d0f0c2308ab82db25d7c4b7419f919fc867106730349c0d2c04b909830e1e03900315857f41ba51bac86dc06df01be40dec4176112c1032080085b6424d1adc85b7215f115f48ba704650c56851d230ec0a1432da147484d60f190a3a426b076c8206212844b5435f919dc353a080085b6424c825a83b6423b9147689fb0465014c511d68a1b21090559455b2168844746ad81cd60799079b83cad0ae01329436d236e91b7e8db606dd81b801c760e4f07178401c98342db90e4c8e4f46db036ec0e0c071634110a3b4d21214a80a5c0cdb066f06a2835301aa60d4fa3e9d0ae0053c0994a594036d42258b2542db9191c85f603e8a15c0265299fd0c250c8e465521c991b6c0e3b060b02b783094100511dc8c8e443b021e81d1c0e97039f232a90ae0053c039322ad91b6c1c2a080288ee45b72323917d6060005fd8306834f48877021e03a5c134c8caa437ca1b707274100514748b6e46472697819548e4e4727a1ca10db80dbb06df01be41b740716037b05954265205ca425d010510f408fa60268a219809f4095e0c92078a85b7232390c300619030d030d817140fa7421b014f008601329436d236dd1b748db6036e036ec1c3c06f1037c837f81bd6057e425d011c409a289ea096508ee451da2db9191c9a24430c018681d2e064e07d3a4ca50ae0053c036d236e91b6c0dbb06ff81c081c3c0e3b0375015f90c2890830475023180c0009064288908b8200a23b916dc8c8e4d02a21d810f40e8e039f215c00a781a0645fd82ff8341e0c27430501820195485ca4abd8e4f85b7238ed1c7c8db606dd838a81c1e05ca4545854c8b1f0ab685b72323933f68beb02fb01f450c229329471da36d836d428ed191c994d46db01b680dd006f006f501be01c54072603960420c33d48bfe0655228d89d2c100511dc8a3b45b72661433ae883b029f06551082885ca45278146808dc0608048321845118c65ca2b0a23ae080288ee451da3239334c8a4f04ff013f011d419bb42d08168819548906430502d680c229655098a81c79082884b2036e020e8106e04d146f78131825d410053364871e436e0385832d28837020a23058b2ac2db9191c8611430501820195485ca4c82a31381cae8afe46dd8710864726630195485a10acfa100511dc8a3b438f238f91c7e86dc06dd836f81c2c06e60382014c50a340ade048321571118c08370475a10a020a428ed0c140a360308a14c51c7e8dbe0e0904014477228ed191c8a5605270655032bc04144232020dc32e285a102d1032a9120c860a046d818452a7c23ae191c99680655218280c22871e436e0385815bc157211dc8a3b46472144019740906457f2236c1c3e954111d70401451da32390852084f0b2aa13410c1404ba450f8caa8200a2db91076053e020a217290c10595614748dff0381038781c7607200c8f81e811f4c04fa0c9f98eb82148213c2684217c20a4100514768b6e430002fec17fc0c560c91a36ec1b74071602e521820184e8558055782bf911d404640463011d008288511042f814c50f148a2f0c8b87a886472393c1954860a2bd70c8e42b804ca5184e861446dd2182817fc5862147485f8049f01420321e885b043f059a822b411d9147495e9422005ee508a2168c49a5857e9144e23de191c8bfb0308a18289d441688245436d81c544c36097413460e0c8db6071501c98200e4c36147497d50c79a13e82fb863c61e1684360f4104004c722100810fe042c0c750456860b0611851d21420b4ac17291c5e86e006df932982002637c2fb4589a0f14885f319518bb461d811d91474864647ffa11080a1018be433f21a010ce20ceb03428367c0d4c06be064da1499198e051620ff040145b721cf81d7407be077581f441f4e078a42f4017b010cc400e08008456421008aa82002624d084062de17fe32aa157462ce0afc8afa432e0c56823b228e90c8c8fff4221014201154867e467f21a012cd486710673033ac0948068506938355c1b3e069603540356c0d4c04b9054d05ad414ee052645532326d167c051611ef05b64c22a2dbcc40c2db90db48dba46dfa36d81b7606e0071d8393c1c5e10072a0706fa037f026dc4f3c10d878d428e91ffe98500c35011080a101321433f233f90ce20ce6069b8355c0d040d3e03540356c136c0a9a053b8271d154c8b3e117f0a3a47ffa225814fe08ab433f233f90d0086710673033ac1a4e0d5f06cf81a580d500d5b036a01af809720442028404f30130c85b4454f0ac6851d23ffd0a101321467f2566d19cc059e05fb81b5065b4112447bc61090ce2067e2643047642db23ffd0d0a068c069b8355c1abe0d7f06cf8170130588896022482a6811ee8b3e02208115919fc8ce606ad981782db23ffd11568cfe467fa1a0119cc0674067581a081a7c0d5b036a01b380d4c06be0c0102a68302a8b3e022082a990b9c155208ec88f7445f86028136c04a409c90db60df106dc1bfd0ffe078f210d83e9428e90c8c8fff4513823380a4c891f42851174823b219191ffe97ed063fa5fd011ee85a902da21678193686600317026d8be8428e90c8c8fff459f014240b68931722cd05b647ffa2e6c172e0b9a0be9011d914748fff447ba22fc0b5204e444e5226d90a3c08ce123f0f1f421b0fa6820021031085c867043388cf7851d2259813ec5d92167c044115550400423b228e91ffe88f7445f816a4138e8564428f0212caabc100108ec85b644238112411ee86854687219c40ce80690036095408200216d92f3c08ab4bd2010310ce08672433b219c419cc0cee034081a400d3c0d9a068f83618117e166c0bcc05c0823b25a2908920690447ba19c4342c19f919fe8671033a05a190d245bd20b6c8b6f025102f2c187c096b4272231fd13b4256e080085b6422b219f919fc8cff4338833980ce8067006ab835fc1ab606ca034901b38153417614bbb01701179404b644ad0103109425dd20b6c8b9e2bd5040042db219191ffe8946020c81701179404b645dd031fd0c44865602cf0aaa8200221fcb9245d0c2e6a16f32ebd05b64b7b259b0b60428ed1ffc04420b9903d181e940f47476f01e780e6c075403c921e840f408adf060b026b826528430036d236e925440db606dd838ec1c9e1007184f0a3a42db2191918560c2f03d2258b4088405080b35027192642869e4adf968c879fa11082de60476451d21420127c166a0990a22a910b4168c4339257e919cc091b067d889b822085c182e3c8896020625890b2e4100108ec864647ffa4f70269608ab447ba19f90b52067102da219c00d180d5f06cf82a7c0b3c040c4563a2b191936884b06631557823b216d91ffe885a0b46211440ce493dc09a58339811ee8d560358016a40b688a9f27d104564adc096e85e5896e8200211d9147485b6432323ffd0884169809ee04d2c1154867e467f233fd0d0086710673019d019d6067006838349c1abe0d7f06cf819e00d040696034901a982d1804b90b5a8326d0b5005b4459f023dd0a2c160342932142008c016bf44eb011b11096084a02b2212d9180c0bcb0b81040042db25ac91e748c060467017010818853802500836851d22fdc142e261a1474864647ffa5a6027b808aa433f233f90ce20ce606938357c1b3e0dae034b012e4193685a80563a16d1153c101b04c323ce90a3c062e0cc90400423b2509851d410010cfc966a43388251cb194323919168c8a4312106089a18400826e04e882002216812d4884711570400423b216d90ce0068506bf8103111ee85c0442d0112412b456ea2cbe323a0c1432aa1ffe8f17458d879187ffa3afd16363b5e191c8c8b464523118830419c41afe17022cc216da089013420cfc8cfe4338833981a4e06962cc50d9f19370442283104b90981096e42ec896a866503338587c1b4497e4100108ec84564455a21fc0882044c201704014427810a44d3c2d5c567c14f0995436d80e0c4caa1b6c38aa0e0c9147200f0a9b0ad30400423b21af10d7c86710675819c00d0a06800206223dd087c115a0c288e16436e071e8655218246134115926cc2daa228e391a1b6c1c1a08ac88ab443f95148338040c860b14fe848fa145864dc24f83d043c7d127c1e9211dc8a3b424801244298c45445b5c4c85081895bf0cfd0b6e464723128188e403a191c8c8b46452423d188e0cca038b232a91b76393e135628ea26cc4c860ce21a7a0d0a23de08ec8a3a43232339d0ce80d0e0368823dd19368509028a15fa8477232390b30059a0af90476434281a302aae23de0d00959b46758335c0d4c149a147486704673a19c40ce806a4036895868300098a8625017f81916957a0c23040144d322158268c2b78613c1744553c1001127c101b4695a1a590ce20ce6033801a440818885a04ab896a871da38f91b6c0dbb071501c90899c28e90a10093e04b521a410d2286710673034dc1a7c09b6138d0400451d228982b3c885a042d84df8081892fc0338214990ce21a92081886710ce10c8b46452311c18d632aa1156896a467fa19d03494367d26b68671043f819f82a2822ae0e4c8e4f46db036ec1c8c07162a0f0b5729d30c9b48ab06bc851d227290d3c8d3e4338833981b3e0d4a2b0d0ade260d0a3a425482898ac8428e90c8c867e4340219c419d60d9f035304bf0193685140a4d0a3a4284024f812d486904349219c40ce80d9f06a584bf0293436ec37343ff82b000f1e42f7078a87ff02f780be01f4a0a0009fb1e970dbb0e2d153d0e490a3b4280027f83c8c23b9191c8504028314ce86db0711823b219191ffe859c02da216a40b5008f7464da51f017ee155c467581ab815548aee02bb01221196c8d17467706d6868b036ac2778122213de0a260a4d0fff42d4891f851d212a4144c277a081884aa13350fff45b5216a4a9e432391c548716483a236d81b760e4607278322919168c6a20a30bcb28fb06dc1b9705c045e504b68373236ec71f43ffd16d6923316d50fff444d04f7026961522442d022ad0cfc8cfe4338833981a0e068c034c0367c2a368682034481a5816bc05a902d4051dc9e14100129f6151b4338819f81156885b27cb068c034c01aa81abe0d9f06d704bf0a474100108ec88970225010310ce08ce74338819d00cfc0d0e022b2110447bc2db9191494fd19170ce60da110350c23108f184f0476451d253d47ffc2b7c613c312818dc172a1ffe8b5e02d4016a428ee137e296508f74a78a2cf819ac16d208ec8fff447ba47bc088205b449ad92fc8234091f86472184517fe0caa431a0669871da38f91b6c0dbb039301c9085b41ba11bae8db60370039180e5245320c288c2745fd90338477232390b32059a161f04b0178f089f0ad10dbe1c95079e431302328191684e84723a1b706fd416d90c8c88aa433f233f90ce20ce6034c0355c1afe0d5b054d02a990aa885ce05fb817011936895606038331c4cfc11d90b6c864647ffa226827b808aa49a5819f919fc8671067301a300d3006aa06af836b80d12069603540356c0da8148e45af016a00b52147c064da23dd09108bf7065b2261d15548aef05cf93bd823b219191ffe85b4459f0167828a408f7464da247d0c08066444cfa15910b0005de02550a8785e505c0823b228e90c8c8a16050b91ea8200211d9147485b6432321110110e08f74342a1a191a1c8d0f4338833980ce80cee06a7835681b4e06c4067381b041b4c040c464da12a8142e0bf70982232d9262e0abb02af031ec18fc0bbe0b810628197d0a3a4515028ac8f7c100108ec8a3a43232225c089413754a1ba19c40cfc06a40990a216c081886724673a33980ce80d77068702d5911ee8cc7050b05268200211d914748646433801a141aec040c447ba2d5910b60a16066384c850a4c8680467586a6844b01130282813644338819c00d0a0d270206223dd0972085b049f82858264284c0467f2339834b410010c8c8fff45af016a00ac20abf055f0500c1936916b4368a19c40ce8067e067384d08990c28e9142e0bf702aa235691abc867106770349c1a5e04b9130d0a3a42db2191917cc0be705f5011081154867e467f219c419cc0698034b026790a3c261a158e8ac645db0a878206219c919ce8ce6033a01a101a3406990368938d820021af10d7c86710675819c00d0008aa4455a21fc10b4103208ec8a3a432321408140c149a1474864647ffa2d780b500c9b450b82fdc262e0a7715550476451d21919273c3ffe09401702127e29de15de32da0e0c870846db036f80e4c0e4a229907260396039581c7c4ebe1ffe8adb0fb50b6e464724e940c208c0f03048172919548c4e02d08cbe85b72323917f60bfe02e5232a916ae4c56271a8b5e02d4816a011ee8c9b450b0122117ee0987480d824fc230c2d1865f412a04b5424fc206428580880261a08ec8a3a432323ffd0b68859e059f0326d11ee8a2b03020267d123e901e0255046c820021b4526b68674043f0339c206419190cb40658130f0400423b23ffd112e044a09b2219c40ce006850206223dd10b60b3e0990a16d10d008ceb0d7d0400423b23ffd0cfc06bc022b216d110b60b3e2017040046cfa1b450ce20674033f0339c1154845642251342838321c211b6c0dbe03930392885b410010d0a8d0e4338819d00cfc0ce70455a216810b6103208ec8a3a432323ffd16bc05a902d4023dd1936850c024422fdc262e09874555232d9083404e112950c6a0cd310291c95040142190217820a415102a644250200c309d15ac93221c770476432324c3c7ffc36d870bc28e9088409ab08ad0400451d21031112c4c1e083029da1516172a0882115a0bf2061c196d06380607066982860cb68200216d914d42b9a16740b3b23d507064707a36d81b760726071f130684d588ab830a240c4613c16d917ee0cb642aa2154918740b9f04438a77851d219191ffe8cd6066b8c9b8200a10d008621052191c8c8b48e684148308c2c9c900c100108ac88ab420b02118206416d90c8c8b7605bb8c9b83c522f783ea410010b6c8ffe0299029980a680e76039e01d641d6c077407ad83e181f140f8b07c7a1f240f9405bc256d0401480ba10c810bc400a136c093e138d08f7459f8c9b836d236e91b7e8db606dd81b801c760e4f07178401c91141b691b748dbf46db036ec0dc00e3b0727838bc816c100514748a3b47ffa4798254e866a033601f310a000f7b42180219c0bdc0b2b23771138094fa4a887bdc2f58179c172a0802901744339002894e04a410b243dee14768a5b029710ac836d236e91b7e8db606dd81b801c760e4f071792228200a4a280f8091dc4803a42487bdc100508ec8a3a451da3ffd21480414436d236dd1b748dbf46db01b701b7606e006e501bb01c760e46037701ba81c9e0e2f08418401c216c07cc47bda10d80f1084d604fb0496816d486bc435f219c419d60adf0816a1a140d0009ae0455a11590f288897022008f7823b223b914768ffe07ffa2d2c246484710920219c40d0a069806c7823781e9c88db04832241c11ee85a902d5012380c0a0adf0816a407889bc23b914768fff433f01af008ac8b6b443d82cdc15be102d452b81228842416a08f7c23b9147688eb446302328120c8f3e448b048850d0a8671033f022ad08900494429402b7c816c11d914748fff447ba142424200b6b435f235f919d60cee0340035381156852642240144824a428e90c8c8fff48ffa2cfc0cfc86804338833ac1b3e06a6064da331c29342dad23fe2daa1b7e900c23f904764455a47d822b41b691b748db606dd839181c9e42da091c090e11ef0db607230c8a87ffa2d3c169c0476432323ffd167c059e047ba326d1a1e8cee1b4d0a3a424b0fff86e52373d1b6c06e003930392c85b432b80cc2326e0ae847120cbc14461b6c38ee139e9150426e218e416b619a61c768e3e46db036ec1c5407260392107e836d236e91b7e8db606dd81b801c8c0e4f0717907e8200a28e91ffe91b1433601f311ef684300433810510db48dba46dfa36d81b7606e007230393c1c5e453208028a3a47ffa3ded08600436043381051092c06da46dba36e90dbc8dbf46db01b701b760dbe037001c181c7606f10389038d81c9e070e071782b9c2312116e48c882b7c30a42db922ca060e07bf2303c0a8805ca453d054c851da2db9191c85f808ae03df92062057005ff02fec184e8caa42e5226b80c700a8b05e3a45742c542cec167408f742d50c9b823b228e91ffe892a049588f783082459415bc3dfa0c8c8fff46af8367c0ac485a819370a3a47ffa12581ffe859c022102dad22b02a9a11bc12c21ffe859c05b5a1549206835ea193686711b3f0c8e4665033382c4c33ac6cf419d06bdc100511dc88c70231108885b72447864742c5c21341145228d0db60e4d042c22730a3b452f0420d0dd086ea46eba36d81b7606e0071d81c580e524272226484301ef709ae0f290a3b451b82d6824a442bc5b74100516dc8c8e47ffa44600f808b1b03e623ded10ce0414436d236e91b7e8db606dd81b801c8c0e4f07178322d19148c6a031b032a9188c172a08028a3a451da32391ffe90ac426a026b809b004d9052b81e510f108496086e03ded10ce0414436d236dd1b748dbf46db01b701b7606e006e301bb00e0c0e3b038601ba80e120e4f071782b7c21c206104875832a90a880b5702a622b3d0a782a6e11dc8b6e482582fe817fc090642e522a6c0b580a8b159f0b6e42a20303c0a988a7b0b9504014477228e91c8c8e474725a36d80db806e0036d01ba00df40dda06fd0373c08288837041d0119011d688de046d83d3909b8090644f7812a4139c048a479f21688127c0f7e44b5211080d248456433a0cff85b72323919168c8a462383128209832aa19168c8a4625105f8200a429d1c5e86e006df90a58200a4288082888671ef7107d191d06da46dd236d81b760e3b0727840b515be3dee080290074727a36ec1ef68dba02180219c20a4219c1c9e908508290b6e4645a3229189441520a3414c60a4c8a2a11ef0906420a21ba91b7636ea11b6241a11dc8a3b4497024bc483440f42da4416c647438ed1c7c8db606dd81c980e480c8b46452311c830432391c54871646db036ec1c760e4607278184519168c8a462390598647238ed1c7c8db606dd838a80e4c072420a70c6a195506360b950bfb0b9504ba09a508c6120d0c8a482c0332865542db919168c8a4623017882e54322d20a00cb719550b6e4645a3229174e06340b950a3b464723ffd0a200bfe065d832dc17fe088f0645812290f9888c6058d87c0859f08f7832323ffd1ad40d9f02c122d3864dc16b024a417f82e5433986adc303c2e5436d86e542db9191c8bfb05ff100e830a2409c613c2368483437391b7c1c2208c4241a181e0b6e46472172917f406091955060905ff0caa86378c8a851d228980952267e14748508049f0987830405ca85b722f5c179e172a16dc8c8e430a2309d0bfc0bff02e52303865541b80717c103111ee8ce7433a0d0e851da323919b60cde195505ca420a238bd0dc036fe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19078 23173 == neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19078 23173 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 3 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 5 1 (by decide)), (sz.scIncC 6 1 (by decide))⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = true) (b36 : f 36 = false) (b68 : f 68 = true) (b76 : f 76 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 45, 72, 137, 153, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b36 b68 b76 b103 b107
