import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113811198697607) (leaf 113811198828687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 48932092846103) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875298439) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 33538661720085) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 65424767508503))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 135801968418967) (.fork (leaf 135802505322663) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030286625992707948676)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 56629748359175) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502109321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128106595131529) (leaf 119311039013001)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 139034586759936223286427788) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 43435743043599) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 61029271330887)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327672078421) (leaf 51133264076821)) (.fork (leaf 48933972254741) (.fork (leaf 64327672045637) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 53332555767837)) (.fork (leaf 53332555702301) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 69825498701903) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332555735073)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15772459235) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773255855) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528440164409)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306077753) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775456473)) (.fork (leaf 136905641238745) (.fork (leaf 141303956185305) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 139105067245805) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4456841) (.fork (leaf 4424085) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4456865) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4440517)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4440531) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4506089) (.fork (leaf 4424181) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4456959)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13691347020) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 15771762704) (leaf 9664618512)))))) (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1204283) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11677319203)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 13422362659)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 15772008494)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 15772057652) (.fork (leaf 16308928564) (leaf 136351522422836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1925179) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 15772254284) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606))) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16644923512) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc730fe982ccc2f361f1b17644fb2617660c309764c7a4c6d930a231364c2b0c10a53ac98fc482574185216889164c7a4c7993179b04294b326629216309a64c7f4c3e5524c9860082124140e09070bad85b6c16b60d3b0f1d8eb0414812b498be9828cc1a661fd30b1982ccc1236085b04f58c14262930c21061848526100217d30bcd85a0460a20c2111844a9262db61e3a9924c25b45911224984ed8341a7893096d10588d1266a121e5c9224c5d941251384986ae87a4c164a22310fe98582c1196091b041c87f642c460a230b5e87df42d720bdd06ca85bac19a63ef090c4c244c7d130cbd04a14ba2612da22089b44c35ac3ed61fd30499833ac2f36171b10f84b2263f121e9310588797451131f1d0b8e882263d9208530f7982ccc14b527099d3082002761332010b754ac263c8216809984c5b0c10a5230986188f4263e360b3306394d4263f121e93047985e6c6fe131098400821841ac216809704c221c11b616069304cab0414813a098400825843f4216809104c7e243d2617d3051987f4c2c660d6b05798216c41621e5d1bf8cacc43d9127f18424833b42c1a2df111f8c29a42cd20bc896f8c30041712178904d08a7c62ee20a4098f8c334c1b2921f199c08c1427de316331778c216c10a536f184698214a4de31ec90f5885a2255e308db0b1d4cbc63d261e6d19c08288c3c2624f18ba98214a71e3080104b685a2415120db10b7885a026ee30b7b046d87eea76e3175b06434adc6165a09ac99b8c35ac3fa60ceb1248896c26ae316330bb9495c610020d6b0fb587f4c126617d304398bcc26ce30d6b0fb58e9c63fa60933067585e6c2e3630509638c7e24176608730fe9824cc11e61f6b105887b225f630c01049c878e42e32175905204cec63d920c910b404f6c61802081105f0829024b630d5d0bb587dac2c660933048585c6c596136b186ae87ecc18e6163305998242c3e362cb18fec820e42c460a230fbe8c2c62d7a0bdc9058c25b47e630c1d04ae4bcc61462163105a88ecc6152216809598c227410a533318639898c246631f7d0bec4f4c610021f89067585bac13d61fd30b1982ccc17660af30699898c614621631054887a444a2122318400835742fa60ceb0bcd8c144163616330485820e43fb21ee904f485a0410b20bdc99e8c35ac3ed61fd30499833ac2f36171b14e8c924460a131d184b68257243a31f650f644fb462f921ec89768c5ad41a1936d18fc48246c1a361fd30619823cc2be636510f6487e44125138d186008770417821e79052a829e25ea30d19049c4dd462c460a230b218d54256a31fd305d9858c246a31fd3067585e6c60a1355186ae87a4c198616c318a8c2f7442a308530b758b9462c66085a9b28c7e242f521fa90f644a94611e60af30f7987f4c2c660b33048d85bac14b6305186ae87a4c2c460a230b2189e4617ba3b918fa18214a57230bdd04618327247231fd30b05820e25b230d2905e44d6466c220b1a92c8c30cc199539918fe98232a532327c104654c6463e3a1ec890c8c7db412b93e918fc4823cc16161ec9059c87a4413720c310645830cc2f6534918b28830c249230d5d05018cd82512309390b1c834143db13f11861985caa5e230d6b05b587f4c18661e2b0b9587c3418993d118618858c46a230c210b40494463d920b510b404a4467d420cea9888c35ac5d421f6a9f08c5dac3c2636118b198266a4c2309330fb54e8462c66176a9508c2f642c4208389108c7b942cf13c118fb58797258230d0d1a08c5d6c140d241199f08d8842d26166305b7480462fa60d330fe982ccc123609eb19604af862fa6168099f0c264c6c421693054987e8c3dc61e529cf0c20041aba1f990bcc82f742d0236e184f589b8616660d329d70c2b6c178e36209970c2d743db624e104ed8791c127924e184c982d6c19b628a10bad82b6c3dc60cc705e38794c3f46169299b0c240c17b9236194b08308a7ac3084905c485e2410121e7105e44a5863fa6091a98b0c292c2c961fd306198246c15d632c09d30c29842ec216809930cc18417b2160b048587f4c2c660ceb058d8cb0260c3080111d08cb0419d609eb0fe982ccc2c160d3318d048e861002091b058d87f4c2c6617d304858c6862d020d410fec4fa863fa60d6a9750c7f4c12660ceb0b8d8cb0255431f190b8c88a86127a3ca1846c82902594316cb0b11824cc2e3538a185208a28616b60cdb0bad82b6c198e0bc71390cd88415253b219b1085a4a56431f0d04264cc861aba168b067582f742cfa0d7d0b7c4e4862cc21f610b404c4866c4208d49090c5c6c7c430d951710c24cc2d95362184c982f4c3ba61e529510c79ac18660aea9110c5c643e3228209610c300416ba0d19058c8a08614823021849e880863db609db0f234bf062eb60c469be0c2f744f831fd306754ef0613720db90f2183142478317bb0f1c4f7062eb617ba96e0c36e42c460c8b1ce0c30cc1a3529c1862385d6c147521c1851185be4123636c18fe985a2a4d83175b069d4eb0617122ac18ff882f2265833f8106ae48b0611860bdc9e60c5d6c188e24c09a60c2364127924c185ae8260c1506093c9860c20041aba17f505fa8e5042efa16810f1a82f7266830d5d05ee82df43c260a13069285e8a72830d5d0be9834cc3fa60b330fe58246c13d60bf505118588c2efa0abd05ee4b10648820a229a20c246c1445244186ae85fd417ea16350bbe82f727f030a230b118230c14860bdc9dc0c35643c712b818bad82d6a67030d5d04018580c17b92d81846d8576c3f8125818fc487a4c13da15ed0b2e4860610021f89058b87c5c1b2e26009d40c7e243d2617930fc987b2279031f89049f82a7c3d91248184008357415aa16d50f8f8597c68022d010fe987f2a76030b5d0b418220c1279230185168790c2c452d018b1685c0c3be925018f418320c127929018f1d8c4062db60c7a9080c29047c030bc9066d82b6c2e7526018b4087b24146632018b1982bca44031f89049782abc3d913401840087e242fa608f30b4082b7c3d91) (ReplayFast.packedGroup 6 0x1633055982ecc1ad61e8b05e5822ac15e6170b04958216c6ca20d390b86888943c2e0a310618879042ca21629166c4d1561aba1e03060182f7419d60aeb0b75827ac3fa60c330b1982ccc176608ab0579824ac10b60d331b2885c346d2a35e910cc87b0c3c2d369595cc8265a4d2b0b5d069d85cec6c8a175b056d85eec2c8e09390f1c82c6469813095863483344462a091b0fe985f4c11e63109198ac80a42c612315976485e6c10b61fd30b19835ac146625291884858c27c2b175b06ac88f026c2b1693130ac298c12793a158f618288c12361fd3058585a2c3b961e2b0f95834e42e1a2224900ac20043f120d5d0f49828c418621e4116d485944158608c30b148214c17ba165d133487cf42e7a34689772c264c3c7217bb0bad85dec2b8e08051e72c34543ca52ce586ae87a4c18462539059e87a3417ba2d290f3e822ac19560c33049987e6c1ab630a904294b5961aba3805061185e34118631658f9e82f7242cb1e93042982b0c5631366585d9830c4132223689532c5d6c2db615c70f6389c8258cb08010fc48246c1a36171b0f8d87f4c18660933059985acc3ed60c730518830c43c8216510b1485974734b171d11644a69610021f8906ae831a414620c310f208c494724a2ec90b118288c2f36085b13348230c3fa6163305ee82acc13560bab06b585aac197a0abd0b28858a43f92095d05968f4a2724b091b0fe98e8a2624b1e9319608c4441322091b16b487f4c15863cc89912c78741aa522258400887141ab92c258f2e85c745409242586ae8bb242c460a230bcd87e6c158608c30fe9830cc17ba1e9b0b4d832f4142609130b1282b8a738b08a10bec4a71618460b3d04a1487163d861ef904e682bf411421e749d62c7a4c3c561f2b0bcd85c3410a60ac30ae64931610d60d6b13a24a3161a36171b1062c30cc12660c6b0fb589d162c3a165c9da2c7c843d512b4584fd857ec2eb608db0efd8771c6241254596948288a728b1f890f498307410a61ec90b618d0626c8b0c01069d85cec2eb60adb0bdd8336c78f12c458bd487ea410d234010fe9822cc3f961ee10afa4be166ca21e5c9bc2c290c7609278584e18214c2c363385861987e6a470b091b0b8d87f4c126608f30fb58d94412b9318586ae82cac1ad6095d04ca8d94415e616f30b19824cc2dd60d2b05ee87c341486178d0f9e8588a410b091b1f82c7f4c6a112f05850e8d4226e0b08ed0fdf49c166f720d3a9d82c780c2c452b0586ae85c742da608fd0ee64b416132a365118828288a720b1fd306b94a4163d86166e9882ca58411e521059f50879727c0b29b90f2e825743e3a3d389d02c85443d252a058f498c8164372091a9102c2d745842093d049c8f704188d380586b58246c2cba1f4d06114ffe63d262ff993648308a6ff31e93058585a2c2f360d39042985b0c2df12df98f4987c343d1a1e2b069587f4c1266091b062d8cc24184526f98f8687f4c3c552af9849c878e416b22c209e7ccce042eda0ceb127ccfa8412b938f994dc8f3642f36085b052d87f4c2c660b3305d982cac14661ef31adc8265a5af316930b6d87b1a4af30c0105ae8264c1646172306d78324c198e1ec70bad85b6c16b60c7b1e3ccbd4414812c798bad82b6c2f760cdb0b23824e440f30a41044c824f25f730c47049e4dee62eb60cc693dcc236c158d3bb9868282c14145d33b996dc8325a47730da50652825da5b730a110ff34d6e610021f511d9c4e6e66672168094dcc7a4c63730d6b10dcc7f4c79913eb984008bd642f2e1f510668894e42e3a08cd1e9c8f3642f36085b052d87f4c2c660b3305d982cac14661ef31d9cc5a04405233398fc688ce6168216309e9cc7e243d260a1d1044494e63f120d5d0b2e828743d9208f3067982bcc3fa60c330b1982fac123608ab0b758308c67020b3d0f4687c0c12fa16cc9fecc357467b2097d14ec85b3466d20cf299ecc357417ba1f03057585f8c18661e5b0b694a7661aba097d0f3e8e3642da60cab04998356a75b30d5d0f95833ac6a5216cc9e6cc7a4c59b330290b2e4d366192a0b150b624e3663f120a1d0f4687b24155216cc97acc7e243d260ac3056685974143a0853052d82ccc3de61ec9066885e5a52b30d5d06018780c17ba0ceb057585bac3fa60c330b19835ac123608ab042d8a16415862298942cc7a4c184608530b8e859743d1a1e5d057a85b32573308010fa8880a42d020b610b184d66610021631049483424128209e090ccc7a4c605215cc974cc35ac3ed61fd3049985c6c483132998fe988b2245330d5d0f498780c62a134998b2e87d342f1938998f3e85b4a51330b1504944c2663d2608f30ef98772c3e56179b04298ac6610021f8906ae85c743cba165d0ee682bd4143a097d0f64820543d521f210f3a498661aba1e93059e82f7410a6097d0b8e877326833081504fc490663c561f2b067585c345a51201986b587dac3fa609330f1587cac19d6171b0b868b4a45bd30ac311644d7a610020d5d06018780c17ba0ceb04f587f4c16660bb30699830c414621e411e74c31842d012ce9840087a4c11660bb30518827843c4223690b2e8263410a61ecd0fcd8cda6186608aa91b4c7e2472d21e9296b4c7e243d26288914b44e5a63e3a208894b4c5974171a098d0611857346992091a9334c5e6c10b61fd30b1982ecc14663a0905184d1a63f121f1d1fd4858a412ba37a90fb64fea63f1220890f494dea63f121e930fe482eb4165a0853172885aaa5b530d5d061182cf417ba097d0f3e886a63f121e931f94822ac19560c330499833cc3f360d5b1054859742c5208530f648c2a6102a16d29054cc0a43d253f298f49827343b9a170d0b8e834ac12660c5b04294f4a6175a1f6c9694ccf241ab9352984be82f724a531f8905118bb24159a0a5b0b2e82ccc2c5226298f7987b22745308010f4985f4c3c561f2b0bcd85a042e1a1e210f668c0a62e3a08529014c20043f121f5106688cec24f9326c90f494ef2612fa1e7495e4cf7042ef533c984e68308c12fa0b3d05ee4d7261766)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168116e18290c3d1a0bdd047e85b325b871f8906ae8d50c62860b6d126185d7411c62b05047e8268c3e0a09d10b9485b341672098d0b468940a49870d5d05ee8338c3cea0b35051287bc43b9a0d9504e88f7f414b20c19046287a143b79354386ae87d8c17ba0b3512fe4c50e1002284306a087d042d82084d0fb6835743bea0c750ba682f7419c61ea90fa28d00a5087080106ae8ca0c1b2a2e830bae8238c560a08fd04d187c1413a216cd0fb682ce42d1a1df51f5e82504108a08e49741c357417ba0b350fb68d00c19c5328386ae8325461060bdd059a876f41746082506714c20e10020d5d0bae8238c11fa09a30f82822942d9a1f6d062285a3412821df49281c20044c060d41066087c24192a09250bdc828624c073ebd110182c242e121ec09101c365411ca09b104224d00e3f120d951efe830643b7a0d850f428aff413a21729052c8231257fb1dcd16b485bd43d813dfd85d18239410321dbc92fec7f8c17c60d950ede83064103208e4977ec20043da23b450ee64ebf63d262cfd04298cb0452c2179a967ec7a4c19d616eb0fe9858cc1236085b1b644fdf61002083905ec8588476fb08e10b404adf64e1208391c24877a411c92d7d8f4987ff452b23a7d124885bac2c66085b13648b8b26cfb1e930f218bfe274fb34bd11568265a64fb0c01042487cc411620d890b2b491f667021f6c9c3ec2d643c71287d84ac878e260fb08010ef2828945d792fbd8f1c8bb9418f60bd304318b5e2677b0b5d05ad87b6c5142175b04ed85eec3c8e1e3910dec77f412793ebd8bc882ee25d7b1ef10b6287aa41a420a58955ec357417ba1f03067587f4c17d534bd86ae894f46ada1fd305f58246c18461e43059e8b8b4459a0bdd04be893342e3a099d16b68d9924a7b2e3d0b2e85c745c5a3aec909ec2c142c2d3e3d843185a4a5c7b0d5d0f498e4745c5a338111ee8f81410a6099d0bcd87e6c14b62d1d0fe9830cc1666091b045587bcc18460b3d1a948e36247bb08010fc4835742e3a1e5d129c829b4102a2d1d04e885ca43da2271d0fe985f4c11e61df306058262c14961dcb0f9582a6c2f36165b0b408c7342da61641061185d8c3cfa0b1b0b8d82f7414b216330499834f42ee616cb0b0b8f5b47772385d0bd08cee419c60a250462836543e1216850b824e17660ba089716ce4c17618020b5d0fb4823a43e1e178f04278593c129e0a3905d2896725b3b1627069b8a6724b3b17bb1532831ea533b0cff05d28ea7416fe1717134e4da7618120b88934ecfae451393a9d85ae8264c1646257904b78324c1ab21ec71c4ecc4043c71289d86008a28414821e171ada835645e69271d86ae82fac12360c23059e87a347fb12d1d96728246c3fa630989c8ec7a4c3c860c23048d8b0943fa6099d0bcd894e410a608150400835743c860c23048d8346c16361fd30619858cc2fa608f30ef982c2c3b961f2b0b2d8322c3fd62b190b69827443da21e7d059c85a0467b21791045e82ee275db1e931f02886e41aba1e9305f58246c18460b3d05ee8214c12fa1f9b1266830cc133a08ab1a66823346cca09969eb6c8d3452592d6d84668e3e26adb1e930479877cc3b961f2b0bcd8214c2e3a2b190668894e274db08010fc4835741ad60b6b0fb58a6e43fa60c33049985c742fa608f30f95833ac2f36165b0af9821cc2e360c23059e8986417ba3ad90fa88334440521e7d0f4685a043d9216310b6982504513122ad856182f0c715a0d6b0fe98b7a2715b1e93180688b243fa60bb305958246c5aca0a1d1e9c8214c19a20c31133485a4459d1252d84df82c0c3d9d292d981682b0c3d2621511dc64b8b619d60aeb0b7587f4c18661633048d82fcc179608ab05798216c639a0c229816cee3419d60aeb0b7587f4c1866163306b58246c17e60bcb045582bcc10b60c23055f8c73610020d5d0f498214c2e3a2b190b2e8e36412fa2eb49166ce8d4799b1e5d0b8e8f812699b38f912a2493363f121e930b2e894e43cba2ce50f46832a42d9a3fd904558cd36670a085291a6c35743d2608951b28823cc19e60af30f7987f4c1866163305998246c3cb616eb052d892443d9e3ff9052182f0c10a60bdd0b8e8e262409b0a8d109a8dad4471a278d86348265a771b24910ae74ae3667022491061748e365b1a0b7f16464b636109209930b328799412ca17171c468233c751a35b505ac88cd2751b0d43058c824e46ee20c789e46ca03467012c8d9a068265c2b9e388d92488b8d419d616eb04f587f4c2c660b3305d982bcc1a6626349186c7f2417593d0d85ae8264c140e09070bad85b6c188e15c70f63824f46c1b1e531b1085b8c15252a0d860082d742eea15fd1c504b03610b627c89a06c265c7fea200d1406c94d4601b0ac31d024803667020cfe9ffac7e2410920d5d05ae87a4c3bc631751d1a87f4c11e61e2b0f9585e6c2e1a08530b8e8eb642b9a0d3d059e833446b6a0c230f6482d642e3617c90f1c824cc179217bb063d87dac122a175b0b6d8b0942ef615c70f63829b4100a362104fe82a4a72eb1f5110148d66262eb1e930ba182b0c118621510fc4821241aba1e9305ee834f46b6a0b590f1c85eec2eb608530bbd85e6c14b608050fe982ccc122a31350f7982f2419a23ed09adac2d74127a22051f0a8311a636b175b11e0486d62b9a16cd175ac2c843ce936b586ae8780c18060bdd067585bac13d61fd30b1982ccc17660af306998d944666a0996979ac87543c7236211d9ac5eec2eb615c6999acae646bd123358f1c8af242ff12d358f018300c17b9253586ae833ac3fa62a34989ac246c79a921359a2a888d27c6b094306114b8d6492236e11884498d6662a0a309d1ac3574546b081b048d8a712446b343504cb82b442cdd3435946a8ce046baa091b0fe9823cc1616168b0ee5878ac3e563651069c85c3458ca22250f0b4d756132e0c691e6a87f4c520a241890eac3004152628a10f6385b6c18f609390f1c8346479413cd5855982ecc13560bab06b58805251ab08010fc487a4c19d60aeb0b7587f4c1866) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172b0bc64d0ee144a27da921dc267c70773f9b10d54a0ee3d261f2b0bcd8214c1586171d0ae649f6e10021f8906ae835a42ed20d0f06c787b243bca1ef104624a76e6666249116504876e18020b5d0682824e43c720b5906ac881e265b71f35050085fc279b7081d18e84b36e3de20ac49a6dc23ec13f608850ee24a36e18020c110bf0829027eb71f890f498d26c13da1f7f04cf8fe6c11be21aa9eadc8fc410912d5b9ed887b6c60b62e5a9cadc5bb415da163e98adc264c138e17c71b064b96e4cb60b5c9b2dc5a442c61265b85ad87b6c42a628a10bad8276c3ba616e306638791c6c29285b9fcd8954a60b709db0f238ec027f373d9b0f494be6e3e56179b136485b3277371ee90af4823926737082505b2836527b372a0b06b54b66e16ba0b5b066d87b6c2eb60adb04ed8331c178e1e471b108946c152621530b4985b8c4c292c9b84728365269372deb06ae8fc6c13ba15dd0b738f46a7e3708df0f47820043f123d1b0f088e74c6036240a9e8dc7dfc133e0937130d4946e4a020b5c9c8dc2d74147621eb0bad87a0c19062fb89b0dc2f1c4225261b9e0d85c6c12661f6b12c08efaa783716231bc289a2c4b0229589c0dc21cc4c22165c980dcde14186a0d1b1f88829326fd70a410bb885e2277d733eb13458954a67d71e0311f5cc4444aa53deb9dc08abe25bd71e8f1df987ff47a561f7f16754c7ae2f1221eb851d824ec2eb609db0ae38271c76412aeb8bd582dac432122eb9884828c279d717b112244b3ae4ad608030b018cdac4d16095d0f368357448160bdd15a9833ac681623d299b5c7c7c15be3733059588c2c2e55256b97558960468d60903046f8d9aa7cd72af10b7d4b9ae616608009b35c924448160ceb1ce987f4c11963333049b8b5f268d70d5d1ed5886ac66660ccb0b65830cc1266172b0b8d8308c58a608c30f9e8aaf27b570d5d046e85b746e661f030b95830cc2fd521ab849b8359c4aa52eab86ae87a4c1ad60b6b0fb5823ac3fa60c33049982ccc2f36172b0b8d87b2c6e660c23199989a2c15861f3d0bc682c3410a5232b859682eb27a5708010fe283254785616010f00834043efe3a2b059a8240c133e250a9d15c9a2c4b02099f16be488ae7e220d1a9e15cfe2c70960c330419833cc1916172b057587e6c73a637330fbf8200418021f8906ae87a4c78960d3d0b018240c3e7a08bd0bc682c3464961f6b049985c6c18461ec305618214c3f4a0a6504d38275c2bae170f044f82e7c2f3e085f0f2485d24153e0d770fa78317c2d3e17af06dc85a0414223bb9047688804104233bd157c82904136a3ed29925c25746ea62c529e25c357417ba268b106982572709717ab05b58257418261f6c9fc5c267c11be1f890f498c62c2d9216e71ce982cac2e561fd3061985e6c1a362ff898c5c7dfc6916268b12c0824dc4aa5268b86ae835ac3ed61fd30499833ac2e3637f29a45c20043f120d5d048187cf42e7a250b049885cc419920bad04d5836ac46171fd3061985e6c16d63cd89285cb82c2f1a172b061982dac4b023a7c9705c7a4c161a380516be8a82e3fa61f6b0bcd824cc2e362ff89a05c7f4c7009240b86ae82cac2e561fd30619833ac1a3637f385ee8230c18453bf38b118246c1a360b1b0b8d87f4c18661633049985f4c3e661e7304798302c1616168b067585e6c2ce615f30ae585cac1b560cb30fd58266c2d961f6b12c08597412ba171d0f8e8e74c77a63d331b998a2cc2e2a0c9504cf8c5ca52e71ec504524c5ce10020d5d11d987db42e4a162506928ebf42d6e1f5d1d4085a0414e20bf10f9a824a46da234990bc6826441a720b4d04668578413f232a291d9c357443660a4d049a82ab417ba09290b5b8ea0243671e931a5989acc2d6e08529359c7e241aba1e93182987b243c460d2311864d2ce1aba09350fbf82f72516733331f994c2ce18421e2104e64fcce3d262f338fbf8214a6e67080106ae82b543daa178c9999c7e2442661e929e99c20043f121e930f008340470662e331099c219418ca0d949719c7e241aba1e93182987b243c46092305c88584c149a0d350fb64e0ce10021f89064a8267c3d920b91049482b0414993bd386ae82b742dba35d291e9c20042f1a08c106264d74e133e3afc92e9c571c3ca539d3840087e243c220b1106264fb4e3b861e9d0bdd821ec18f60a7b0bad82b6c2db609db069d85a1c3c760d07069689fc241a708c304018308c6ea71f6d058d858cc3f552b5386ae8df0413960b2b048d87cd458a525539e668c14c3d1e2d7c98a9c30cc2c95215384c982d6c19b6175b056d8331c178e1e531b108f8f278a709e319704b14e69320c229a29c341450f92453860087f843bc20a409829cb3f47c2637930f478884a6f271e930b8a87a3c62c2201115518cb042e4a0c2505928246c16361fd30b19877cc3e560a9b0bcd8596c18561fab0429820043f120ac30b8e85b4c2cba081d050e87b245dfa16810fb68338c11c20a35063a8b4027a2709a306224b44e1476093b0bad8276c2b8e09c71089cd88411253e138f49823cc3de61fd305998246c14b636c89109c7e241aba316110088aa8c6582091b068d82c6c2e361fd30619858cc126608f30ef987cac2cb60b4b0af58242c3f5616cb12b18938c17ba08c31d718c68c3d913ae386ae87c7475fa0815177e85b4c19fa32609271c20043f1231a30f6487c742cba081d1d7e82b0c102a0d95177e8adf42d020be91fbe87db24ac73c6305218c68c10021f890f6487c7475fa0ac3040a8bbf42da635430b404f18e1aba0bdd0fc48357411860a23048d87f4c11e61f2b0ef58596c5d463261067e82bf463461ec90f8e87734195216d31d7e4c68e143a165d0b8e8ebf25d4708590b3a85bf43ec63afc9551c8a8c75f932a3862c83282454708010fc4835741586171d167e8288c2cba091b068d82c6c2e36081d050e87f4c186616330499823cc3be60c0b05858262c3b961f2b054d8596c2e66080b06458212c1696172b0af58326c2ee6094b061587eac2d961ec9040a85b4c5dfa) (ReplayFast.packedGroup 6 0x1ee50f2982f2416a60b290fbf820043f121e9311e782a0411920b5705f385b5c2e0638cf0b708214c462e179b0fcc8c53a479f2dcf0ae74f73e65321fca96e7c20042e0638cf19678b33c2dc21e610f8b886042d021fa9060e893e42fa532cf858b8a7ec18d233329667ca8142c4630cf05114e33e3c4a0c2505b74c33e10020d5d11a78cd3c2e0216dd12408891c7e61334f99b88f93a469f1fa906348d94443020d17047985e64629f1fd30b0587f627c9f095d11648b15c3fa626269d27c2d7413261dc3059185c8c3fba344f85c18324a489f3f8f05ae4e13e16ba3b8f13c78c1dc7f1f093d1b108e03c11a9278f8f968963a771f172f06d787cbc165e3b0104968f6c45da1258f847f82d743d3a093d1b108235413ca1ee5058e82afc176a1e5106a187934129a0c8d0496878fa711f1fd30be98c422611f0c0105c48270413112f0f84d787d5c2e5e0d2f0f1787cbc1a9e39e105da83094621e0b2f1ed8891da621f166d0b818903c3fb2160b04858342c3fa616330599833ac1636162b16204903e2dc216169c07c99dc4aee2d770b4f859fc2c6e161f04e7830946dee16e10f4b48fde18020b5d04c985e0c108616bf0f578e3443ca217890ae0829e26def0b5d049e8d8841a7a08d512bb8a3dc2e5e08af05da85dc4466d28f784c9827943ca60b5316bb85d7c2c3e09cf1cf085c0c3fb232990b054b5de2ee217b5119b495de165e0a3f0b4c8279419ca1ee50f288350c7d6d267786008f6c42f1217710be0829fc197e15bf123bcec0470ef092d06864a1de2eb60d7a983bc2efc3d7e096f0f9f836bc3cfe09050496832d457ae2b370bad8236c14760a070fad82cec7b6227f09f5bc300416ba29370597828fc3f5e163f04828af5c2eb60d87159b8236c3eb609870523829042e5a093d0bb8836d4726d2b3785dd87dec47ad233785ae8261c148e172d049e8e4de14c60c6c949bc7a744eae2cd70537832fc2b7e08af0482824b457ae175b06bd87c1c3f0e17470663825e4163a1e551eeb82534156a080d05b185a4a57af0dbb0bbd88f5e2db208049eebc300463ae08050b6c836ec5dae0bba98ebc30042ef61f7b176bc5d6c11b60a3b0f8387d6c2f12094d0be08290259af0c0116ad8909c76020c470f2385d6c13b60a3b0f6d8dfaa4eaf165505aa8f56c1a760b3b0f9d85d6c11b616db06bd82eec3ef6097b04bc85b642e7217f905174e95e1aba16bd041c8969c3fa6160a962bc7a4c40ae1fd90b0587f4c2f362f32902bc20043f120d5d0f4987df411f23717041c8582c3c161fd30619823cc18160b0b0f1587cac1436179b06458306c138608530fae8c25c75021de50b54832a43cb208a1158b4c25e3f120a1d0b148d49c1285371786ae85af43efe2316958bc7b343d1a170c918bc357462a21e92968bc58cc2dd53517854488cec3cb939178400858c414621f4112234f85e10021f890498834c43e120a56950bc2e247ac20c0905204f05e2d520c9c960bc20043f120d5d04b48cdc417ba165d067582bac2dd609eb050e87f4c1866163305998582c1a9608cb05f982bcc1a661fd906ca87b24773616811d73c34842e421ea89973c20041aba091b058d87f4c2c660ceb048582f7412d208389fb3c7e241aba0a430b118246c1a360b1b0b8d87f4c186616330499878ac1696172b048585b2c3e1a083906ca856f43bd2084d05148239278cf0c0105ae857543baa0bd504af82d7c3c9a092d0f838edc4179927a78b37832bc120a33a78f5d835ec3d32097896d3c5e642be216c492d3c35743d260ceb0bcd8214c666629db056585af42c66090b041c4ca9e1aba37c113134f29e3fa6179a9653c35743d26337112c08dc9c17ba0a430b118a76c640937278f49833ac2dd61fd30b198232c10b6333304294d49e107209b9048582ce42c661779058d8288a5c4f16e905b285e124c4f160b04658206c1236083906ca8588c2d7209429213c300410920b5d172d8a51c2f120b890bb8835c414821ff110634cf1e16ba0a3b049d85d6c13b60c470ae38271c6c420a9319f08278c127936c78479833cc3fa60c3306b5879ac193a1e5c9663c288c199a0bf49263c20042c620a310fa88ecc2418f0bc9069d85cec1176175b056d8276c198e16470be38b51e6c42169305318218c648d294785ae828ec127621eb0bad8276c14c6086306238c91e62b6093c9123c23ac708e0b330f6583652488f0d210b404e11e1ad6176b0fb587f4c2c660933050d8242c2e361fd90511823e413853d878479833cc3fa60c3306b5879ac630f0c9d0b2e4861e3ed6165c9f43c20043f12365b051882aa416a2165d0b408f21e1ad61fd30be94d21e3f1216cb0f65824cc166608730475828c46e0f0aa90b2e49c1e3cc23b7c9d83c83ec2fe92b0786198cc1e3cd60c9c9183c2ecc12360a3105668288a4a0f173b056d8336c2c8e2453128d89a525c0f080106a0858624c0f080106b587dac3fa609330ef9821cc3d520c3105108ac22500f29c11d804c01e3d521fd30ef94ffee3c16090b0619858cc16960acb164d4cfee3ee21e6316cd8e46c48a6178892fdc3654732217d294fdc332c2d9621fb8619824cc1836171b137dc250c2c453afb8f148365255f70a470b238236c15b61f7b0f3d893ee2e721ff89c7dc7f2c1ad609f5107dc363412b93f7b8b9085a025ef71df105624ddee5422080093bdcacec2f521fa906348267c3d262a7b05938795c1b1e0c4f1b28823cc3de61fd305998246c14b62ff8953dc200477760da70eeb82b7c17be0d010b808d0043fa60b2b048d8dccc18460ac31e9c4eeee3efe33ba95ddc7f4c11e533bb84cf886ec2f3a0d7f125d820043f12091105888f2ea437722bb0fc4835743d2609ed0af6877b474760c5c915dc289c49753cbb9ce982cac3fa6283a925dc24dc3f121ec9047987bcc3fa60b33048d8296c7ff13b3b969a8357256771f7f129d4ccee12ba233b9d0885dca7a7708890b44828942fe1253b846f87e241aba1e93121d827b43bda0d8f12c08e8ee62220b6b1345830cc3e7a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33090f495ee86fb421f88add0c33ac2dd64ba18fe9858cc1ad63a3521d0c216cfa017da18b9487ca44c0e0a30a6d0c200445d63109252089eba8b43387d1ada5e6861a4e0ced04b35a686bd42091b0b8d88e143fa60933050e93402bd431e930b118288c148660010fa18214c2f36085b0fe9858cc11361e9b0b758cd0285431f890f49821ac1ad6091b04ae87974144608d30b0e8214c18921f9b042d830cc2c661e6b0b758909419396f2186ae85d74197a0ae3050959c861aba1e93067585e6cfa023051042985dac483e17530b19832f413360a12a690c246c2e3655218fe9824cc3ed63c48bc90c2cbc3f5e0a1f067785b3c475e0a1504ac833941232080504bc8a1dc2ef556219cad823dc11da16f6bd10c35743d265bc1381083074d04267010f2e8d4243fa61fcb048d85fd417ea0a230b1a85df411a62316b410c7bdc2dda1e3eb810c2574470a0d6b05b58588c14461fd3061982aac19d6179b06d582cb497815bc18f7b82bb43f7d4bc186ae87a4cde822790b1e0c20043f120c910fe485a0412420888bae0c7e243d2608d3055483272f3831f890f498288c11a608530fcd899a418660acd394057b06183a081d39608265aed831fd30fe58246c17ea17f5051185df42c6a6000b960c20043f1255012240835ac16d6176b0fb587f4c186616330499823cc2d661773043987b242c620a310b94859442e820888b7a0c3574157a0cbd0f5655d0610021f892aa08246c16361fd30b19879cc6a12177306158312418520bf5044487c842fe155418fc487a4c1446740104698214c2f361f9b0fe9830cc3f96086b0f358b31c2c3a0c49064e559062fea0abd0b115190616ba21eb2d20c318c2cc63246a520c5f64184a0d210f2c58906124a0b25056b85d5c19ca0d833dc05d1061aba5441957787f4c12361e9b0b118288c12261e13065e82df4c00140418bbe82fd2ff0316330bb985a22df031e930bcd8dfe43fca0852b3c0c7f4c11e61ec8bdc0c7a742c120a25049282c943e4a1ed7056b85d5c2f6e091905828791415f616fb0bad8236c2b8e16bb0fdd82fec158e36210f34830e4152615c5046a53a061aba1e931dff8588c14460a4305c6858c4613e0bb2b940c2aa4660d52818fc4826447d0e1ec8be40c7e242c520b8d0b0e5320615520a30ba40c5d042d0154818fc48e3c44de144818fc487a4c12ba1e5d060e8d4243fa60bb3048d88c1c14620a232780c2aa411a636c70f6459c061ad6176b0fb587f4c2c6609330675830ac2e362c40a180c31f443797d018f498dbc43cb96d01860e934063ed63448ba80c32d470ed5501840087e247a624e01182885e6c10b60a5b0fe9858cc16660bb3051987bcc4c614e01840087e2412361f1b0fe982ccc2fa608f31998528061002091b1dff87f4c16c20c6115f0570063d266c019dc88288a98030b611e745d0061aba1e930b118288c6f0a60010fa185df410a63ca71c7d580061aba1e9305ee88c5c19d608d310824effe10021f89048d87c6c3fa60b330be9823cc18e6307e94ffc7a4c4f5e3c7f175787f4c487e1631138f8588c14460a4305c688c5c69ff08d30b2e493fe148627909c7fc7e241aba1e93193f8290c17ba08530fa18288c1a360b1b0b8d830cc2c6609330b9587eac3ed61f8d050e8a7bc3d921e5d040a85b4c3ec61f6c993fc588c4456084c9e3fc20043f1217d304798c4245d5e307f8b188aefc14613fbf840087e245c6a22eb0b188aefe6cb60991128848efe5d7e1f889edfc34ec2e7608bb0bad82b6c13b60cc70b2385f1c5e7d2ebf8554823445b5e165c9d5fc20fc571a0c5706758b8d456a12cbf8b188d2fe19d61fd305d94e2fe7a7e3b3e945fc35742cbe3c811d8482f725e7f0b5d0bd28b51a4e7f2a9f1d1a4ecfe2f4a2426959fc35fc5b3e08df1b1f4f4fe2f4a2d5a969fc35c45581353f8f72835c45c7d393f8f498214c1286179b0fe98206a5c7f091d06944d8fe4f1a27de931fc7e241aba1629148f858742d7a0c6b1d0f820e2487f091b058d87f4c2c6617d304858bf7e107239170fec49f7e79be1fd30b058232c1ad6091b0b118288c75be09971884828cc2c660af3042d8ea7a6dbf26c11ead49b7e10b62a9e9d6fc35744e3e08390b5e8a87a79bf17d30479859ac71bd24df85a98214a71bf205f19b88babc132e08010fc487a4c45d61631184a8997c15521ec90648828a42d020d210fec8242c2c660acb06ca82b4c4fdd265f840087e242cba16290f6482d44195216810fa0820e41216305f8b198fe7a40bf310904cb4fe7e3f120acb053585dac1b2a165d0f1485872473f1e1d0bad8974a5b3f1e930f8f82e4c67de333304658a7ec3fa625a70be98c424162d3a9f9b288aa7e3d260853114fc7e243d260cd3046983654498a1e290b2e4c27e3fa60ceb0bcd89e425e3f1fd10ff88b1ba4e3f0d5d0b058246c663f1fd90fbe8288a7a3f0d5d1b288b41411e61f7d18a74a47e3d2629fb150f8250c66661f4310dc8206a743f0c330f054a87e1aba0bdd1973833ac2c461fd31d574907e16d621fb0fb54a07e12ba238505b58588c18660c1b04a149fbe782e1f889df7c234c18b92bef8b0e8257267df0c69058b48fbe2fea0bf5045085b042d0125ef93838200273df179b14f7c7e243d2608531a848234c15a61e2910908288a55df1e5d1eb788b2245df080106ae82b542daa08dd04fa820ac18560c330b198306c163626fa93b7c35741036091b0f4d886242c453d6f8f498234c3ea60a231ac88784a52df2cfd12124c5be7e621ec890b7c23cc15e61ef30fe9858cc1666091b0f4d85bac14b632f09637c28ec1af61dfb050387c1c1b0e1f8706a38331c575e26ae93d7c35ac711e337095d7c59bc120a0cae91d7c7ebc120a0b2e96d7c7e243d263a3504e18334c75f6161c90d7c58743fa6086a9757c2ecc4f8236b09357caabc2cdd3aaf840d8250a555f0c01042482d7413262b37046d87d6c16760b0705238771c14823d5b0b2088fdc709e0cf51d27824f46c42244f069e823542cda2f0f06b28279419ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58b0bca4c7e243d264a49068785d2417263b3b067582bac3fa60c3305d9821ac3cd616310b0e83274f9020a8d13bd529263f121ec90554828c4176617b30fd987f4c186616330f3995622c89308f3067987f4c18660bb30435835ac12361e6b0518858c43cba095d3e408308c159a75c0b3c4c7e24189265890f2e825742c52163105d985ecc3f661fd30619858cc3ce608f32ac4c772cbbe165898fc4835ac2ed61f6b0fe9858cc12661e730bb9821cc2c621fc91e9d5ba2610021f8906ae9282412d20d6905b48343c12020b013c84835ac16d6176b0fb587f4c186616330499879cc11e60a4b0ee582a6c2f36165b0b598322c2ee60c2b0439828c42c626709062487ac47a7567098fc487a4c3d92343b0554832a419a2172906718d45c12ea0c950afa820d42ca20db9042982f0c2da579098fc487a4c3cba20b11e248c9243fa60bb3051882aa43d920cf31b63830cc11a60ad304d987a2c2df20bd0a504c7e243d2658b10ba482e4c767635e9067582bac13d61fd3061982ccc17660d6b0f35834cc3cba3cdb064e8931cbfe17ff1a64087972bfe30acd1d1a5bfc63f121e5d04ae9fbc43fa61e7304798772cabe216290b1885ecc3f660c330b19977c62ce615cb0bb9830ac9ae155f18fc48ea0415520a310bd987ecc186616330b3985dcc18567e70bf78c7e241766086b048d828c42c620aa90b149f20475020c2305668db1ae5e30cc7056385d6c11b61e8705c385cb43f594cf18fbf8359c3d1e78f10f1f513c6174a2d9abc78c58b43c060c0305b69fac417ce0b170f8b9fdc676760ceb057585bacc5c21fd30619858cc14e60d7304e587f2c1ad6097305e582bcc10b6095d3938935c610021f893f3883124143a0c291d6482224144a17f1050087c84116a15f4bf38c20043f121ec9045487c74151208890492859c414020ac104ba857d2e4e31f890f49882c46fe142718ae787dfc132e08010fc4878b490e21f0104408784410ce6871965f8ecea90e36fb106bb827dc3f6e1777052b9dac411ed6fb186d2824dc3d1e7bb0abd8c7e243f920a2906225eec6fd6256b10fd285c3c3e3e179f054f8914c1a063b3b066d8317c19d60adb2fc88a2843fa60bc70bb78232c6c42333304128f14c103d7eb1856f824fc4b0229111d9d5dac63c0658b0ab58d12c43c7d66b18b2e91ac61b2a0ad3064e56ac63d2633810b018200c19d63d3131708e814517e1fd30469835ac746a0a1d04ae512c63c0608df2c58c20043f1235e91d9d833ac15d616eb04f58f4c43fa60c330b1982ccc1766086b06b58206c12361e6b0579834cc2c6233352c988312415520b510f2e859742d02166d3c98cd96c2c3959318fc487b242c5209910b2e9d7047c6941318bd487ea410d20c6926188205c3f2e0a2705f3988c42dd6163305798365c162e3650b118d70c467721f171d9d570c62d9e0ccf1d9d530c612060a030b8185cfc10ce0c8f041b8a2fad0630ce5048c82512e0630d6d3a20540c615123ac9045487b22ffa30b5d04c99c74416fe5dd10b1e878f41646172304f3836dc2fee1f3f0fff8324c7b622b8106635774619fe09ef05b385dfc19be098f0f7b8367cbf220d371ed8878fae3a3098f28e8c2d7413264cd10b1e82c8c2e460a530b298279c1b6e17f70bf787ffc19260cc704e385d6c13b60b5b069d824ecd9a33d5b37f05334619be0b670f7b9a8442efe0cff04f782dfc1b3e70d1b32882d72a1a36f510f7b5834618020b5d0663927843d8d6f51aba885e941b4a0c2eaba8c263c9f21675185d782c144d2a09192688824e42f760c7b0bad85b6c16b61e3b37f05b5466b6a45a106ba829ec4492090ca2a8c2d743eaa0b551ead834ec2e76175b056d85eec198e1647049c878e4152643010b4959946b8a21f551ead834ec2e7608bb0bad82b6c13b60cc70b239a782b8a34c111b1093784c0220b5d051d8331cdfc216930b9d822ec2cc60c63056d8276c2c8e3246afc8c336c75c24de0a7c8da244f7224c910f2f82844159d7b9185ae92e442c7a4c90a5c8d32441802084905ae857543baa1fa70feb8327c3cbe09df0eef830fc17020a3d0567823bca8c21e0d05038241c1a0e175b0b6d8276c1a760dbb0ae3878ec3d8e0a7b1ead8d884171217890b49825c42c8a0bc904048a2429923789124485d2461a7e0a1105e7592462eae0a11061b5e2463c7e0a110ae75a246d0420cfea448c2d7413264e110faa82d54b6220b2305298594c13ce0db70fff91c462d2627051ead56c46d4224d1105bf82d9c2efe09ef05ae8573c1b3e41e11ead5344618020b5d061785ffc3bce0bff052f87fbc7ab60d3b0b9d85d6c15b617bb066d8591cd5c14e11867f823fcd4220b672d08518462eb615c71b1056846a42215ceb508c21242b921dc93470548462efe621185bf827bc1b3e70111b10930462b8e0bc70be385d6c15b609db051d8336c11766fe0b808d3784f7c260118bad834ec188e72e137f0c300410920b890bc482dc412e22608bdf0c3004147617bb066382e242f12169305b88591414821ea10b1c5378616ba0b5b0f6d85d6c13b60cc70f239a786b4821692a4f0c5d6c2db60c47063d9ab8283c30d3b0b9d85d6c15b617bb06638591c12721e39054987c6443796ae1849c8aa843c7172e1849d8276c8c8162e1867585bac3fa6163306b582bcc5f0974e186b587f4c1616179b0b2d9638680c20b38b470c2adc15ae17b7193e828ec1276175b04ed8311c8c814f618fc4835743d260b652cb082f742cfa0c230429995842e2a081505f287b243e0a0c1d0bd882e143d720928b2b0c35742cfa3898bcb0c22941b29596186ae82cf4117a0db8b8b0c20041aba096905b48240477815e618bb8835c449914e618fb287a4413715661840087e241aba0c810540824c41a620bdd064498986720a0ceaa130c59ec2ef624faae30c5d6c2db60b5b063d8bec2a8c30c3f0b7687dda88c309270b768579ab0c30d5d05ee8250c2cfa0c22a830c295c2dda0bb6a030c35743d2647a1061182cf410a60bdd0ff28e2628f43) (ReplayFast.packedGroup 6 0x7d010b1488b243f361fd3061982ecc3cd60c3105668327283f30beb048d87c0c14456ef9b37c9abe43efe72f8ab7cc86d4100166f986b595d643fa617d31d045abe616da0ae122ac5cbe61aba78791d048338412c217d30419828cc3c660d33174487f4c18661633049982ccc17661ff3044587e2c119609cb0595835ac1236089b0f3582bcc2e16092b042d85e2c13d664792e3c969e418460b3d0f9a965e4bcf20991050e87e3479b21f0cacbcc5ac42eca0d950f498214c13460be50f8287e12bcf31e191d1a87a443eca4e6106188365416f20b38ad3cc35741786167d155e87cf4553e0991050e82932b8f32ec905118ea7c9fb20a1d0b2e591e62eda33813a205e1e63f12575932ac882c42eda623922dc85f4c10660a330fe9830cc2c660bb306b98232c12e61e6b042d858c4d1521e9104c887f2414521629209485974193a27c91d1a596e650ee0978a2dcc7e243d2645d92bec82ecc2f661fb30439831cc3fa60c330b19824cc16661e73058585a2c13160a4b0ba58772c3c561f2b0b35833ac2f3615f304058212c2b96172b060d8326c3fd616cb0f8d89244b272165d379c87c24105255d906ca5bce610021f8906ae87a4c3c1246d9336c85c14162a0a290fb28214c11a61f530b8e8308c3e1a0b3d0f81961841afa1f8d06628cb6ab27308010fc4835743d260c290f148287445921f09236c8365482520be50ff28334c2fe20c23050082cf43c323e912c30588e63f121e932dec91764afb20bb30439831cc3fa609330599859ac2f3616cb0f8d8bb2414464fd90b2e97f663c5231f1116453f663d2608d3064e55f663f1216313fac87f243e115bd98be9828cc3fa6163305d98232c12360af3042d858c4144609911d4f5576615a63cd9064e517663f121e9306b985dcc3fa616330479859ac3f660acb0b189a2a414521629101499ac2cdb36cd906ca51b661aba1e930bb28365445920be5066987c1418461f85059e8268ad9b308010f49824a42cba0c910f488264415a61681069c85c34193a092104f8998a2feb308010b189a2a4192209210b4055d6610021f8906b585dac3ed61fd30b19824cc2fa617730439858c4d1520c910fe485a0412421f08b2acd18a48ab31f8904ae8eb242c5217730b18858cc3f656159a8749bda4f7321e2d23f482d6c3eb60cdb145097e442eb608db056d8281c198e08c705e38d8842d263c53065187a5cbfd2445905139ec6288b30d5d060e87ac42d120d7305b985dcc3fa60c330b1982aac2f3615cb06d582b2c99321f3d0bd65ee663f7e08010fc499664122208a7146d8289cbf2268a9055387ecc176209253fc059666f6322e8921148265ab33308010fc48924419d60aeb0fe9830cc176608cb06b5879ac132e1e2d3454858c412227b191c4683124145216290b2e9b2643c4a0b252ee85b2668d621e92a64cc30743d26082d05169026446561fd50b9a828342c822a0d126f8578a81331f890f49820a41b2a085305f28787aae330cb5050659c6614ae0b251f0b5ec6610021f89330c835ac2ed61f6b0fe9858cc126617d30479833ac2ee608730f6489244132e1e2d3454858c42e520b510b4085d042b9e0a11146d8b96c3dee6f690444598663f127b69287498fa43d9208f3057987f4c2c660bb306b9828cc132e1e2d3454858c48ed20cdb145097e445cb60adb37b482f1c6c423c5327f497fa6144a092505b753fa610020a890b4482484e90147e9946d8285af7d30b3d061156fa63f121e930554822744cd20852b1f4d23a48ed143e9b45482a246ae21fb2b6f4c20043f120d95046585b2c3fa609330be9821ccd15216310b9482d44d2521680bf74c20041aba68a905d985ecc3fa60c330be9823cc3be61dcb0f1587cac2cb6172b063587aa4cac2161d0b788aaf442ca1681059e87cf43e1a16910426523a65cb660e92874de2443ded60e9b7b48265cfed31e2d27b487972ded3096d0fdf53da63f120aa93454948a43f7d4769946d8573af6d31f8904ec8924419d60aeb0b75827ac3fa60c330b1982ccc17660d730b058352c1196086b0b258796c15e6085b069987b24f4d24e690b2e9b9a63c5a0996a734c7e2415525669b4548265accd32b310b2e519a6a8d21e92bd34dfea4145a1e2d0be183674173a4c690f1282c9480d25f91048b531a63d2644692a34c3654c8d308150429511a63d260b150429858742da654810bb18a28480d33db10ff35fea610021e9304c99daa416b60cdb145097e442eb60adb0bb18331c178e36211e2985a4c719e1e1f0ef2836545b4e0d650b408214c2c823b9b05a9877643ca60b990fd18254c132e3d310b18822444f4d76a99ed89f2a4132d66a9840087e243d260b15042985874113a5b290b94922a43e117ca98fc48fefcd1520aa90f2e8931412da1ef6a254d04c4ca5217030f1f5a2a63c5a0a30a454d02a4130a09b1122387762815308010b388239414020cc10f218faf46cfa1dd10fbc8308ab65308010f49836543d5216f10f788214c2d020ce31dcd85b4c3bb235510f2c594a684e24cf10f16920a43c7d6929840085d042d221f09182f85dca825308010f848365412420be50bf85d8a6192a0b090494598a6444a0c14a314c35ac3ed61fd3049985f4c10e66c28a914c2eccaa420872a114c7e2418922c713614c7e241462163131e0858a466754429a30885a4af053172905a89d20411114829840087e241a061e03060182db4cf921f010440878442dce6870b3e4c20043f121f7f35649772419020a810498834c4111262611d9d57726eb924ac8b6e4c2b0c2d860bd0bae4c20043f120d5d056a85b543bba1f1f068085c042bea1fcb061587f4c2c661fb30bb5828c42c621e5d04ae82aa42c523400b564c363cfd614ac9b74499124fa920d6b05b585dac3ed61fd30619858cc126617d30ee5833ac2ce617730615821cc1462163125a49bd241a1e3b3ab7a4c20043f121ec93f3885ca46a2e0889049285d042ce14b49840087e243c926789058098f02fa9308010fc48797412ba79490f2499e241602))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81d386a879746a121fd30fe5891043c7d7bd58f1f96f56e7aa6bd584ae955043cb973d586b58f29c89a963d5acea8f6c4e1a23b0106238591c2eb60adb051d85cecf3ab3d5b3fb2567563db6305b2fc8527561aba3333046582b2c2d961fd30b19824cc19d625a7048585c6c663e0bdcbd6acb31cbf4a2440b56ac36ac1b594ad5bf2a939541aee0b2519998232c15961fd30b1985f4c8fc954d599b8963543cb944d586ae94c54e72958d58f4993a94c42a3508b86ac20041aba1e9306b582dac2ed61f6b19b88cf443fa60c330b19824cc3c4a0c25120f8302c1556179b0b39836ac1216171b0bae82cb410a60a230b1185b0c197a16bd055e85f641b5a1e590500821c2fcab09f712c082c9466e14e558f4987bdc164a5a14b32ac7e243c9209490be49e8543f8a0b250f12830941a6e7a212a2a87bdad8ab0c470ae38ec047641545585bf823fcd0a944558faa8f56c4e0a0892b42ad41543f7e7055860e9c082a0ab1f2d394a8367c1aba177f28ca94e541ad61f6b298a91e563fa60933067585e6c2e367395ae0082f72a72b0d5d04ae87974aa822a05204a85d74b629759596ad93a52ab2b160b048587f4c2c66179b0bb582c6ce32b7d0105115465616ce0cdf04f7878fcbd2b2d5b0fb893a56e1a23b0106238591c2eb60adb051d85cec7ab61788b94ac300410920b5d0fb4833a43e4e1f0f0b478243c2c1e1e630fb882d1415f616fb244ac5d6c11b60d3b0b1d90052812b1f89270a87d0c14461f1b11c282ccc2c520c730b188265ab62b531504ae87974183a7514a98ac35742ed61f6b0b19824cc1856171b2b205d45610020d5d0b8e9550412360b1b0fe9858cc3b96090b061585fd417ea15bd1ce2825d29c2b0d5d300082f741446296106755e8563d265a1599b8825743cba39ef2752988563fa608d31a205f05611e60af30fe9858cc14667014aa0ac2ecc10d6091b1183858c42c467c810b2e5c0561766160b17ef580565a7e2cd6a00acf56c1792080904c45bf9612160c2b041c87f6447de0800a3f2c20042ee6090b0b4482a2410721fd906608fdea87cb17c926528265abbcb17c926525b79614762fc124f25d7963f1217d3051987f4c2c660d6b05798c5ba93cb0b5d051d878ec127621eb0bad85b6c13b615c7063d8271c6c4209390f1c90c0415256ae586008aa8416b972e584008788412e962e586008212449820ced06238591c3c8e175b056d8276c1476173b0f6d8f56c17920b890bc487fc453e17f65950b83002becb4c0104005bd963f1263650f64823cc15e61fd30b1982ecc1ae60a330b1893fa4d15163658fc4995943cba35170fb585ca4126608733454595963f1208a9055490fa2b2cb392104005a59616ba09930ee1834ec1676173b045d85d6c11b60adb04ed8351c198e15fb067d85f1c6c4208930f3182ef410c6088505c18794c3dfa1e150ee25d196164a0bd8aa32d3f64144564658f3f832d43d7d78659b82833fab0cb25530edf5a196142e0ba5062b5c19616320d191150581961ad64065a1d2886e2ff4b092d2b8c57e9654424fd8b7d2c35ac165a1fd3055555e963f121e9321d28797412ba74410569878a46702299106ca50e963d260d6b0bb587dac3fa616330499833ac1336171b19c08784c2ea60a22b8d2c7c94164a0c2eb0d2c78e43eb21759103c57a96198e5c610f6353a963d2608530bcd8216c3fa61633048d85bac4922271f0b118e95c462d42a58b189a2a42c52202918c3532963d265bf90fe285c54192a1f25059282894124a70c506c982d4c864a0b6d057095c9418061e03256455c9610020d5d26a2882c412ba1e5d2ba082c0419ba1edd33c450c969a4a15cf0f1f8360c19fd4d2586cf823fcd04a0a6d04b682c242e12742505bf833fc19be177f04c7878fc157e0d370ae782d9c3c3e09ef0fdf913c43cc60cb5146d970942d2617551b108ecd45f615c2584c98331c473e72f0ba12c2644143a1631049485ecc186615f2b412dd7142f421e8f2012540962df236c120fc50096fc8a530504ae879743fda0a1d0b8e82dfc2efe0cff0f1f8dc141a6e0cdf04f782afc3b7e1fbf065a9d4043cc67504bae2c20043f120d5d0f499351412ba1e5d0b14830a4143a08d30b1882ecc2f661fb3063987f4c186616330599879cc2d16080b060d85dcc3fd61f1b04448288c184617f1059e87c0c1afa0b0105008248412861e190afc8fa42e18b098f20a282db415c25344bfa2c30ac2fe95f458424834ec13f60bc90b0a85f12ce8b17bb063d85d6c2db615c70f638d8843e2553458fc4935144162095d32a2858a42c614d45840094c1416026588b2a2c3574176608730fe9824cc3ed622c90fae82b74dfe1414586cf9b912fc8b096d2982882c2dc8b080106ae9941415ba1edd053e85d74de0a7b8506b582dac3ed653050fe9830cc12660a6d0b8485f4c2be608730b8d9d8a4d15240850448832443d220d51062185a041042175139c287ff41446174329429e482f70b1e9304ae85c2443725384b9c2c23fc9b09538585d98246c2c621e9104c88e4fc81094d858ae78eee419be0b670bbf833fc180208490f1f9ba143e620cb10ee482724c48208d6b742c2dfc13de5f91146d98344195e166f0f0f8d6d45f623b35120854a16f90a082f06c187ffaf90b0b5d0ae78360c77720983061f85ffc2f6e1de705d787fbc127a0ce51610996e4188d408586ae8308c2cfa1622b782c7e243d26162911648214c3fa6085b05d9858cc2c62730585198e822a60b0d6b0fb587f4c126617d304398e824d8517505b978910a4140d65058fbf835743d267bf9066e8c6e41aba5e0515029b7e4f7d20a22af02c7e242e1250052302858a456a222c8a302c5974d00a0a23048d8346c16361f1b0fe9830cc2c660b330be9823cc2cd615f30659831cc193a397534545a0161aba0b3d15028308aa00b32990fc487a4c176616313454858a42cba085305668ac1c3f357bf98f4788c5ab7f31e8f377c5afe6127217bb0fdd85d6c11b608fb0b7d83214d0616df98fc4825743cba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68a90bec87d0c16a21e58b68ec20041aba091b068d82c6c3e361fd30619858cc16661dcb0b598242c18560c733454858c416a21651046087d043bea17d9057e825d2d43b0cd11ae49a2a2e43b1f8905549d074acd1421d844b8315c2f2e08572d1a8245ae83b3f0505d9550763f1233711757936b4cd5a1ec90594832bc9bda77ed2752822742cba66ed0b36878faefdb0d5d05468954cb7da4bad165356fb61aba175d138f87f4cf9da099d275282054c1da1f430511537b699da45ed05468954ca9d945ed8fc48225c487e163134548288c2c46089106a882aa419a217430621859743fda3c66b376c3574133a4ea51462820541446162328d68a47c2d7a0838be76cd4242cb95ced8fa187d8c2da54cedadb68a7fc132d54ed86ae91eb4133a4ea5040a8fd9cc1da0a230fa198eb2c1db0d5d048d82c6c65ce1fd30b1987d0c2cb6090b0b69833f43fb15b6d869b82d9c10020c010fc4835743d3a4fad2bd68265c157e243f0b189a2a41446162304488354415520ca905a88334411a217430621859743b7e166f0656822b4125a090527528a47c16a60d3d0b5e820e42c161e0b1ffd87f4c18660a850be98212c2d020a450b2083594674e175b05ad8321c108e0a410b4e82dd42f994fad8f9698ab4132d57adb15687a5acf5b0cd1345451eb62cba089d275256eb618022101042452eb6102a089d1fb398eb617ba2c1711c8833aabb5b1fbf36d6c79b419fd4dad8f4994734446208390fe9827a41236271f051188c04dd5951ad8b058242c3fa616331a848fe7add5b231706698ca9aed5b16e928e6820e2cd5b08f30f7987f4c1666091b052d8288cccea1622b156c7e24f82a243f14ff858c4d1521ec905118588c4c7e3706bc56c7e24189217c93aba87f142e2a1725059287894184a652d0b3682dfc131e0d373196833faf65b0b5d04c98311c2b8e093d04b18794ac65b0cdf0f7b823fc13de0d9f05b385dfcb46a1e3eb296ddb34aa020b9724968355c9a99492d869b85c5c3dee084905ae8264c19fe642d0b1e82c8c2e4608a304f387f74187a17ef058f879fc88aa1f712b8685d6c1a7609fb05e48585410120bc4b216dc93419be1fbf05b38787c2efe09ef2816c2d743b864b0d0fb89d65413c6678d3ee685d6c14760afb06a38331c9bea09890f2a827142d267d8d05a25f73610920b5d069d8311c1792093d0404826242c7633c7046d85ef4170e2336a8e6c582c12161fd30b19833ac2f360b1b18285db36821a46cd37a68787a8d9b0c01042487e0410821f31065885724156e0db704c0836042f6e0ad70f1b8235c19ca1e6306a282bec2df6175b046d82f6c2c760ac7193e9b1542c216f4da6a68367c1802084905ae9d5342baa1fa7061f823bc3ebe1f770f3187dc4ddea0d87244a82e1a9a9b4d75043b5d5363dee0b5d04c9929341646172304518279c3fba0c3d0fff85fbc3cfe0daf222a833943ee20d452b8685bec2eb608db0b1d9d432949b624d3926c33fc8bea1fbeb126c2d9cbb1a0cff04f1827bc3f7e1f710bbf8212416ba63d533c6832bc19ca4df50bad834ec188e0bc9049e82024153209891f3585d12cf1b0b5d0ee1859547ab60d3b1edf85d6c15f60d470ba29f6363f7a0b82aec6d86342c5e0bef0f7787fbc5a2644553a869e7d42eb646f5066385d541125618d842482d7413266b0d0fc18210c2fba083d0bff829fc3d5e44550fb883394ae1a175b069d9d4341792163b049d85854101208db04ed97d142df609c706cc85d1411260ae9064c85d542fb263f50b05879bc3fa637f8ab86c770c14760d4706639efd4689d6b0d867f92c36c7aa445516899d4342eb60cc7044985d5491ea1fbeba86c300410920b5b069d827ecfeca0bc90b0a820242f8a308f29fa504361802084905ae8264c17da17ed0673822dc2f1e09df0b7f857fc17fe15f70ef78347c18fe16af0f31833943ee2086d06c382e1c2f0e175b046d8276c16b609fb062382b1c3df61745054c83264127a0a4104f18302415b26a34bdfac21241312178904048f8047b6153f5855082902c7eb0c0105ad85dec14820cd90ffc537d614760afb04c4827141a8945f58f31827baf3eb38bf14038f4fc6d3a2cd6b8fac2f1c2f8e0adb04ed8336c117679d4b77ac300416ba17d5047787dc418d946f584248b44c88aa48f5066385b1c2eb60adb069d823ec13f615c70bfd82f246c421615040482354178a0ce50442523d610920c9304499a59410aa1e551b1082f24568a0bc7040482b6c13120bc5067d87dc411094b7584c98d884644a1e52b1bac29441251437586ae8250c17ba27c1040d535d6e52a094ebabaccdc45d5e51750b19828cc121608390fec8e45c132d51758565825ac1636085b05118588cc8ea66750fe9971d2cceb0d5d0f498582c4e3e08390b5e9f1d419a608d3160b8a47af8eb08530f49571d65d92747527ec85972e8eb1f892fec87a4ac8eb1e930fb28c7c410a558758fc4858c4d1527c811b83541d610020d5d2bda825a41ad20d0f06c7956542fb157b58f4997ad4e36a41b505c98317c2e4a49d4b9dac25446a7d53b5869d85cec2eb60adb051d8336c7b620d88badac35ac12366bd4b2dac23cc15e61fd30b198246c2dd65bd4b8dac96043bfe172519b8506d6f42a1725067f57ad6ccaa46b50fe285e94fcaa62b52a6a51ad61a6e68b5365a9f954c56a54d505929e882c56b1e9305c9835dc164a49d4b65ac58242dda0aed225a8267cf44144b592c0824fcce02087eb45adc2d413be6f34b85ac3004816a0c41379a502d611fe6735064f9bcd616fe08ff04c78367c8e696735866f91cd695aa16092f1a8239c15fe258106b585dac3ed633710fe9858cc12661e250612833ac12160c2b0b8d857bc123e0a2331ea824fc2fea5c3505fa578d6133e54d50f1283094e46a0b670bbf9e8d613de5a35b1ea8787ad46b0893042a85f12e46b7835291ac246c2e361fd3049993402b86b080106ae8c3042efa08a105ee856f42fb178358f498288c806a16eb3170858cc11a62ef0a01adef54e042) (ReplayFast.packedGroup 6 0x175b0f839248cc2b249830ffa830349a4252291e6d82afc18461631062182244129949238400835741ad20b6905809e424151d5e238400835741a0a6a2306b482da419ba1edd28128303ad44708010fc496fa43d9208f322c187f4ca45222091e6d91b0cd15216312efe8e8d2f0471e1f04f796ff493fa1e8f25619260c13c64d211e248308c3fa60c4333e155f0ed5861f88b3e1c20043f12099305d9821acb40668a90b1897794f9020b8d0f648c92444123a351b6382a4416a61681041085d448d8644031b108794c3c3e09ef063185b94b7fa0d530fdd8236c104d46c38682859baf58759433da1878fad5870c4921f252b0e1aba0b5d0bdd89674ce8a175b24c18598c188e4d211e24824f418461fd3053e82cf417d61f02b861c288c8902091b058d87c6cc8921fd30b1982ccc2fa6177306399d10af6875343040b9ba0c14464d212ba054d0e10020d5d22a191204c89257410580833743dba678925245150e18061e0328c15650e3e2e75c90b2f5250e1aba0d6b0bb587dac3fa61633049985f4c11e61773061587fac10e6171b05118308c167a42430b6e9860c3e05424386ae9310c3dba71830f815310e132e7443840087e24d85268a90b189e0a43d916843a1f287b22908708df0f479560c132d60438f218308a80870bdd0fb18214abf07798339c198b829f071e9306b585dac3fa616330bcd8266c10a61f530f095ce0e2c0a798319b8833ac2dd61fd30b19835cc15e64dbcaac1c7814e405658399c08784a8b071e0532245e60e13b216051248956f2930778650f1f5c60e102e51838f0292b22c307080106ae82b542daa15f4b741c780c18067f70bb41c7e24143a1fc9062651a0e10021e4105a082132d507173b134a82b6c2c8e24c0b141c202c10964f02be41c97bce1055c838bdd8336c2c8e24c110ed5520e3f1222eb188482aa42c6216290f645220e11da2e5ab841c58b42e0675bcb041c5c0c4bde6fe4bf81c5bb4b8a15f038f1c9ab9412714f03970382912ee07175b06238946ace071f892fb290a92f60759651d6456c0e3c821650b581c20043f120d5d04408784412220bdd1a5f830c2da070d5d056f8960452220bdcb281c2be4182945038f8282112f2070d5d0f4982f742dd61633042d95e9410a541038400823cc15e61fd30b19822cc2dd63381068085c0413c15a038fc482ecc1ad67ff0b901d9564dec95203841f8340c2cbd42038fc482874b80723173601c22743d914c03938491f92e80724c110108a36ac8070d1d06a95100e18020b5d0ae38b1e4178d480399709eff2e0074085155e5400e18020b5d069d85cec2eb60adb0bdd8336c2c8e61a5049c51ff62dda7bfd99e39fd92b7fb0b5d049c878e45f621f190fac8c08287fb0adb0f3d5f7f62e7217f8aefec2a442ea21680a6fec5bb4e1a175fd84ac8285455f64261126085d6c2f763452a4fed675451b62fb12f5285eec4b3a175b0f718278cf65a6c54ab7edadf41afe7afca37ed58843fed7afda07e94bf4d34243bd0f9287bdaa5fb78650f1f9d6d4cb6a1fd3067596f541636171b11c2858cc126617730fb5879743dee4dbd051295d0281fb7055381092ef4103a577d2f609a242aefb43bd0f929def489021fe6adbec7c9412256b7d8b04835fca4fa6d7d3ebe58df612fe0ced045f5f5f63c7e0ced0fdf5b5f61aba1e933ada9e8843fa60ceb0bcd96f541a360b1b0b8d830cc2c660933064d830ac13361f6b0bfa8797419fe703106928214c3ea60a130f5e85e8aa4fb427d313edc1549779427daa3e9c1546a121fd306b591204132d547d8f2e835ac3ed61fd3049985e6c2e360a230b119a24480fb1e9333908214c14861f43270a5def61ad61f6b0fe9824cc2e360a2333908588a977b0d5d338087974ed823508a1dec7a4ce8823689203289dba9b7b50310fc45d6f613b255bda83a829b4133e1e8f06bf9a6f6f15a0b7f04c7950743f8a17150b9282c943c4a0c25341e87bdc1b3e0cff0f0f82d9cd87a0d37066f827bca17a16691ead834ec2eb60d470663922f43c7e177f0b3687efc3cc6502ca45ec2d74187a3a4ea85ec23fc2efe0c010f1f859b43f7e1f710f31940b415ca723d209e826242f120c0905208265c2b8255011dff85d14195e0a231bc282bec2df635510bad8236c2cde15c705fd82854120a3120a09ec2d743b86163b0f1d8b44c678e08db0b6d8278c170e0b47119b85ef41705723d85ad8336c2eb60adb0663937d46c356c3d869b910f411de17ef05f79e8d2887b0cdf047f85dfcb469683db01e95404132d703d946288d444989603d8fc493b743d9208f3067987bcc3fa60c33059982acc1766160b048d826cc3cd60a5b05118bb248bba1fe706cf85f9c2c4e5edd210e8325a8bbb08013454858c42ca20a010fa082f4419f217d8a0eec5e1c13b61efaaf6ec59b49fb224c4a76edc8741b3e0d370f7b8265cd43a5d5d0b3695274af3a0a230b1185d0c18867e9d0ff690374d152163106a88224416ce48dd1e338797a91bb1e3f047f85dfcaab960ddbd1a82eba81bb080106ae87a4c176617b30fd987f4c186616330ef98302c2f360c1b04858214c12861f430b5e93e72babb685d2cae8588cda3a1f6caaaec33d4f46a6dad342e87db2b2bb715d0bd98831410e5715d840083574d152163105a882344b8ba165d06b585dac3ed61fd30b19824cc2fa60c0b048585c6c2d020a230fa09bc72b8bb08013e40821ac518a1fd3051185f4c9e3a1f410b405a1762f561fab0619858cc18d61fb30bb582c6cdf3b58750b1153e762fb23ae70f2c55e7610020d5d0f498246c1a360b1b0f8d87f4c1866163305998302c2f36165b0b598242c18e668a90b1882d442ca208530fa085f643cb21f7d067e85b4afd3b080106ae859741ad60b6b0fb587f4c18660933055585acc1b560c9b043982cb42c621651046085d04175a0cbd06d15527611a268a905d9821cc3fa60933047982c2c2d16179b0fb5834e4728a165cb78ec8cc49b414f1d8f4985874498a0c6b0fe9830cc1816179b0bd98782c10a6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc690ff35a62e44127e451d049cb02a317166d32f99ddcc790e5f64af45c5824b3e60ba9063482254152a1e951b288b41411e60cf3057987bcc2e861fd30619858cc166608b30fc587f2c1036091b0f4d8282c2c960a330b758296c2c4632f1176491e8418ae17a52185909cc427a4b0b042b85e5cc6161616a585c5e846772166d122058c2eba160c96a185c357449fe1e92ae85c20041aba166d12209820c9be6427312838785cbbe60b890bc482bc415626a0b128d8f7ac2f76259d0bad85d8c16b67f65068b983cc2d896a0b840083574188e0a470b238791c2eb608db056d8276c3bf60c3b0fbd8309c178e1edb1b109fd94dfc20d17048b95fcc141208210f70835047d120a44abf9c21241326091504d4836a411aa080504f2836643ca616c50bb18574abbe70a3b3b819b7929be71e93040e8ee44630965f38b369bdccce027772acf9d93cc3c7d69f384c9821e412f208d50f9c82d0c79c97ef385688e852bde70d5d0f49835ac3ed61fd30499833ac2f36171b0b11893fc144572f38f3690bcc103a5272a179c2574470a0d6b0b118288c3fa6179b203e593ce2cda6f733bb9835acce021fd30be9943cebeca0996b079c58843efa0a58bfb9c25443ca20cf0b7b9c2074470a7400bbb9c35743cba095d060e92ef46a121fd30fe58206c1236162305118250cfa02175d055e87e6c13ea0c33066682f2ce5c959738600929cc16b94973be4185f4c14664de30fe9858cc1ad643a0b739d1e8414454e7384838a9249665567386b587dac3fa609330bcd85c6c5d914a738fde9c9ce17821e98a939c5c94877962738ffe912a284e70ba9063482254152a1e951b28823cc19e60af30f7987f4c1866163305998582c3f16081b048d87a6c2c960a330b758296ca5661ffd05118588c60a263b30bd095ccc142d63b386ae8215c2f2e0a172b99897bc192e2b3f19788315c2f4a3b0106238591c3c8e175b056d8276c1476173b0f6d9fd9417126fe1068b82bc4122e50b305ee82df43efa16c4a959c573c49221623182895ccc2f42177f3b9987a5c65e20857062b85e94b8a2091704a1942ce10020d5d065e85af46ef60a450fd885a02ee671f2d159f55cce1aba08391e8f8c2c2f66708570bcb8ecfc18ad4b33af3085e22e6670af32999cb45c49216333851985bacec657d3385318f432ba670c0105ae83434121a09b50f5a835d416ea2820ac99c7a4cc8260852a499c5c6c4c222c24a899cce0410061603317085c74462d6e338be9833acec6724913b69558ce5c12164cb319c5db4670208030b01879742dd623170b1982bccd82542338fc482c94492209030501833ac15d616eb04f587f4c186616330599829cc1ae6160b04458352c1196086b048d826cc17e60a0b0b4d8796c15e6085b0699836543d922709335450f4e98620903050182274462d4dd386ae87a4c1ad61f6b0fe9824cc19d6179b37c085c6c10a60d7d0b619efa417b95ed385b69704adda7176d0f929d102eda727092ade55b4e3d2617d3051987f4c2c66091b042d9cc4ae5a75cd30b0e8797418d60c3305b55734e435e3508b669c2a94174a174eba69c7e241aba1e93062499d4c3fa60d6b048d879746ea20aa9044e8214c462e1f9b06be830cc3d1615f8b3a9c35743d260ceb0bcd8596c6a120bdd042987974cac23670bea9c35743d26176d04b682674af86629337298590c3c8624c5381e87f4c19d6179b0b2d82f74cac20852b729c20043f121e9336c987f4c2fa608f30ef985a2c3c560a9b0bcd8596c3d9208530b618308c2da60d1b058d85c6c518a0c330b19824cc151a0c8b0b9585dcc3ed625530f8694e4c2e5216d10b4085e448d06084d0b6082b043f720c950f8454e4e1aba1ea90afc87bc419fa0ce2b6c9c20041aba1e930595835ac123624c506118588c151a255316fc85b0c6aa23d39042987cf43f36085b0426830cc2c66179105f9828cc2d0216f10b6887aa2c52717e50ff28f4e445921fd312625324edbd268a904848c01c176544939d0485c244bf55893840085d442d020a9106575424e3efe5312b049c7a4c11e61ef30fe982ccc12360a5b398955c4e3d260d6b0fb587f4c1266179b0b8d9cc4ee7c60852a989c237cfa25631384138354c3ca57d13a889823cc15e61ef30fe9858cc16660d6b05198296c132e3a093e809338aa22709973089c7e243d2666130f2e9b04c10a6266905549af8acc270d6b0bb587dac3fa61633049985f4c2ee608731d049d10af82775010fdf5704ee8266e82b609c7e24113a6842ba09cecec6dc25964b209c7e24670208030b019e40cd80662e0b809c7e243d2655831d0485f4c14661fd30b19835ac15e6085b0f2e8214c113a6be3aef287b2297c71fe50b7c5cf8e180a16c3051158f8e3d261753051187f0c140a0942a6f1c7e241aba1e930be9820cc14661fd30619858cc3f960d6b040d8246c17960af3042d825743cba1fc30429822742e3a1ec9050e8250c2eba0abd3171dcb9413e942e384008357415aa16d504fa5338e90861fc50b4a85c54192a0b250f9282494144a494304ae879743fda7e630ffe8288c12360b1b0f8d8b0943fa61633059985f4c11e61dcb0bb9830ac18e659630ae79158ccac6083f3a218315acac70d830f1f5158e3c9e0d8306475658e10020d5d05fa9860cacc60b010f6e825d2fcc7177f0ae78263c16ce0d9f3a315598ea6867a63374195d02f4c74d211e248f36c41620a230fe982acc11161fcb1d1a9860ce2c26e82ba31c34dcf5860cf504cb8237c10020c010fc483574af8664a30f27830fc2e3e1fef386196fa43d9208f305799160c3fa616332690948a444123cdb04e5826ac113616ab06119a2a42c623a3504df82cb4167a0d51044882a4411720da30b4085cd41b5a08210ba882ac41ade0a1504ac83414f94628db05208d14c2d6a171916c087eeaf9471f5b066d8236c15b61f7b0f3d9f7f2c94708ff066f820041aba672322409c30cf0ca0d6905b482e3c3c1e0a0f10e0927f41a0a0c0eb391c2dfcbc467823146d82d6c9106) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa22acbdc20043f121e9324559cb4c189274ab2f35858a4c05616310618835e4ada657130610879742d0269ab0b2085d8c3ea62a050b118288c188617433ed585d6c2f760d7b2dfe831e449821f3921fe8591aa0f70d5d0ffb82e94bb7656732499879742c460a231cd285c74159a0ccd055e87f4c7b9e2cfd04fa82ecc534a1fe6aeddc2bdc83764dbb8ff39d6eec8b61f8924559cb4c189274ab2f35858a4c05616312b6997d9283770993047b87f9c1b06092d322d85bdc8dfa5d3305038581c7a1a175b046d8314c168609e504318571c104e4b74a65dc31dca0ea1fe7325dd916c98b544bbb85d82574ae760997205d87bdae1770d5d06b591e543ed540bb8fc49cb4cbe770c492ef25bcee155243caa79dc58243d1e7d3aab9ddf12c2c460a231c9f96cee3d2608d3120f87972e6771f890f64823448795433b8b7698f52fa775c5b35be85e84f2761fc5347590ef492e66890bc9dde96cf896162305118310c2e86534b37659a24492e6777306b582dacace61fd30619823cc2f3616b30af991e842fce0c17044b8589c2c2e15cf05828315c10ae0b970b8b85e5c152e1f8904248941c973616970f0b9cd6c122e62db0bad82d6c3bb60c470ae38946c6c4221db0fdd821ec11b60adb055d82dec2ff651db05e482ca43fa209150f649c56c183a17650bd885904c6e951db8600825443dca221104bc823543bf20bf9058c834645dca35b50520834743eea0ba10f44834a2c5b7084904c985eec3bf61fc71ef58946c1a260b130b898291c2c8e08db056d8309c178e775b046a824541a2a0bc932018794aeeb7084904c982e543dca09e505e48794c153a15d2b9adc212419ca09192f2d825e412a21e5105e487f44122a715b0bad85eec3bf609390b8982352e2b70c0105ad85dec14820d5904025796e1af60b7b0bad8236c188e1fbb128d824e2f4b709970fc4922ace5a60c490b149d2acbcd6405b3ebe5716e1a6e0b673a2d5316ef0b61f88ba2dc367c16fe579ab22ddf12cdd960a22bc2dd22ace5a60c490b149d2acbcd660eb06185016ebeca0a332b699378c2c662c0d301555e6e19be098f20e59766c132d5b9ba4998a5bad7371ff1052052e6e7ab625070b0b54e6e3d2e16173d999aa0c7ab55d9b840087e241aba48ab0ff69cb4c189217c90614858a43c5274ab2f35858c4186217a1061083544c1d668eb368d9746cfe36091b068d85c6c92662a050fe9830cc1266602b0be98302c13166f8104258326c2d961fe50b40836541a8208250b2c87c142eba3d12bf8dc35743d26162305119b724459208531c9f87f4c10b616bd065e87e2ca6371633062282914171675caae8dc349487796d1bafb59546c2c4a43bcaa8ddf86c12361fd30be997d94f9d67fab0bbf9dfac13de6deb0fdf5f86e10021e930b118288c2e866dc911648214c727e1fd30fcd8216c14b60d3d06b5830cc2c660b330f2e8592c3cd60a3305c587bcc159a67030b4085c14c0561641057c833e4f9d67fab0bbf91facefd70b4f04e797a54185d47ebacf582bc43d8a17633ed585d6c140e55eb36f5825fc1b0670d0b6f5c7dc4c5ca759533a8557ae3dde0aef0b7798b94ea0159ebaf7585d6c14760a0706c482e24e7564aeb0f7757bae18020b5d05ad8776c188e7dab0520824f43bfa15fd05d052bae16aa3d5b354194ed43ee208aebe75c2cfc165e1f3f0b67822fc19de163f05828941c7ab633fab475c7f142f4a0da521de830bac1d731092b698c254c0555f6b8f499a5acfad60a2336e488b2410a61fd30fcd8792c11960c33045287d2cca060d94beb5c2c6c2e3649331502858cc1266602b04a585b2c3fca7960b4b5c7e24189216293a55979acd4d5416b848d8216c5d915e6b85d9821cc18e61fd3049982ccc2f361f6b0f8d9c652d4d708010f49830c42c620c2134d5991ac1446171b1502824cc3ea63c10b235db72445921fd32150561ae2f760c7b0bad85b6c16b60d3b0f1d9e752ff570b5d04c982c8c3e4608a30417836bc3cfe64650bf787eb483ba6830b9d5d8b943ee20aef3a8085bbafb570c0105ae82d6c188e09470520824f449821775046c85ff2d3570d5d3b558588c14466dc911648e4fc3fa60cbd0f4d8284aed570d5d048d8346c163649330fe9830cc2c66602b06058326c13366f810509859642eba17a2ba55c7acc13661fd30619835ac12361f9b38ca522ae1aba1e9304ae88e141ad60b6b0bb587dac11d656730b118288c3fa60c330b19824cc166617d30f59823cc1816098b052585e6c2d661673042582d2c1216094b04cd821cc3d9647a12ae5938ac503e0853065e85d4c14254e2b840087e241aba1e93140f8214c2eba16bd065e8234c2ea60cd326d09bf2c1892602b0514832441b2a168126e582294bb9617050f62834842c420a30b015c200418621631061082f42df971f890f6490f2cf7420b51052c9cf2c1b2a16c5228182392e7970c953ee59d72c188943cba92582002fb97170514b95772e10020a213fac5372eaf6275cb841287c12ab9708010fc49272c2d020c710fe48b32293970801050085d04e8960c30a0e5df12c144609973765da52c9d971f890f4983074e1967d010429835ac3ed656732b898234c19a61fd304999be942fa61eb30479877cc10e6584b0f649ee843d520b513a255c32e10021f890bcd8296c3fa60b33055982ecc1ad61ef30f2e912049c961ec92c2582aa412823490a9a5c7a4ccb1677bd339087974fa021fd3046987e6c3d36393f061985a6c8495694bb72582574470a0b6b0b11830cc1b566f41140f5b92edf4a4e4b84ae87974183a3509059687f4c2d56091b0b1990e841445524b861896c0c1461424b8b129bc82f897091b0b8d88e143fa6404aba25c20042d021dd104a085d042c61584bb9c587f4c2f367f8b0b8d88e148097093336805fe2e1aba162305119f40416d6241f061982af4197a6ad4adc5c234c14456b8b85118bb249fb1738b86ae826ac1036091b0b118250c197a0abd06d65d62e103a5ef304ae5962e85e6081d21de5e62e10d2) (ReplayFast.packedGroup 6 0x69a6be2bc360c3c195c57a8c59b15eaa022b492fb25d15e2cda77733e258c14288af0d5d0f498214c6e4e179b0fcd87f4c1866091b0b25879ac2c460a23052182f743efa0b7d0b6289fbc3bca3d390b2e5ce5e2c624e81294058e5e19ae0b652ae35f65e2cda758aaecbc24dcea8d6d9786b985dcc3fa61633067585e6c16367c86accbc573c2e4a09973d4b94a5c3f120b49343382ecc18e61fd30599859ac3e3635c92a325ea5e3f1252970b249a19c7a126296a94bc24dcc92d629786ae87a4c2c460a2312629c0f43fa658973a0b5925eab7a27af31c38c422b12f179b065e9085c10a570978fc49bcec3d916097840087e241aba1e93048d8346c1636171b0f8d87f4c18661633049982ccc3d661e73060582c2c2d16098b052585e6c1936099b0b6587dac18e608530b2e82b4c2e3a089d046987d4c6a120d950b0987d942eca0a29069c85e8c2e0a16310618980ac2eba0c2117bd9919a842f1e93066985d4c7f3e36110b095d05e128643751c9f8306c3e866cc6ac0bd1a0c6cb568178af882d443d517017ac739005cc02f0b030ae75005eadce6ee7064a87c942e4a0d25045382d5c18ee60a73e9d8da2412ba1e5d215098f9e3fa60ceb0bcd8c1441a360b1b0619858cc19160c9b04cd9679e3f120d5d0f498214ce5a61f530b148284cf38e17a2b773c3574a88260650f4955b9e1aba25810ee7835ac16d6176b0fb585c943fa60c330b19824cc19d60c9b04cd85c6c122616230511832f4668158e786ae9599cd6ce25810ee785dac3ed617250b19824cc1336171b0f098244c14460b7d05519b40ad6cf1f890f499d62cdace0d4905ab9def42e4a5966b6b3c7e243d2615cf0b929cbcc169277bd2cb3c79747ade08530bcd87e6c3fa60c33048d89dbc3cd60a23276393f62accf1f8905818ae342c06080304538773c16ae0ceb0b7598b843fa6163306b582bcc12ba0c1d2e015919e100216f904fc834842cb16867840087e243c22091106185819e2c063381067585bac3dd65ba11e9887f4c2c6609331b449040c17660a7304e5826ac10b61eab04ae964cc165a0c1d04099c69aab4f08cb0f6587f4c166608eb15775a69e3f12216f0f645c69e10025ea706d685cd415222338af53c200410e20a9104a0858c2ad4f0d4d1fad59a9e3cda081d04ae5ea9e103a095d05b5830cc2ce6172b06d587e34135a099104385b29e12ba42030f2e5d29e6ca208f3057987bcc3fa6163305998246c2dd60a5b2f135829e145a6ac6a053c300444420b5caf93c33b49ce617892e998f3041475672785769ac9a8e4f31093ade5ec9e2c5a1e2d064b5ac9e3cc6413d0bc45cc9ebd16163ea993c7e241b2a176527a387b22ba4f43c70f495b49e2b862bd6a693c2d4c4371752786008212413260915068a82f243ca60d1d05a18354c1a521fa339395f89e3bca339aaf13c28b45a0a430b0b115d89e49220b252fc1827ac4dc22708ad13dae2c3cb96a278b4a82c94199e1f4f0fe78203c3b9e16cf0b169509cea8d74278b028573aa84f162d0b8187d3c3f9e080f0ee797b4a904f60270b495c09e5f361e92a813db154c04f08633e995009e2ea60c22bfe3c26b43d5a0ab106518c7aaef8f0aed22a88909acf8f0c1d1a8451f1e18d22c44bde3c7a4c11e61ef30fe982ccc11960a5b21e3cce6c17ca0852aee3c7e2412ba1e5d060e8c642ab8f16e905c25971e12ba0c1d1bf85e71e2c8609bd0fdc5a71e2bca339aa4e3d91a43d2571c78fb283074125161c79ba88246c3fa6350914625bb1e3cda658aa763c588c2c860a2305618230c462d7ac7860482024b7596ac7b4639a682958f0c0105c48b7c413421f5b047a8236c180d6cc79ce08288a998f0d5d24998588c14462cfd0b2188b02b18f17c10fda5a31e3cda758aa463c35743d260bdd118b9885419d57f478b118c9fc4df2091aa7a3cd4243d517747869d85cec4d2a175b056d87aec2f760a07066d8591c12721e390f069ab943d6a09b504cc5d51eba0e0a6d05b685db412da458738a38265a928f0a8d11f55c51ea10e69873cc39291c11fe177f06cf82dfc1a6e098f066f833fc16ce0abf05d29b11a948f56733f438e824c48f17d3051987f4c2c66416ab623c7efc5b3665632223876fac88f0b0535c35111e3c7e0caf146d82c14ea020a07068385d6c13b60c47053d9ae1adf0f1e931a848214c2ea61f43183e51e1e1766086b048d9be72d70f0c0105ae878e4e0ca0938b1c3c5f4c14661fd30b198232c12360af3042d8ea7c14454587b0438573af30f5f3b0fc45661e2ca21630b4c3c2a34bde623eb2b435461e19a26187855982ecc87957e878fc49a874cf025414a743c5ca4d2521650ab43db21c741246878be9828cc1a661fd30b1982ccc1236085b04f59f21e2c46430b05115b21e3d264e811dff85974144608d3042987e6c4cd20c330f359d702a10f2b493c835821edc660b2531999db4c3fa6163306998232c1ad6091b05798216c166616230511827ac86163a9ea183c232c74e216caae83d8fecbde6095d0f2e82874a46a79c104cb5e41e74125500ac83df4ec14ed6907a0838223cc20e7d3b0fbb5841ed3f60896a083dd81c2e4e4e0734fd8589a9c0f7d3b06935d81e10020d5d2dfd82554160a4ffb3003825a41ad20b0f05c787e3c149e080f05ec9d194a0ea16e10b92830943c4a1fb706478793c3c1e433b05075801ed3f67d3b322d831dc98b65074a7fdc285c102e47fb3e9d87f9a8ff776d317449f7eab7f74f3b0f47912ec1a7a41fb31fdda7ec132d43fb84969b542fbf76e33059298ccc3fa616330465835ac1236085b154f8288ad3f7698b205d82574a3f70d6b15dd9984a83f70b5d05bb857dc2fee1df7067b932ec13b27b7b0bd095bf43fce777b047b8a36ce8060b5b0f6d85d6c13b60a070f23824f491f60af706ba9fe94c8b616f6a47dd59cc92666a1d04ae8797489020a230b8e9b7e4e5a5777bbadd94c54cbe6493335ea5edeea0f643bd2e8d96e6c2c4a1fc50f3b825dc19ca091926dd823dc3fce597b3e2590bcc9d96))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21a90618515be120e16db0f639209ad2df1ef73cc3979bc3f7d516f8fc4835ac3fa608f32537579be157e526f2fd7876faecdf0a07048385d6c2db615c70f638d884904d4a6f8f64833444031526f8fc49d1bc3d920cd10f8e893143fa63ac4ba37c23cc15e61fd30b1982ecc14663a091263828c41aa20ad138db88134195d5fafba808281c120e175b0b6d87b1ca04d47af8ffe8360c4982740306238591c2eb60adb051d85cecb95e62af3cc59e6bc14ae1f250bb69bb9af35f75470f7b566be11e60af30f7987f4c2c660b33048d85bac14b67c86b757c2004151a23eb11808790c1b227f47048d82d043fa60ceb10a454abed56e3510b157c7fdc176e08693aa3572be7ab60cff3257829b4dd6e7d7cb257c5e24d15e5dad375b87efad15f0d713172522be1ada0d032d17542be125a772f06ba8278c3eb2090d1a088d36aee5f0c0119709200c14820d3b0b5a8b042d65f1f89319785ea43f52462eb197c25743cba492f060e88c5c113a1f89049b87b24d6060a270fc482f9c3d91492fa7178359c3f12161d0524858a4132e5f650b18538be3f120a1d118b822748c5f0d67049b87b22b45f7b0f0b4a87a542e2a0c9506b3930ba845f1e930b0e8214c794e086aa617c24dc1aba704f33e789604da060d6b0bb587dac3fa61633049985f4c1856171b051185df417ea5f6506cb59f3ebb9e099f35e78ad24a1e56bcfa6fb9d004bde6091b11c2879743fa6770eaee7d2b3c8b9e4df72f79825748b1e1e5ca2e7c7e241aba1e930f2485d2417266acf0b118288cee9e734f336787f4c3f960d6b1d8359b3e1aba166b067593bdc17b96acfa66783572959f1f8906ae87a4cca9e1e490ba482e4cfe9e4ccf848d82c6c2e361fd30b19824cc2cd60ceb061587dac17ba0bf5377b87972fe9f0d5d051188c04e69e774f8f2e835ac2ed61fd30b19833ac1856404105ee5cd3e9a9e1fd30fe5821ac1ad6095d3d6a858729a9f0d5d0b35833ac5721654f95a4954046ce2095d0f2e9331cc29e627d2aa05853e10020d5d048d8346c16367c4b0fe9830cc2c661eb3058585a2c19d62f0506458572c18560bdd268782fd42fea177d057e829d42d8208c104dc82ce4e9a615d10afc5c13e3f120d5d0f4985d74d31e531512c0825743cba658f0b219ac3c2c460a65048d8346c16364e010fe9830cc2c662f050b598322c1856648f0bfa5963e133e458fb2f99dc3c3fa675b4b4c7da23c2c861623048d8346c1636171b0fe9830cc2c6609330be98772c2d660c8b061587dacbeca258104ae87974133e1f8906ae9331c5e0a72e504fa9923e2b7a1e350fdc858a418a1688fab878246c2e361fd3049987dac4b02095d0f2e8267cee1f2f0526fb55c3e6f0a0d7f04cf937daf61f0d7f04cf9743ad61f0d5d0b218588c5b820b1b0ade858ccfe895d0fa6db9643ada1f1f0d0bc65343e10021681045a829d413e9450f86ae976dc3d25590f86ae9dbdc126e480f0bae858d41ace43f726079a83c2c46164323079c83c9bed460fab398f84c6ca25dc6b507c246cfbee7c4ab907cd94411e60cf30fe9830cc3f960bcb31715303ece0217f50fe587f4c11e60ceb0bcd8d944e8ad480f840087e241aba45f739fb82074bde64eb7041a90fdc18ba1e1105889231c3f1a177d366385caae7ef0d6731fb54fde6ce2241eb1fbd77dc132d43f7ba539f65afbef2bbb1b28577de18d25f56b6fbd5654abed4df7aaca9d51cf0ed55f7baa39a41cb20d45f786ae87a4c3f960c2b0fe9858cc19d6179b058d9b00417b95ef79ce0836aaddef0c75064e53bde11864fd8bb7bdf3dc1236171b0fe9824cc11e61f6b06b3824dc6ca223851cf787972f9ef16230511941dcd6ee1fa906349e3dc126e74a6bc7bc35743d260be71b28823cc19e63e1315289824c3fa60c333a0b821ac1ad6161b0bae8587477de09c2b5bbdd004daee0ceb0b7587f4c2c6608cb06b589b7adaef0d5d0f49939dc10a62ec918288334c11a61f432d9d8fe7c3cba0abd0b199cf542f960c2b3171539de3f12179b0fcd8216c3fa60c330b19835cc2c16086b06b5879ac14661e5d04ae8587418920a493d819e1dc998e4fd8bc3bdf4ecb20e1f77043b8595c820d50778fc487a4c2c927bb7042985e6c3fa6086b06b59f6dce8022beebddbc7a4c11a67db70f2e87dac1266087334338289afb6f0c690513576de2ea60b7d118b536de3c0a0996badbc35743d2616a32021516de10021f890498834c419120a56b8dbc34ec2e766a830bad82b6cb9060a2eb75bc35fcad6d4eb7841a827d2ed6f586b1a2955adea56e099506b38267c126e5256b55bc20041a821e4104dc54ade133e09372e5b50ade13261dc73189572de1ace6cb786ae87a4cf89667d73d9b9829ccd4e1f150b4a835ac2ed64f830fe9858ccc5c2179b0b2d8266c10a609132e7682a8c17b97b37b69b835ac16d6176b3bde87f4c186616330b4a833acfdad6d3784ae87974183a62d71a848216c3fa61633040d87a6c2dd656d705118588ce02e6ec7376985d0ca6961fc50b12822e46ea2543705b3878fc1422098f06cf8337c2efe08ff0b378787c1a0a75fcaa1bc5fdc3bee0d2705bb821dc3eee09770b3b95df411ee0a1504ac834142f422afb213089304636967d786ae9655c8bae169505118588cef7a42f333909ddcc3fa616430fe587a6cc0020b7d0bbe9bd5a8baf77570f2e98b841ad60b6b0bb587f4c186616333f6bc5e6c1836099b36ab53b5e76763381045f55b5e1aba0a050b4a8244ccb060aa305ee8250c16fa1fc2b16bc7a4c10a61f5304698288c2d2a1e1327c187a6c12ba1fd333e35635e2f360a5b0fe982ccc1ad61ef32ee35035e15e6085b32e357d5e3c0a5c56b7abc27d42d5a0a12bbabd9d5c9f06095cb3abc35743d260c1d1a8487f4c3f961e9b04898784c154616ad0fa99155adaaf1e9332c18244c154663e304295155e462e08fd04fa5655e1002081d041a825741ad60b6b0bb587f4c186616330be982aac1b560c2b0596826b413ea17f504a0878842d0152578bd487ea43d2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec418fc49e57c16caef810b2e87974183a1e6d5f8087b2411e60cf3057985bcc3de61fd30619858cc12660b33045982ecc1116091b04558796c146616eb0f85834ac14b6170d29af7be062e3a1e933fb78214cafbe179b0fe9827cb2f0308010fc487a4cc0fe0a6d0f3694344132ea20105b2b6604189217c9060e95f7c3d2209f30af987f4c186617d30b3585ecc19960b6b0b18830c42cba0c21064e85a0415a6164119cd833fc8aa24c3f05c49eb1c3c3dd9818fc4835743d26848104ce8d4243fa608b305d98232c1356091b6d4087b24e0fe7bc70469833fc18464551261f82cf417122abd0edf82afc3c3e0a7d04969c7d4181236213b9776a063f121e93055485aa4113a68a906188ce6c10a60a91067f8216c13c24551261f858cc104217890b55876fc157e1e1f0558824b4e3ea725f1b108aaf414fa772ec240ff8057e02165d06b582dac3ed61fd30619824cc11e6098b067585e6c2cb615f306458212c2e36465edf80c35743d2608ad0656b4c043fa60b0b04c5833ac2f36165b042982054cac22abd045e9dffc10960c4b0619858cc1a360a8b203082ce4b2c1d30186ae82ecc11161f8b048db1404557a08bd2cb09dffc1b160b8b0bc5830cc2c6609330f2d85c2c10b61eeb2c707140610021e932042b440418661e5b2cff8214c10b61633051982e2d4201d1018400820cc1b16a101bbff87ae42fd23d10ff00c7e243d9208f3067982bcc3de67bc70fe9830cc2c660b3305d987e2c1ad6091b04d98796c171616eb052d859743e0a40610456832b4188a602b0f5c87fa4e005a2018fc487a4cd3fe099d060ea60043d9208f3057987bcc3fa6163305998206c12363a350b758296cb0c20853069e85b0d00019801aeff8aaf41a7a800104689861c3fa608f3058585a2c2f360d391ca26000677721dbf055f832bc87f6166ebbffc3114eb960a44b3ffc2dac2ed608eb0619858cc166616b3042582d2c12961ecb37e5577fe1aba1e930b3e8e8d43fa6179b0b2d9e7fe10a659ff840a99582d3ff1f89327f859741ad60b6b0bb587dac3fa60c330b19824cc2fa61eb3047982aac19d616b306d58306c10e6171b24bf87b248796733b05a89d12ce4be5860b27fc7e241aba1e9328bf831242eca17b126bf87f4c2fa61e7305858292c1556166b069c832749fb20ad331bf9f1fc167a725f2f7b8308ac6ff1df105f89772c104a3e210439535fe1aba09ab040d8246c92fe163304b593f645389497f8b5585baca97d517f8fc4835743d2635090fe982acc1766081b048d9861ce12e0aa905798f61c2c6608d30b758308c167a5860be3fc3574557a3321053e879f41afa3bb938db8f56c90fe5f5f067f521fe104a16c4b83fc7e247b0e1ec8b03fda83cce7e5ba119c094344132e1f8906ae87a4c917e64bf06b582dac2ed61f6b047587f4c18661633049982ccc2fa61eb304798302c13160a4b05558596c2d66084b05a5836ac1836094b043987b2ca97e1ec9399d9c25c87960b5106549d12c10a6586132b082cf4117a173d20139bf2ad97f080105a0823042c6154bfaf2f96182c97f1e5d04ae9f404183a3f051d1a522fe2f360a5b0fe982ccc15660bb306b587bcc3cba095d060e9c25ace7f1f893a1f85e6c10b60a5b0fe9858cc166608b305d98232c1ad616eb0f798797412ba3381344883074a1a209970f6482a14b4060aa90b54830c467360a91067f827848aa20821261f876fc3c3e0abf0496961ace3ea36213b97942bc3eb21f950f1c530fe678e1e1eba1fd1f7c1ad60b6b1b4487f4c186650d104798262c19d6165b0af98322c109609972bef8d4248cbd57df8bd887a44e38d47df840087e241aba1e930f2e82574fa021fed060e8308c6a120853062182cf43fa60b53044e82b4c17661f8b04659d7943d920cf30579830cc2c661e8b05c585bac67020bdd34489434414fa0d7d05b28ce6c3e0a0997067f91544bebe1755052a91b0c2bf216f90ba882ae4197216810b1882504188a0ca30b4989ee4856d5f5faef98787ce3ea50031b109200acebf785f3d2f87bdaf6bf16eb2dd098b842c663689206b54d7e3d260b6512638c0a43d264061059c8214cd56e0ac3173582782f2bf0d6b05b587f4c186617d30479857cc9cbd415f8f498c0a43cb95e5f860e85ec4e4bd4e5fa8b78806440520c1d1e755197ee9c24f60bd2fc25b4a4522e89212f8265ae4bf0d5d0f9e85cf44655425f8fc487a4cf30e51fb1d048c9243cba4ce327809a2a2f0bf6f9f0bd08a36c3dee5f9f3c329fe7cc2b2097ebfcfd220c19fd5f9f8bb699e7adf3f539f053687bdcf0ca679f8f9291e7e6702160304018f3e4c5c279032e6954e7e8d3e091b058d85c6c3e361fd30b19824cc166617d30479833ac3f561f6b06398ce04fd3e429eb0cfc33dcea020af6bf4fcb094132e1f6d0fc49e61c741267ad0f6451a7ef23e0c95058a9d27c132e571f3cc3953bc853f0cff0fdf9d9bcd93f0abf3a80876fae93f0cf70b7b87f9cae3e1ff7284f9d9bcea0254ef057b5427e3eca1765053b879dc160a09190f31927f4d7f1571f8fc487a4c67021603067585bac3fa616330465835ac10360af3042d8214c453e3f9f06118227443a20942bc8fd37bc670216030401833ac15d616eb0fe9830cc2c6608cb06b582f2c1156092b042d85c34cc660cf70b7b90fbc15ee750105038581c1a0e175b046d8276c16b60c470ae38209c14f621db0b3b87a4c132608531aa882d4c3fca0c230f298365418861e1d0692858943cee09772dfe85b941ac6175506a950fbe3d263ff905e18c0a4adf14def867f8265cd2de1755068282c14dede79872849953bcfdde0a6f22b7933bafddf1f89397787b2411e60af30fe9858cc17660a331d049a2a4b1261630b977c7a4c11a217e513349124c10a6089d2649533be18de75010437553be3f12516f3fb785974498a422f0fe982b0c11e62419066887b22fedf1f89144487a4adedf0d5d067b85bdc2cee0cb522b79d404f8ae0af7043a87b0c15a20c23174c89064167a1fd3155e82ecc3cfa) (ReplayFast.packedGroup 6 0x176b0fe9858cc19d61fab123e664468d0e5ef32cd78265c4356080106ae87a4d84228211049bbd0441486355105118246c1a360b1b0f8d8effc3fa60c330b1982ccc3c560ceb0bcd8596cdf02172b0659831cc3e1a0bdd04298588413c20cfd0ff285a44d97e16d304ce87e338423fc114108c24dd2fc1fc119ddc9c6dc7ab65dad060082124195ebfe10b377d0462c46091b068d87c6c3fa60c330599877cc3c56179b0b95831cc3e1a5817040087e2477fe1681051083084186209910f649271c9e8dffe1e960825fb7fc3a0211ef585e24171217bb0bb8835c42eb60bc905ad9ae6b2fc36eaf2a8079f862d860c23048d8346c3fa60c330f158d4242be6172b0f869da0ce38df3e18bcd87e6c3fa60c3305d98246c3cd60c313ae08308b7bc31e930469822741846091b0f8d87f4c16661eb30639980ab2bc31e9353b0824dd39c2eae13e258207412ba0d6b05b587f4c18660a4b0555833ac2f360dab19c08214d65c20b2d344887bdc14220cff06ae91545b342166f3fe38341540421f3d05c482f7415e20a7d0f3e835f4bebe0be5243f7ab8725c20d6b0fe9833ac6702e2e0d970d374c2d866042c970f0b85c5c31ef70508bbf0385c333810b018200c2dd6320136536738769c20997308982bccc892163339826d386103a3cdb1744835ac16d61fd30619823cc3be61e2b0555833ac2f36165b0b95836adc1c20db1069a8adc3c1c308010fc4835743d26168104299b04caf861ec9040a85bc4b3fe1ea905ee87b44167a1f3d368769d86bde659af04ae87974143a0997049b87e243d9252351a8482aa42c461fd305c68fb23c6c309377b109d51d67420d4d3123bce8414da50e96a30bd1843dee8a6142b08f56c8aa26a8305d7b8284115d8561aed682afc3bc67f032ef982e242f12d5a10fc4832bc132efa610bdd87eec4b3a175b046d8201c3fb6e6613e2b85ad419e217c91f098b3f43d9235c906688a693ccc30c0105ae826842bfa08f4fd30c300412721e39068c82c643d4233bd052062987d042efa10657a89843c1a0cb5055f6898616baec610bad828ec2f764ac705fe878e3d8c30b5b06239ae1c52022df0fa30c84f4fde63bb8ea30c20043f122a5104cb93b1caa02091b068d87c6c3fa60c33059982c2c19d60c8b0639b7e8415220d41061882b4419a20b39273087b23bf43214910148e493df430c0105ae82d547ab60d3b059d85ceca00677470bad8236c15b617bb05dd8336c2c8e21db0f1c8368417fa1ed8f9d0d331c9bedb3a1c9d0a6684132d93a1a6fb829b43dee0a116ad0832bc3b7e0abf0582824b41a1a090d055a835d416ea2204ead0c281c1a0e175b04ed82d6c188e0a7b3223832bbb3434551310866686aa02430715288ad246ce217a150508778dc142c1a13ebe87bdb83431ef771508dd4412360d1b0f8d87f4c18660b330f598322c18e686a1635083495f142d1c0e350fd704c38d86a1c4e08281c120e175b0b6d82d6c1a761e3b1ead9fd94dfc2161f34e387bbbc543aca144e0829bc140e0d070bad8276c16b60c4779906b287a3823d5b069d85cec2eb60adb0bdd8281c19b6164710ed933bbf1430b551ead859a41a76173b0bad82b6c2f760a07066d8591cbe0655eaf050c79b4b96da0a18fc4b34843e5a68910f7bb5c84183a1ec9067f9c3448aa262113f13b0c83ae43165d04aea2c846ea2091b068d87f4c186615f3067f91544c42257df1a8462c8766425dacf990c29ec43b5b321b86891544c4220b655e90b0c863b7e0abf7a108787b7a43339b05f287794e0fe17b16310734873242c9217c10832fc2b7e097f45609c3448aa2f4210b0f8ce6c2bcaa920cc90d1bf4ac42637cd490ec485924316f70ffb9d9bcc33db1218fc4be08590420cbf0adf825fd158270d122a882d95e8420d950b0f8779594421ec8fb10d9d7c2c120a1166a0b87055f82efc0e310c7a44125209f30af987f4c18661eb30bd9980ab94431f890f49831243d22dc210fe982ecc1196602b19cd826cc17ca334cee10c7acc4592602b05f2821cc5c42339afa10d61ac678e71f505c48d8841812d0210fca942bbf04377c704df85efd304375017410c281c6dbe4e72e410e2b0414de08253b5b8587ba04350030f1c87d649005a021851d878ec2eb616db05ad8311c18f621daf7e0f4b043f7dafc199c08200c6d120ceb057585bac13d61fd30619858cc16660bb304458232c10d6091b04d982f2c11560af304958216c1a66170d3ebe90fbdfb8183c1865483653fb8309971e98b27057382edc18fc4bd7043d92161d48e07d70610021f89062487d943d22602b06ca830c416f252aedce0c34942c4a09ef0f0f961acb7f9c9c185aaac70313830cbf3e09856fb63831fbf68e0d39ccd93d91c1b33487a4bc383e6c119c08580c10060ceb0b7587f4c2c6608cb06b58216d6d818ec18b2ebdb069fb23e34db60ce8d44e7e0c13300079b072582b2c10fdf9df1c2f7e0baf04df82c144d2a75011ead939cb15831eef3868825fb658316ed31be74b06ef8e0cfec960e0d0599821f1d0b8e9fdbc133a22c904cb87f4c1ad66df91166733063f12b2410f2e829b50182bf417fa085f242c52c0c10fe982ecc746a0c310f6183544777271b77060832fc115e238d053778306ef8e6deb0ff7703076e820d5cc060c84f4a735ff41efa0afd06518a54eeefa0c7e241aba0c290bb2858a50e821fd35ba0c772c3c563ac50b8687d4477927026c3a0c20041aba08b305d987e2c746a0c310b18859f43ea227c904f083504557a085b0b9e94c6b06831e931575830cc3f3608530b8eac9042cb9cd418f49a5e051c82f1410b8eb2504a1a208533fb785e6c10b61fd30b19826ac1036091b24bf7250667021e6d2dd07c5063f121e93592085974183ad6410fe98e8d415860853052d82ccc3de61ec928c38265b1c83bc412868bb104132dd6418fc487a4c11e61dcb0f1585e6c2cb63ac50f6485c3410a60ca90f689c09ccac21e74d920c35741ad63f9b0fe982f0c167a1e2b0b868eb6378831e6d1b449635c82bd)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84f1d0789ab1bf1e30cd50aef85f7c1abe17770baf8369419dae8212e9998b94d15e16692f93683c611bec0f199c08a44585c1ff718bb687c955ee208df6d38998cb5ee31f8906ae9829cab4e08dd0b6ea4dc412ba1e5d15778f5bc3fa63d3906b98226c3d3616a904548244c1b2a0c8906c285e8b26e31f6b2b89824cd1e62171b05117f5c63cdade713353820741ad60b6b0fe9830cc19d616b30b95836adf2e21f250f478237db4e1f971ccb887a3c670268c6ccb8c20043f120d5d056a87b5413aa0d011b9987ab4135a1f8d0f2187a8c3f927aa70428779c611be1e8f7738c7e243d266cb73daf8ce03ece308f3057987bcc3fa6163305998246c3d3616eb052db80c3b4e30d6b0bb587dac3fa616330499833ac2f36099b0b8db80c3c4e31f890f49823cc2f36165b1a849e7fc3d919c718fbfb02c51162d8b104cfae1c43c9e083f045f830fc2ffe1fff4f18be2c58961b87186aeb22c56f62520306818200c2c060c8f63d882f7419d616eb0fe9858cc1ad60af3042d9ec9cd94e59330f9283494192e60674cd86dec7a7620c8f0b2fa66c4f64e6eb6e3d8c7a546ca208f3057987bcc3fa6163305998246c3d3616eb052da9ac3a763162d0f47820041aba8931056a85b541a021701217191f1c3f960c2b0fe9858cc2f36176b058d8abbc12ba1e5d064a83494c5ae2f054398666c7816288b16c588267d9162f4b148d88793d896191b18f49a1ac43d2a3651047982bcc3de61fd30b1982ccc12361e9b0b758296c3c26a6b10b16893c41445a6b186478597dc06186b18f1f858b43d1e89315e9888bbc85c61fcb0415830ac14561fd30619858cc1266179b06458326c2ed60d9b1577825743cba0c9506929679be963520372588323c1a061e4ef258f12c512621e3ee258c22fc2c5ac530fc58c2db41b4a1ff6ec58c363c15be093f4498877fb9163099f5858622c610020c814b986c2c619fe0d6d0bb6823dc1b4aff30e058c20043e02f730ff98f3cc43c9e083f061f85ffc3ffe9e30e798c35b43c7d8f31fc9887a4bee6308810433a24c42bcd9731840082a04106e893105db61cc62cbe22ef217187f2c10560c2b051587f4c18661633049985e6c19160c9b0bb58366c12ba59e70f2e6f4c63d2669a10b2f90b8c3f960c2b0fe9858cc2f36176b058d8214cb7161e5ce298c20fd286208befc98fa4c411a617531f0887973d26327850f496a4c616da1ff6e498ceffd9ba189318b16922bbe2639e310f1f858b5a86294310536859b419fe1ef712298b66c3f7d9e3184cb831a43c5ad6310f1f638c612da220929149097bac63d4314a18829b42cda0cff049bbe8c7f8626c570f7ba68c618020849065782c144a0e5df31ead85e2417121fbf0bb8835c45b362608fe18c7bd4ed61bc31a50091a1cb35e16232fb29ce5dbda20bb31e539f21ba8630b6d4a18d68bc18061e031d9d833ac2dd609eb0fe9858cc16660bb30435835ac15e60d333597740c619ea6e6949e8780c61aba1e9332c18ce04122608530fb185d4c17ba0cbd041173f4619da9820c7e8c2d741aea0b75049ea2f4458220c46d3e8c35cc3ee61fd30599833ac2f360b9b19c096df4eb6e1e12c5e8c300416ba16b5055a8a08327a347af13c6b8d84151a95e10536be14505a217a1049bb2b44a1d1cdd1840087e243d26c1d106118588c67021603067585bac13d6c6d10fe9858cc166608d305d9835ac15e60d330b2e9a2a46cb60a1d1288707461486ded163688ce05ada1ded1867585bac3fa6163305d982bcc2c620b8d294075b463d265ef327408d3fc1445c6d18f498214c462e179b040187f4cb35e0bb339cb72b462eda75472be19ec6419fdd2d18b1882ecc2f661fd30619ad44305a3f1516228ae5449106766f049b87bdc16ba75472be1afd457ca2ee510657b7d4551a2086305e985a4c43aa1ec70efe8e27351a30c0104c9835d4f8ae09b50520823643c7217bb12ce85d6c2dc625d2dfa8fb5453ea1df519c1d876fb3ea30c010fc48a16c3b7e099706c8ad5442cdea3510520826d43c1a0d755628824e468a60ae920538787c13de0b653de387ee43d920c8b12c89f89b46a30b5d06ac85f443c722fbd5628827f44b39ed5186828a16c132e0d910b37ad5463d2699513ea98214c5e2216c30b2e882141845b9518f7b85db419fd99518fc48296c4cd20b330468898a3e2a31e430521a114588a21ef70bb68aaf414fa0cff5f28d220d58a2ae517728c2c14195dae5186008264c12721e39049b832bc584216a11ef59ae1c1b4217590b378311c148e164726e985d6c11b60adb2c328331c150e08c70b8382f1c111a362105498578c3da609d30fe66b14616ba17bb063d85d6c2db60c470f63824f414c66c54e228dbda43ded8451aecb87bdbf0a316090508ab2443bc677c722a8a214390a322ad1d3662147b3421fbf049b820759f221e432b538265c3d260d91178885975e7c2085373f0af7839f23d5a1065782c14bbe6178905c482ac415e2fa610bdd87eec18f6586b12ce85d6c11b616db04cb8787c10760c470fa387fec3d8e0825362a8328d9b2256a712a99251c17863a6ce6c8c300416ba1dbf7348b264573222abd069e824f41aea58c70f066e6463d260a7d20428578c9a4e091ae4c8d66bc2c46091b068d85c6c77fe1fd30619824cc3be61e2b055585cac1b5616cb0f8688cac189a0935041898a0c162a5326f348c290dd5225ef3222b8597416a648c7053e8578bd5230b5d0f498aaf414fa093d0af1821f416a61e0d04298a6e416ea1f9b0b2e8282418660b2919836b24610021f8936d6a64452a22fb110f218290c178609377e088265dffc233810401833ac15d616eb04f588c5c3fa60c330b1982ccc3fca0bb3059582fac3d160af30b85824ac1a6633d9069c87c34133a089d25f1827e43d920d2104c88e6e3f6238b117e08bff846702160306758d54446c18b1184cb820041b220cff19c0833ac2dd61fd30b19822cc17660b2b0495830c42c621f0d061091a0c13c1b5118f1585cac56419511849b8954c1ad6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e73065782afc3b7e166f0496b9524140e16070f038241c1a0e175b046d82b6c2db609db05ad834ec2cf615c70fed82aec13760b7b041385fec3c763d5b1b1085e248ffa7f7371a4782a649222e35067582bac157e1fd3061982ecc2c9616310448832bc3b7e092d72a48281c2c0e1e0704838341c2eb608db056d85b6c13b60b5b069d859ec2b8e0abb04dd82dec104e17fb0f1d87b1c7ab6362105c491ff415260af10f0fb8d242ec6166f05cc857942d89e529e524a99244921c5299c469891c8e4df9298592830943c4afb495fa4abd2562520d77451485dbb6253a1297f14829b4f46a1ef6d094c245c3fce433b068b7f8a7bc52ca493003778a6120624910aec8e23419d60aeb0b75827acc5c21fd30619858cc16660bb3040d8246cb4061e6b0579834cc7f7ef6c0c514c5bb5b591f229840a8b26b64531e8f6464aaf2410d29c290f538275c3e3e33331cc89b8cb385309374a147b0a61ae617730fe9858cc19d6179b058d8a74328530d670fc48237c67a2e8c974e49b8ccc66675470fe9858ccec4e0a0304818924414e60d730b058352c1196086b048d836cc2fe6085b04ad825b415d609eb2be1830cc16661ec9050585a6c1a6685c91384919a4cd522317044e859735793099f046facf2317933dbf1ead8909b6793e8c95264ba725fb920a572830b6b258d91fdc9eae49a0855b9209276d6482a9b5b9336517ae487ff4a3a1f5c995a48817c9b59d5c985b285ba5f392682164e487bdb0b9331091e987e72610021f890f08834441371e9c98445a13241915c9c9c964b9b243ffa2491067585bac3dd61fd30b19824cc1196085b0bc59749c3e0a55c7171382ac4194621eb0bc487d548e21e6c995a48817ced59c6c9840087e2412620b3131cb76b26e1a259d51d808311c2c8e175b056d828ec2e766cd0c964c20043f120ba9054a8d94412620b312ae38335cb8a259d51d808311c2c8e175b056d828ec2e769b48d264c7e2c109684c98fe9830cc19d6179b068d8a743d1930af329998a94391931e950592830943c4afb4957a4afd256e92081f06bb90cec2eddbf49a2308249c2d4e63d505536bd2614ae0cd70b6b94184c7a9b749e3a487ff4492215d91e98be5238e932b49102f9d6f3f69317770fb790cec183d9b49852b8335ca0c2dc48e5a4c232c15961fd30b19833ac4922f848f1a4c2415fa920b953a939a7cbfa930c0104248264c11aa1ee504f2893241792315b0f2987a043fa26d26f2a4c3434121a0ab547e8615264f822490fca4c7f9c9bfa0916eca4eb92414ba291112486a52613b20ba505bfbc526133ed148d8a4c237d27a1d14986bf87dfc9b6e0d670f478237da061fe498f02a38c37c930b7f4f247792712620d3ecf24f8e241afe9648d724c21a5f0923a11052e7d92618d21e2d13d7859732c93099f5924833fb4c930ceb0b75827ac3fa61633059982ecc15e60d331fdf72926ab7a468718847c926ec4e5d06d924c7dfc11befc48c924c7e241aa2172904028366490fdfc498f47af1261ace9c48ee24c7a94dfc19c49849bab123d893086906446b1273f12b848e624c35cc2ee61f730fe9858cc16660ceb0bcd82c6c1736e030fc24c28cc9805b849d424a6123b093175b065d66126dcd24db7380b6a1263cdac0490516a0124c02e468704cbb24c4621215cee024efe25009316050f028285b7f136e696fc4d805cb32d9f898434831a43d2a09951b28b762411e60af30f79829b43cda085d0fe9858cc1666091b0b758296c571a908918288225d271242730f7b64e26567e1756f1c4c27641a6ead88e1c4c78143c5a7012fec4dab1db4e2c2e0eec4c7a54132af6711b286b6269b6ef188e6c4d4adc67020ceb0b7598b843fa6163306b582bcc10b67270fcc4f6625526208beecc4c35b42eda08f6f4c4c7e3d12620b3ee4c4c205d12620c96f8c4e71c419ea1f7f0400833fc1afee2895344a5a255d1208814344878b4144dae8984008267d85120a810f5bbaa25a061968985938795d8511a68985d382f5d8511868986b38267d85121eb749e8baa263f8a0da50b528295c19ae08690bb6a9f448b6de2898573832dd8513080106ae8267dc1121fa90434831a43d2a3651047987f4c14e609ab5844820b4185a085d0fcebc22415aa09d50680be3c43d5a09ad0f51821c3e11308177b386c2263e2e08175f046422667027c86f044db9a58a121e8f7c848237d5e1284f17738a58253c11af098536879b42eda0cdf6d8485dfdf612d03106d282bdc125a0cf6fd84c2efc125a1ebeed84c2a35ebe21ffd04018580c18263381067582bac2dd609eb0fe9830cc2c660b33046582cac17d6091b05f982bcc12560d330f86aefc41b4a177f047fab2438a1391090f47be42619bea909046fa13c4a266f3a0d484c5db43dee0da50bbf8237c11fe93d0c884ff5c43d1e9809046fa5824ea8ebe09866fb93c43ded9e09b6fb9746cddce368921508325412ba63e70f2e658263ffa08030b018ce04bf3e0ceb057585bac13d61fd30619858cc16660bb304458232c10d60d6b04d982bcc10b60d336a04964cc3f8a0cdf627885fdc3d7e0bbf67e8879fba8130c13066fae0242efe08570ff38369527a1b809db60bb7047a6198098546bfdc5f1e284f105368337debe21ffd04018580c67020c13067582bac2dd609eb0fe9830cc2c660b33046582cac17d6091b05f982bcc12560d330f86b6fc577e3abf1118b76fc61b4a08ff0bbfbe14357e308010fc4877dc2fee93d10b5288ee43cee0be50ff3836559ba217650f648227467b2681705e191a0c2d01f5f18fc4835743d265ef32343966bc132ec9317a088290dc9e21df70bfba4f443f8a23b94e788288c6aa2450f4d7887d0c17ca08d305ee8597419d60aeb050e82e343fa60c330f6482ecc11960bf305058592cd02e0c3106ca829642e5234d8cd78c20043f121e9304299115c2f361f9b051087f4c1866168105d9825cc3c821df10b94830c339e3091b304b87f4c3d1a0d8d05c6833ac2f36165b1c7f793c61b4a08ff6278c5dfd27a1) (ReplayFast.packedGroup 6 0xf9d904e782e9567b3d031789874f663e5ab5d9053682bb4c6ca0b770fbb857dc3f6e0bf70bfb8349c2cae08770efba97a36bb3177f04c78367d8bb1e5d99a43b9665aeb1c5d9866f82dfd13b1f9d9bcc1aac64eb7a0ceb490c87f4c133a24c4c4ecebd643efe1e8f626c8237da9b2fed927409734d74b1fed98fc49dac55db20a310554ae9635db3080106ae87a4c176617b30439ace643fa60c33049982a3556322f051dffa98650e3217d30ef98262c2f36e2710b398212c169616cb04298aaf5e45208bd0f9e82cf42e7ad2d10b4885a0418e268172281753663d260b15040a886e59231c4d9b1b282db411fe0d3704ce8237c16ce75470ffea8664151a08010fc4bf964498a422f0518858c43fa608150b9482d44d2522be0d7accd21dcb321f7f0f478237daeb3e75975cca4563ceb308010fc487a4dd7320a310b188fa1c15520cd1046882d44518a24c51fcf85975ec921fd30b1982dac4ae217d30f59823cc1816098b0525833ac2f360c4b04a5830cce8961681042985acc16961f414cacb89c5ef31995986ae87a4ca7ee0a230b1185d742ea60cbd37e5645663f120a311f4382aa5f332e398ff2cc3574176617b3043987f4c186609330675b89c418d61f6b3cc182f742c3a8119059e82a3450b5ba598fc4a296414620ca9066882d4598b18a5985d985ecc3f6608730fe9830cc2c660933063587eac3ed635090b0e8797582321f6ce62cc200508b20d6b05b587f4c186617d306359e4c42d018459840087a4c3cbaaf990fe985f4c3b96179b0b408214c6cb66cbf14628fe7c2c660c2b0fd587db4ed620a230efa87d0c12e9af9985d591e1ced621f6cfbccc20041aba1e93294085a04f3060bdd0fa082cf42e7a0c230ba999ffbd7330bb3043987f4c1266350910c36ce662f660c33063585873c7331f890b9482aa42cba0b6b0bb587dac186616330499859cc2ee608730f84858c4d2521670f2ccc7e24195216a91c0d9a2a3f3331f891a43859741b2a0b6b0fb582d94186609330b59821cc87964e870b1868666ea8e8699051fbfc6413b20a0319b89e60cc666c52937198f4c42c661fd330c382b2c14d61e1b11df61a675632a6191dffb2c653e320b15604caca64d9a67b19688c6ca661aba1ef1618cb52643fa608f30ef98302c14960ceb0bcdb89c4a64e0bdd046882cf4df0e0c22ea4cc20043d260bb306b9821ac1ad60a312c3a8d96c3e1208d105a89021418461685749885a042ea6083318a982b13813316cf05d2a4463fe331ecf051b82e9527a19f199dffa98650e3208e506a582d2c3fa60c331a8485ecc16d681191f4361c661aba3d310f2183644810a316569686ac6613b2e528e58cc7a4d923293190fe98205479919319b6f483654133a3486e18cc7a4c11960ccb056585b2c3d961fd30619858cc12660b33052585e6c18d61773043985c6c11d608530f84961d42d0a0c230ba98b36b92331f8905d98232d07820a30e88cfc525c4d19119859fbc4c42d9da1198f36b7e238233fc315e186046610020d5d0f4985f4c2f36e27104299271c557a7ee9052187cf416a2c2690b406986790a22552e30cc5dfc1a6e0b67066f823fc16fea5e8f50ce50c4194e082f056785f3c2eae0bcf54f46486649222e35067585bac7a624ba0fe0cc367d7833d4194a18b306418ceb819500c730677c92b8197a0cc30dc3cbebde8ea0cdc05c3bce1fff0bdb85ffc17fe0c3f42f46e06614229019680cb15a43ffe17b70bff82ffc187ea0e8e80cc7ddd3bd190198ef3b15a41a4da0198600821257c9217810b8887c443bcec5695ab487ff581e2338177388299c19d609673cd087f4c196a0d6b04ae944cc3fda16673e09824b4ac658be98f028305da7d1b3e9861baf7a3a7d31717044b8589c2fce0b970bcb8215d4bd1bde9859f87cfd2bd19de98bfb8595c3bee15f75074637a6105e17cf0bab82f3d0bd195e9869fa97a3cbd317032d17697a741d208df42f4f67a4b45e17030ae7767a6e84ea9e90ef19c05b53d394e97d74a9ba42d9ef249047b85e95edd21ffd1248833acc5c21fd306b582574d0428bc90b1f8307487a5f6e9a83a8265dca5264bb15a48c4234dd3e2690fe285e9512d1fae98bd08573cab7a249179248280c12061ffd067585bac3fa616330465835ac15e6085b34109b29cc4e6599904d285e94154a1e7704bb98004ba4e3a34ca74e7924185e17a12ade8924419d616eb04f598b843fa6163305998315c17660d6b0579834cca906095cd074c27649b6ed9694f2485e8411be94314bb4b12c527a20a110fe29a19587121ff6cbb4f15a46772b56904018580d81e233814ab4bb9c419d60aeb0b75827ac7a6293d10fe9830cc2c660b331e4687f141766088b0465821ac1ad609b305798216c1a66b808dab4dbadcd3429e08cab4d6ac49dae27c12d01715a63e4a754766c4bf6248f3dd9698ef182e9592d20cf558a4725a611bef130c4b4c7bdc3f121e937734a59a413da15ed0bb382cdc15be1eff0ee785815b291ee698f538275c3e3e1f9f0fa78581596923332cb34c7dfc1ace742704cb878b411be08010fc49c04c3c020a4905ab916ddd852c86906b9a1524db2de26986bfbf1a42b9dc26984b085a45a5a1fc698b0287dfcdcd2b2290f47a61a410d20c6904cfb61a41ace08df7c34824dc6ca273333a537e1a63fce0be72139761a62dda1fe6cc34fe4a4133e09374034721a614ae0ce1338c82dcc2ee60c330b1985acc3f665986c034c359c11be1f890f49b8ea5e4926e3331999d51c12da1fd30b198280c1196086b06b582bcc3c36085b2be187b25675249c7211985974d8260852d9d4f14a5ca5223bf30c378ea6109209973410b14a5ca521ef76d64aeaa43ffa08831d809d6f4188e16470f238c4242eb60adb04ed85f4c146617db051d87aec1af6173b0f6d87f4c2c663d5b048d8216cfeca178905c48588cdce60a232cb98310c2e8660150424832bc157e1dbf0b379fdcc120a097905ca87b945e3e0bc8dd54e2f25c15275bd188485f4c14661fd30b198246c10b6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8967c282b24144e0c6943bc85e85930ab18504338229d3b0a9430e7c2e5e14162ed7855ec28285baf0b09d973c265e1618d28384f3c2c9e35570ab18568c285e8414da8779313982f9cd379ab85e4c285e850ef20996f9c2c7bb43ece16df05cb936dc18d21e2d41c2fade42f42d684dec2c5dfc133eb3d8cec2c29b52d09ed858b16b10135b0b085d6ec4736162f42ce84c6c2c5dfd530ab98504cb878b419beeb790bd0823fd87f1f9858f16a7413730b0c575f24878b42f42eb78d4c2c778d7891c9858bbf833d55292e268d8c2c58158309d185fc028319c10ce08377a0c706161ace093706cf9ec9ded0a0c670f9f8325d9d0bbe490ef1b5a13ed0b70830b708265bad0b177f654265a16109209d97942878c42b921e2704ab87cdd7c921de34542a7413950bbbf975bc62a163c5a17e6f942c367c2efebe490ef1aa525310a1ffd3d93835fd890a0c9762028267c3d1e0d670bbf8237cb45e166d05bfacf64140a9a30e242c5dfc3c0a87790f478359dc10998858bbfa3c143c0a1e2d43bcbbc14133e1e8f5042b821611bebbf8d042c5dfc3ece08676202b3fe51792166d0f337bc162ece0d8f056fb03e31e0b177f064b858b5880a9b050f768363c15be7eb145e4968bc2cda087ecd82c267c3d1e08df05bf8359c2efeb3d90502a3fe42efea949064b85dfd880a166d05bfa68c33a0b08df06cf8265c3c0aeb790bd08263c19be08ff0bbf82d9d87f1c50586b387e256c0a1605066fa78158c320d49052b82c948b6e0d730bb987f4c2c66166b067585e6c2ed60b1b12489689b3c0b177f0bd38775c2fae16df0befa97a36c0b177f6d02833542f4e1dd70beb85b7c2fbea0e90667768178ff20cdf720282d9c10021f890bbfa5015980a1e310498834c42e6e1eb7052ba4f443f8a0ba57624b3124176dcc05e60c82dfc2efe0d37047fb65a3280b0b5746f47901618ce083759f47101619ead80564027e01611be1e8f72f4760161b1e0adf3f58bede413edc805fdfc8267c1002a0050f80822049b6e9430d002c7a3c11be5a2f4a188300c3c06169545f49598414adcff9846fa3fe61002e7f90f808289c3c0a9430f3fcc7a3d2862c7f98f0282f9d17d1fbf985b687bdb77f30cdf61fc878c42e6ef3f96c7c82b85adf1f3f984ec833842dc20a57041b85e95c4d1c3f9fb7c8276419c216e1188485f4c14660d330fe9858cc166608cb048d8216c13d60d370fbf8924416fea9f9054f8cccc3f8ae268d4fcda0855632305148fcb89a42f4a1ef6c8fcc23dce64e17a50f968acfc3c4a0c2506778287c3cc61f712816859a4ce4df6f9ec7c82b8575f1d6f98fc4aebe43c6208c90b9b85add96f20a56dd7cc2124beca17d30519834cc3fa6163305998246c10b609eb5a7c877242bae09b70bab8ececb45e0ba537398c14414da3bb92ef98c9f369f31f7f1d9d968bc14da166d05bf8573c133e0ba57d18763e711f209b70fef85cfd52921fcec47cc337c1a6e099f0ae782e9552920d3f59ec703e63f120b370f9b87b7c15fe09ff04a487d244b020d6b0fe985f4c11e65f6518848f20552921dcec3bcc35fd76f1fb7985b6968bb76f30d670fbfa6de63d1eeb7984cf824dd26f1cb7985ab83695a062b3d90ef1a22c326f3bfb9046fb85e4131e9d7905d28369572a2fc18cebcfd5e5f832d4790617b24c54231f5798ef185e95caf28179063b795e7fc9215cf0fc49c20cf306ab193ade833ac2dd692190fe9858cc17560af30f64977943ed9e17985b3823fc1b3efe78c0bce39e43f11fe7985bf8263c3f120cdf513c8778da4f28e79bcc1aac64eb7ac5290481833ac15d616eb1e9887f4c1866163305d9835ac1036091b0f3582bcd00f21630e93cc34dc2efeb3d90ae7689e7f832be496a3cb2ae598f217ff74c485f3c2edad8b8e63ced1e42eda0d6d28746d1e767b20c2eea3cc7e2413b27983558c9d6f58a520ceb057585bac7a620b031d5f8240c3fa60c330b19835ac1036091b0f3582bcd00f31ec90b14a3b037f731f8905948312411be0b67047f8263c19be0d9f59dc829b5f8325a030ef187f4c19d67983750ca50c567d216ed0476a77a4a3f67f68d9dced6e43f8abdb90ef1b4f65cfb29a395d1caa4e37b73bc195f24833fc2eda0d6d0f36a1ce413b250e8dadcfbae43e5aa5b92ed6af0634b731de34d1cae8e50372f1b905e79d6f43ffa921904b6ba4e51271f1b98bbf834dd6272a9e904b6b5f65327275bcc0dcc276416fe177f069bb40c58131eeb9fa5cbdae43bc6d3d973ec7dae77832be49625caeae5d5720bff6f2485db4142215f6dd5ce1ce4185ef9d972ec7aae613b2b2b9655cc5edc2eda0d6d459c6cae7a06262737cc4bc4c4aa021de10ff08914c1adac931399396eb416b60b2f539c828fbe973f3395e0caf925367298b9785cb12e62ffe176d74c4a1ce5b1730a110efb662e617fe176d06b685c94e92215f6f85cfece4e34a873904bf830bc3fee70833cc1aac64eb7a0c250f12822fc7a62252d040882f847b6260dd2dd682d6d4e7316696c249ced30e73c9316fc47ece613b2d0316798bc4c3367317b70bb6835b42e4a8b39b2488595be6731de3069b82dfc2efe8d3978989a89d7a7270830ae76f4e62d9e163f047b9d6f43ffa627345e4634e619eae53904ec9d6f5b272fc68f29cf40c4139ee2691e9f831dcea8ed9398ffe9ec6332731ffd749cc7894ffa1a939866f8367d12730b7f069bac4e62efea5e90536825b53fb20ba5055285e9412ee0c770ef29e60c66e20ceb0b758f4c43fa61633055982ecc15e670970b2e87fb5d471ba39840ebae647d0d9a398b36a50c3d47308490f49a97a4133a166d4fec825541aaa1795062a82e94134a0aa50bd2879dc12ee0c773cc19d6f49d4a0ceb05758f4c43fa60c332a4e82acc176661871d1a8592c2cee16310ba185d4d249208910b2885dec3ef616410bad8236c2fb60cbb059d823c45b219fd9ebec8276466e275bd0ffe878fccc32e268ebecf0265a06215cef3ecc5d7c14fe168f0f1b87d7c12ce1e7f063f87a7dcbb2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d450ef18369c3bae0adf4e827f5161b2e1fe7058b8289d8a0a176d78a2ae6131a8bbe490ef1ac5154a8aa94578228365b4a8b177f0f738289c124e086743bcaa52419c208a6d4a2fc515f30a1eb74bc27c51617ce9d04d8a2c78c43c4e1f374e82785162c12f6450f138255c2fae1f3706db936dc2fce0c690f16b361536f1f645d222af9242f424db70f47a69141b4e0adf373489e35d6f21f16cd22e29143bfe15e713c6ae613148bb2454a228365b648bdc450b16878b467720b1705f38289c172ead8546c277117a88a0b1705f38289c172ec98913c6828451b09d4458634a1de3288b0c690f16a1de3488b1de30bd2823fc9b6e1e8f79c28237d608a0d970634878b5e08bef0543bc6c116dcd2) (ReplayFast.packedGroup 0 0x6cf8263c16ce0cdf0fbfb85149b6e6e6913c6bb6143d1efd4543bc85e857c92))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107)) (b32 : f 32 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 86, 97, 106, 113, 124, 128, 144, 193, 214] := by
    by_contra hno
    have : (neg 32 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h86, h97, h106, h113, h124, h128, h144, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b43 b48 b53 b56 b62 b64 b72 b96 b107
