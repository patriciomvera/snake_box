import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857))) (.fork (leaf 18143082815497) (.fork (leaf 26939175837705) (leaf 82208726765350394861289480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10671579283) (.fork (leaf 10403078283) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 34636696870935) (leaf 52228882915351)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 21442960056323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (leaf 88253503491431971867082756)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (.fork (leaf 131404458746027) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 31339638464533))))) (.fork (.fork (.fork (leaf 64325255864341) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 103915996881045))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917177864399489368212)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 31339772698647)) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288604825)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 48933166948361) (leaf 57729259970569))))) (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 59929625468997)))) (.fork (.fork (leaf 51132458639373) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (.fork (leaf 44535523155985) (leaf 44535388905489)))))) (.fork (.fork (.fork (.fork (leaf 140243660158007591654981776) (leaf 140244250453817950360633488)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 65426915254295) (.fork (leaf 65427317907479) (leaf 103367511432038939215151174))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509721) (leaf 123709622493337)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025113761))))) (.fork (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807751488355205487820840)) (.fork (leaf 132506789404841) (.fork (leaf 132506789388457) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446)))))) (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192074449)) (.fork (leaf 132507192074417) (.fork (leaf 132507057856721) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615723) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255332443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599019) (leaf 17114816747)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607285)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 70927023824991))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243663455)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224686273) (leaf 141303419248833)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4276487)) (.fork (leaf 4309255) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4325687) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4325697) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4292943)) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4325761)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4489633)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4489675) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 4473317)) (.fork (leaf 4407783) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 113259898847256) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 116559775957036)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116562057658446)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))) (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))))) (.fork (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 38924746820)))) (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 40133034092))))) (.fork (.fork (.fork (leaf 40267268206) (leaf 40401535092)) (.fork (leaf 5538369) (.fork (leaf 46176444995) (leaf 46981849669)))) (.fork (.fork (leaf 5817021) (leaf 5898951)) (.fork (leaf 48458424905) (.fork (leaf 49129595467) (leaf 49263829579)))))) (.fork (.fork (.fork (.fork (leaf 6079197) (leaf 6095583)) (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 6243057)))) (.fork (.fork (leaf 51277341265) (leaf 6259443)) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373))))) (.fork (.fork (.fork (leaf 6406917) (leaf 6423303)) (.fork (leaf 6488847) (.fork (leaf 53290852951) (leaf 6505233)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6587163) (leaf 6595163))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x136400ffc07de038f039e80ed007b607cf01f680ffc4d9b222c21ff8937e84ec26c501c781cf407689b1d07fe07ff01e810f4acd8a66ca213b24dfc14d59b14864502764a0f829aa13ca6c5526fd09d84d8a02173ea5829a23ff81ffecc332624a1264937e84ed02770277814fe0a6f053b029e89a9c07d503eb03ebc0fb00719039c03b1c0ec807a003d903d980f94078143bb335a544808adf021740cb87ff01f659aca8ba69943053547ff0a715144c051403caa3c5d1ef6a807617ea1919191e86494326232380c90064a032681a680cec0d3f03488162a6264100108e085354322934e90812040a0433011e811ec0e36071f839191ffe8adf0217016348c6a8ba702eb219687ffb34c11cfc0ed607a781ee00fa207c1456f010ba05d43ffd9a4c844407278397c0e640e6f073b839fc99441d0a9a2c07412690a3ad80ec534769164876607a301f3268dc1db80eda48b243da0b8550adc042e46670fff6685a1c140e120711071381c600e380adf0217102b438ac10010a6a85ad6655224f8094004a104a301c980eb2075a03ae01d800ec2076503b301da80ea88ea6662f133a050428514051301d591d5eccbf0238210b80b1a2383023e222d811ac950c140f047047ffa2e982a4e86ec4376a1bb91bbc8adf0217016340d4a06a606a781aa40d820d8e06cf01b580dd006b0035a01b280da406ba06ff81b3898b2075651c1932b01d7cccb642c7068850be23fb50757a9b59116c047c465d232ed197e8c8e03240193419ce0676035026e08200a11c50a6ac6610757a289845569ae442490211c4674bfe5422c65e299408e4e075b03ae80ec40ece076b83ffd15bf320a99343ffe99280eff077b839580f040efa99310adf0217407382c503ffd15be042e81b923912644a2edc1cec0f4603da01f300fb8042e02c689dc07bf532050a94073103cd01ec00f6a07b902173e9782170163498ee8400423822058088a0446039d01cfa2c6c11c10a6a8c3650cd931690b220b2707af03e5c0fa00475047701dd198c629ed451303c9d33722209422e08d685d301ef12e56864a0342ae61829aa2a3c52aab6092be5402b81650471429aa14503300407142580291809ea05310eb6a13f9120c8bce7ea52fd7460b822ee067c14d10a6a8ffe03a703a5c1d0c0e8f039201c180ea0074d43a4819148ace84ed0277029f814fe0a6f053b029e896ee1d4a08d00534429aa3ff898424c11438201ce50c8a4a0f4276813b814fc0a7f0537829d814f44b770e850534429aa3ff80e400ed603ec21914941e84ed0277029f814fe0a6f053b029e896ef2ee20a688535461ba3ff81ffecbe5432001520448086450643819100faa07d607d781c640e340738076381d900f4007a103d903d980f940f960627a37fd1a9e0d4e0377088c44414152703c0aa9c45bf404ed03bb23c5d08740a1f056f8748df46c14d197ba84ed027712f7d97312f0a1ffc071997b94a0f87ad0534429aa3ff81ffecbc203ea81f581f5e0738076381d900f4007b207b301f2887ac8781428a813b814fe0a7a03bb2fd9d174c07d9456fbe8d829a3283d09dc0a7e053f829bc14ec0a7a25bb81db41ffe8adf029aa12740e844bad438e81c881c2e870d57ceca9683f081ee80a6a851503b703ffd9732858607dd108c9441a8786477b21d041f760f76054f8fd9d3a268ba6842545227db304004238214d51ffe84090205010c810cc08f6038201c200e200e260717838d81c6e0e3f03900239c0e0c8e1643862127486b685151118a353c15be4b7a1f15b35082c3107dd41bc1c520800853542d6a3ffd96908817049f01280128c0709072781d680eb8076103b303b581d0c875447532127486b68515245322e982a4ea23142c302c78163e06ec46a783af915be41b5435281b201b5e0a9f042781b0484fe8be6218201d590ab28bff108b09f68200216b59650854a054b02a5c1c4e0730039903ae80f320f3607af03d7c1ece07b407b781ee00e928efa43b8b22a59162239121ada2c7c83ee8ba603d6a21f80ab2c2871eaf053547ffb289896204af5428b01c441cbe0eb603cd03cf81e8c0f4e07a783a3d1dee8edf424e88e4486b6c8a645d301618163e80a20b5a8c3647ffa2edc0bb80bbb038e01ce81cee0ece07a381ed40f9a0fb703a724f6c472248a642c302c7c83ee87c54e89a21f8153e06464dad0acf829aa3ffd95c20e5603c201df01cae070d03c001e140eaa0745424e922990b0c0adf25472744d0c9899748ae304004238214d547224ac8422201114088c088f0382839381cbc07310737039d80e7c0e7e039221ca5093a48a642c302c78163e457e84ff0535655c81de40e54077a075381dd40ee00e1703a221274914cca8e4e89a65d5f46c11c50a6acaa8454781274126c049c039281d441d3c0e8703a501d300e900e0e04832d825fb3d29b4951c4aa345f78efec3e0d1488953807250743838380ea03bfb87cf0535428a92a5895268ed72518c22c8200a11c5082528e286344a8f21582efec733cefee289c161895124a8443ee0efec7bf42fbc0ea28b1f03e4269797f1c10050a6aca71428a82c7c94f48412041301c84670f0026855e40c6468f2323819ec4a7220fbabf8c75fcbf8c3d741c941d0e074a0707418b82150744d0c8c8c8f4324a32590c988c8e032401928192e064d067b01a680cb00d17069f8343c0d224a47170a928b40802847162949292894968826021a810d810dc048102410be76519508b206341c880e8042b00ea34a4445f78ce5c3e0d28fd0e1407280743b28b59e1528f40ea1031a0a6a851525169144d9462ce5e104c0435021b021b8090204822062c0098390839fc0f5007d27e7705ad461b21618944e85f802fc8c2f8aacafdd829aa3ffd0b200718073781d881e7e07b007cb81f300fa007d1074ba3bfd0ee8849d21adb2299174c058620aea2a7c15be808a08e08535461b21ff81ffe925724f1216400b220b260593838b80e300736073781d800ec40f3f07af01ec01f2e07cc03e8811d411dc061d074ba1274914c858620aea2a7c1f4e8adf20ada10a808581006464701a000d10069605672159993766706931487990238214d51ffec98a428b0387c0e22072e072f81d641d6c079a079f01e881e8c0f4e07a7811d008ec0e8f424e922990b0c0b1f03cf21ea915be415b454f810a83a26842c0be39006829a211a00932042e93710fff42a9017f82bb41ff89366071e073d01da1f52c100108e0853547ff126990814047a047b01c651c6c0e3f0322813ca452414d5186c8ffe24cf218840c4407d54322c99087ff1265c1f5e0738076381e800f64bd6a0a6a864524c6811c10a6ac98f423c013ca4c54866c24af262a1ffe87bc456f3f2182d6a30d90ffc495145b302d9c176e05dc05dd02eec0bbc0e36038e01ce81cee0ece07a381ed40f9a07da47db925bd085c497118a387be87ffa2b783df414d51ffe874e49ed922990b0c0b1f03e2a2b7c153e41f742150744d0c8c8c8f4647019200a2a0cf60340019c0159e843a0c4123bb992a4078254e2a2e982acc521429a414d50b5a8c3643ff1246d0b6805b505f7817e00bf205fa071f81c840e7c0e7f076b81ea00f7207d203ee01f7992708586248f1229c3a8411c10a6a8fff648f01d41093a48a660b6a2b7c82b68a9f0e89a1919191e86494647019200c940688068b819780aec8b2f023e21605123e2bfe1ffec30f456f07c08200214d10b5a87fe07ffb22910a940a96054b815300b6c0712071381cc00e640eba079b03d7c0f6807b643dc01014101e48b103dd323f9093248aa02171817829aa3ffd0e92c8a9424e82c7c0f5a8adf20fba213c10bc051507abb239891ae42bf423823ffd0872429c423e232389176868885550fff646ea2cfc15ae86846146a192008740cd6133f047047ffb0afd0872043a221d047c823823ffd08e40b3f214e22b5d191c06844342a1a19851a8cf60324019280c9a043a02aca3358199c068c033881dc5174c05805289822fc123c36651df50c36465da32fd0c90064d032c0345c0d403247188d042e801d053442c3122a50932042e07ffb00ad15bc3d5e0a6a8749424e90ac10adcf9ba0800853542d6a1ff88cae893e02500128409440946070781c240e4c0e4f03ad01d700ec2076603b423b58080805b223b4215b81d76876d6442a16180b1a0e86424ebf518238214d10a6a8c366433a28580a2a0514051303a190eac8eaf424c810b8470626d6445b011f119748cbb465fa32380c90064d0673819d80d402c080623228f9eb4414d1905284990289010b878380fff6009a2a7c08e08534429aa30d91ffe888646532329d0ca886554647019200c940c97065d034381a2c0d1e034f019b80d0206a2065b019f00cf405720a8e0235d11ac93cb445b82e9808f8c66f02428121047062e0c426b01d591d4c8a461fb381d51138e852c02f40311955460568462fa15a80c242bfe0a6a8fff4743212747c788b1f20e423af9109e0a9f23dda10e40874043e075331f60900407545118b0d6d1a9e0ba60a93a2f980d900daf02aca1bb119ec8cfa435283238192e06c1034f01a708608151c0e5007568238214d18ff68c8e065d0337c291211f208e0853447ffa195819ce0cef033c81a200d3447e5429b014e414ae047c465fa19340d404193459702fe80af089f608a3053447ffa27190ce08648069f0547083268541459702fe8147c04510af10470429a23ffd14dc050d050f83abd0eac998003aa2271919be86704338a32380c90064d032b033d80d100cbb0343011440ab2847c430b02cfc0af0856215af479103aa288c51a9e06fa23cd011c10a688c3661468cd5808848ca64653a1951191c06480325032e80cdc067c02aca2e984a260ea6426b27174135c8a3f06232178408f8ae67293d0534453d8604d8db68cba45d3032384a261cfb1d4d053459ab11db48dbe8ba623c3214e0302689c6465da1920338411c10a68844246532329d191c0648065d0337c0cc2066e218f82719138e8ea642940295c0a5205e8023e23abd54fc15181518862b43ab414d114f60a6e0221250a04e3414d18e744736450b029ec8ec2842e8189053547ffa15781d0cc737424e90aac163c076d475f22b7c153e07e560ca2213c8daa8ba60a93a2ed80dd886ee46ef21a941a9e06a906c701b681bee06c506dd01b380aa80abb07e3b1c440ab2867c432501950221416188e6e858a0edb42b01d0d053547ffa15788d640e86424e90ac185560b1e03b6a3af915be0a9f03f2b0651109e0515236aa2e982a4e8bb6037621bb91bbc86a506a781aa41b1c06da06fb81b141b7406ce02aa02aec1f8ec6df47ffa21bc08740ea6613f813480fc4bcd403f521d5909e8060605ff83f190fd28fd647fd83f5d1ff407ec47fb81fb50ff20fde47f781fc10fea07f247f303f9d0fe807f103fb23fb81fbe07f843f701fe91fec07e443fe02b180ac40fcf43f3217c00b4c07e847e7215a875dc30d966ac335c0a8e4197829a230d90a80043e19ab0cd720cbc3ffd8d6c0754636683a99087446cc50c81cfba1520401829a2cd5808848ca64653a32380c900cdf232ea19b8138e89c6618f817a00a520ea64757b082554fc0d4f151883618267488c51a9e0daf037544be829a23ffd09320adf0217050908cbc4003444323299194e86544647019200c940cba066f8341c1a5e069e0337032d80cf808d7446b319888cde0ebb429a214d58cfc075444e3a2719863e05e802940f8650a520ea642fb28e0c1d5e86f846fb21d59144c06a50354829180d7006d881810470429aa3ffd09c04661045b8156980308eaf423e22afc144c0484026c0fd9c753411c10a6a8fff421c810e808f88ea6448f022d8138c0eaf43aa228994e2c2e9855bc22ec8ad0950c11ad042d286b053443ff0337c1a5e09c6607e09c78200211c10ffc45b24204010c810cc0867021a01c100e1007100713038bc1c6e071e439002018080c08e7231303ffd15be0e4642c4118b45f0685354427810b80e0c849d17c82145595bc8419194c86544647019281a3c069e069bc227838a21ff81ffec5b70383307218c327b1a0a6a87fe07ffa15b80e28c5b70383212748c08858620e427b191c8c955945d382abc0bac0d1e468fa1a41191c06480325019b40d000696033801a100d300d3f0d8782b3d8030c31f0bc90e4642c40be0d0a6885354427814547b641c98082d2353c0d6206c506cb036bc1b9e06ea037d0f6240e18c5e2453d81109194c8654464701928195e0d0e068b034780d3c067c069bb397829a230d91ffc0fff62e5a3238194c0680034681a6808848540029c0f16d0bd005f442f082b3d0ad08a9f0557816650c58186a0b5a8fff4683834780d3c056c456ba55642a3805e802f5016785fbc85f445b7216a91a6c85e102a801658da4414d10b5a8499021708d5d2c94100108e0853443ff115d10888044502230223c0e0a0e4e072f01cc41cdc0e76073d239f88b0c458b42b71163d0932042e22c69031008d2c00a432ca32dd191c0c97068f033e82b800589156f0535628c07248217016361105161d085c074142c6c226a158072482c3115f81ffe8adf07ffb15d80e48c21d8af30fff42b7115d80e488b1f03a0a1cd1153f086a085c42200e83456747ffa2b7e187c19190c92864c4647019280c9a069a069f81a46113c305cdadc1ff81ffec45b22ab038f81cf60e9f5f4f21618163e0fbf47c722b7c5ffe15591dfb22a7e24bc14d58a1e452862a621c280e50076c0743b14a5093b10aa1ffec52c056f8100508e285356291114b9104c0435021b021b809020482070721c355f3a049d1dfb2744d0c8c8649464701928194c065e0c098db1c7d9ec0c51c2f447e0733c3e787ffa1f0515bd11fa0e1511761ffe8adf03f0914888a2e870a8635053542d7230dd16f60626062701c740e780e9e6107a1275f3741d490a6a849d028abedb873381c540f3a0f7a7cdb053547ffa1618895c427e170a9141415be1840424ec47d87ffa2b7c5ffe15591dfb2744d0c8c8c8e067b113e50ea28b1f8939053547ffb1375093a0b1f227927a1475fc14d13a2686464324a32380c940cf6069f854707d1a8a1602868287c89c644e281bd1e851fff07ae078b23c9933002fe11dcf053447ffa1c941d0e074a03a601d201c1c074561eba8b783a26842c032321925191c064a0663819b419ae0d3f0268054707d1a8a16029d0905c143e0744421d06044d37c14d5186e9e5446a78373c0df40dff02fb22fb917bc0c4f4633831980a928b56429885a582b7016a088fac4a1039281d441d3c0e8703a5038381d2cc18b57ffba5187ffa2c7c8938449a610b8ebf87ffb085c3e443ffd892cc2170f8d42123a274494623f0715829a311f81cce07ac17d101df95ffe155920c5a744d0c8c86494647019280d340d3f0a8e0bf845fba8ee642868287d1c2cbffdd29414d51ffe87526119288350a2a078643a10391c1f7607e107ab01f501eec076e04278744d153e1e544323219251a9e0c8e03250329819ec065e02aca604c174c27a11b638ef6839410ac0743c1ff8130e445607bfafa387ffc100588648412038e81c881ffec437200721c5515bc053447ffa75e967889d134215010e40874043e052b8323d0c9286480325019980ce00cd704cfc3de84cfa32f9192e19b21ffe8adf17ff8556488021c560a6ac425439401db01d0e849d22148be810adccf0a0b0c0b1f03b73086475fc14d51ffec418220423a790a2a049d056f8fb610b0c0b1f07ddb08643e343ffd0f828ade03f0abffc2ab23bf64e89a10b008541d7a43232323d0c92843a021f42be87ffa2b7c5ffe440043a1255641ccec2cd0a6943d74e89a10a80c8c8c8f4324a3259191c064803250325c194c0cf6034d019600ccc0670068b8197819ae0d3f06878604c87b843e60f85431c1d2d053447ffa75e96d8e33c4421c8267c14ae3665445f9f6099cb83a5986388b1f02c342a79dfb400d83ff03ff81ffe87d503eb03eb91f5e07d8038c81c680e700739076381d900f4007a103d903d980f940f9621c430ef8870a4228801b053447ff03ffd109e43ad03a6a1264085042fd4647a1920198c14fe456f074fd31048a57470d053547ff0261c0a2a0f7b429a23ffd15bc42cb07ff03ffd873c8ba603ecabffe163c14d11ffe855e043d8744d67889d7a4647a192514ae043a0324019280ce00cd717de2267c096a04e44267217a05574361a1ffc078161b80f7b829a216b51ffeae0a453b829ec3026c313465d2197908743e3d464701928199e066d0348054215c1e14fd09f70b6e829a23ff81ffe8ade21b1a2e9886ce074d424cc2f687ff011a00fb2afff7ca70ffe07ffb0d19087407765602a10f886b4c0fe0a6b053547ff01d3586160428217eb0bd50c8c8c8f451301450142c0c8e032401e551e2e87d9433c833182a38f9e20a688ffe219f240a40e9a84991f9ea74fe17ec3ff8867629ed0eed053442d6a30d91ffec320453b8604d19748cbb432f232f9197e8c8e032401928192e064d033681a100d20066c03500134038ba1a6f462322f191acc75e9f9ec14d1186c9c5d554f0535424ebef3829aa3ff80e5007644743b0ac1093acf0a1ffc2c0543bb22e99600c14d1093242fa428942fe834f234fd191c064a06530192485faae860a6a84b02038a2918099884e61377042e7d690400442b010a0206489000fc0227d6179010b9f9ec3ff80eeca9554ea342a817ff810b87c7a42e309e883eec85ce075e2005303117dd4ae850edc400a60622e38844323299191c064603350337c133e0fbb02d6a3ffd85a6875e5f9982db90aa005892ef5053457ff810b82848400e42882fb69dfb30b29125ecf121ffeb3431dfb275e90854042c0e89a10e80c8c8c8f615f0649a14a42998647019200c940ca60663833bc0cf206920333019c019ae0d3f04cf85471f295030429ac2fbc1dae07b903ee41f7a10d8535859702fe82bb410ba05fc5564843232ab1eef420946a7836188418900e4267210340964a9d61a0e1006459f8ad7861b2cd58851a0c46459f0ad787ffa2cb817f41b0f42bb21a090c941a2a1a0e8684464701920194c0cbb3a490cf6467ba32380c900cba068381a780d027166134d03ee1ffec2762137215281c4e0eba03da01ee213843ffd086407080713038dc0e400adf042f41f787ffb0991176e071c073b83b380f6a0fb7056f8217a0c5c3ffd846cc239458f9096517de073e076b81ee40fb8423b82db4255438281c440e3108aa1ffec24d439b01d880f6007cc03e8908ee0aec100108e0c242422201114088c0e4e0398839d81cfc085e844d0fff611523ad80f340f4607a781e7915be085e82b70e97074781c9211543ffd15be085e03a9288351eec074107dd81db80fc3056e1cfe334f0ea10fff456fb35f856fbbf68a8e2fdd829aa3ffd15be422020da90304392414d1093219b908d50535439222c7e060c82c8f5bc3ffd15be0a9f20852bffc3a26955903232323819ec15660a6a87fe20fc0fb68200a35381b0cbfc60a6a8c3747ffa15781b5e06e5037501be81bfe05f645f722f38189e8c7b031f02d5944b615260c8a601e83b88712039801e641ebc0f6707b781d25163e07ba43d6abf8d19ec8cfa46470325c0d3c069c0a8e0bf2d0a688535461b229e80a2a375a45d34197829a214d58390844403820393c1cbe0e6f073b839fc0e4a87425dfb213b409dc0a7f053d0c3150a2a0ba67d5904004238306d508120866071b038fc0e0ca106458f832990ca88e46438b232380c940d1e033e055657fcc14d10a6a8c3660c5a1c980eb2076003b281da81d0c876d458f83af9832884ed0277029fc14f407544753214547ece8ba617fca33d919f48c8e064b81a780d380619430d21820eabcbf2d7f1c14d1186c8c464296018200a828c2f45ff85228200211c11ffec173422281118111e0478023c81ce80e7c0724458f81d050e688a9f10590bfe56d6a8cf64647034780d3c2fdb42b9410820ad9057482da416b1106875283a822c7c7c7c14d182ce8b1f10cdc165829a21e7877ec84ed0277029f814fe0a6f053d0efee07743a5d163e3e1a08e08c3647ffa2a7c82768591059302c9c0fa0061d07d3b03f40ffc0fff60a18bfe519ee8648034081a241a5c056642bb217f82f241ff81ffe955942eb03479191c0680034b1a28829a304d11e9c2e1e42a0029ec34be1eaa824e075020960bf2c3a36410a02ae25702005414d113bc0a7f053d10432006c14d10a6a85ad461b2261c801ac11042fc017e40a2a181a4276813b814fe0a7a03c221de5185ebf67434e22e98192e0cfa5ff305346085229fc14f440c64c0b0d1e97e58746ccbcc16b5186c8bba05dd81d39163e07c543df2bf8d623c33da0a2afd9e0874be220a582f5e0a6a85151fb3a88c5176c05da06a7841e40d740daf03728373c1bfe70660a6ac0c6468f2323819ec40e1474b2be88093a154657f182e984f9b037a0e888b1f17f18ee783a2a2c7c77f416b5186cbe9642fc017e4185e869a434ea32380c9a0646065d01971f3fc16b5185e8a0e45ff2e1c829ab01cd53e48ba605133f678aacbe8d916d2290829a214480a21002a093acd3e2be415260a68c0bc428907e183e0a8c6d5d0c14d109da04ee04ef029fc14ec0a7a1199a16b5186cc09a45dd90112052416b5186c858d13b8217e00bf221df0617afa0834d460250cfc8cfe467fa32380c940c97032c81924197cf9fe0b5a8c36603b22edc0bb80bba076701ed41f6e061c077721e090f7cc0740238214d51ffea9ed451301e590b1a407c12f9a97b180f08ca74c43011c808700551342f045c02b622359286c341e4be6a38e4bd9403a603822e980b1a4038156f40420a6b406d43dc8a0883d65011c80d08bef02c689dc03e0d014d8090c0496031a1f71411414d553da85141411216b5186c8fff42fc017e417ec0b5f03c7216340aa20c2f4a8c9ad5829aa3df80f80373042c68961d33720a26046b211703c941de541141e1141143b5c0b1a27700ebd058a2020a884828a18e2845d023590cb28cb64647019280ca8c90e0b1a055a423823ffd19ec867c467d28949191c064a064b832e80ca80cb710d788d68200214d10b5a8a96054b83ae81ece07b403dc016c48024c013427681628302a8c8e07aba341c1a5e0c3643ff02b5d0ad886390bd9058d302f05346007227780b12605e0f740ffe092b81f651c8f00120a6884ed027701c357ece385e1c8c3fd042c3014d17fc4849903b683ffd1eec0fa703f001d041f7407aa1fb1226980f848ade029a2ff9c0f0cbfed453d23338c1f02219156e8ba6118da28594f6c14d109da2fcb0cb2215d0d0cc3ffd15be0fba03b683e9c0e8207aa176e81f090a68853547ffa1d490a2a220d5f64a2a7c14f4605e0a6a874207ab01f501eec076d07d381f800e820fba03d50fc007eb03f6244d30fead174c152743772353c0d7415f21fdb01d4964f6851578af3fad46670535451309a4412f60a5e0266213a509b215260a688a7a7e390534429aa1f097ecc3f6703c3213b45f962fb104432746c783835ec065321955191c0c970323019940cd40672034f019e81a8e099f1fc781d49093afd5e0a68853542d7230dd08d03f5c42a201518093815f2435c21ae50d748d7646bba1a940d4c0d4f0354835580d5a0d8e037c038180ddc06c603800134832428bce02f30313d16fe85ed02fb22d3c18febf50460f014303cc413814f6c14d5151e05151fafbf57829a2c46509dc3bda134c3f5c450b2333829a2fd6509dafc724ea21e1a310e3ffe0a6a8752428a8c0990adcd812091026fe7cdc3a1a0b5a8fff5f9982db90aa03f3a152a210011ffebf220c940279c7e18bf31020101080156caf75421c949887ff03ebd7054f9b43a8414d1186c8fff5f0ca14b008723248188d2e5f02f509c7829a216b5186c8fff552a213915cbe0bd605b7231190c000550051f027d9170c2ada7e4014d26f5a221a0a522a1c552a212e1302c1f801ffebe3d03e122b7857429d1b17e583299191c0646064f810017e10040c5302bf0a952a2b97c4bd43ffd0aa2648a1174042142c4816b51ffe8ab742ad217308f6414d1125c0499053f0fa951ffebef0056f83a590ebc07c1073381c54669e8f7a03cebe6e82d6a30d91ffe8ade18a48fb8917de0721073f83b5c0f5007d203a82f9b9976c14d524ae0752428a8fb6066c407e103a10391c0fa8fb2e0b5c8c3742de02dec0c4c0c4e038e81cf07cd6601e7d583ecb470baa084386ccd3d667af8f20b0c2edd029a23ffd7d7007525106a2a7c0ab48cf6433e2bf2d191c064a0276819506486712243a40ab745d30facc4636221a0a6884ec0276813b80fc2076e07ddbea88200a209c0e54a9c51caf0f7603c32a71477b41ff80fbc07a503db03e780fb43e9444fb053543ff03a7d093a334f47bfa15b9f38416344b0e99b92871053447ffa2b7c49b407fe1f3f0f7f856f3e709862a744d0c8c86494326232380c94064d034d034fc0d22bf7a191c0646065d016290d1c3ffd15bc07fe1f38210b850443efe0a688c364c41214a8116c05414248228f881b489f5780214d2205205354279016b9186ebe3c45bd02edc177c0bbf073b01d981e8c07b403e601f701efcaed4429a22e987caa8a7f053d03eed6600c3165ffe0fbb5d283bf6829a216b5186c8fff42212cf116d8e0439052b81391138cb66545eb017380a1a0c4645b7215050aa005e20eb0327d84d330f98200216b57aaa84a0025081288128c072603ac81d700ec0076503b5010101d76bde61f14a549d4f3cf6ca0a68905a46a7836bc0df43e1f4276813b80ea8a4e81d4d3c1c03b6af8447c2a075444e3211c10a688538052b973187ffa93a07bee843a1d4d053447ffa12600872088746532329d0ca886554647019200c940c97066f81a78195c06610351019f00cf4151c029a2f7dc0ea889c645373df59274073d8753414d1186c89c744e3254c00bd00bd6029b024390be88c4642f08317d5fc60bfb114d0534429aa30d91ffe884f03b6af6c820b49c9806a781ac40d8a0d9606d78373c0df43d8903aa213b47b488498021c8cd580884951c06532329d0caa8c8e03240325c19be066e0351019e8138e89c642f402f580a5005360537017d1188c8549426b054c00bc20ea6462fa291817f61d5a08e285f10a93ad8150dd886ee43528353c0d743da644930dab84834db0c6c72d8760a68905a4e4c0353c0d6206c50364036581b5e0dcf037d0f6240ea884d21ec0229ec14dc0a1f04e321d5919be8c8e06530db1c08848ea64437bcd48238a21ec73dc09065c1221224122c33c351ac228e8238214d10a6a8c365eb3a14a00a6c0538052b814b00a92847c465d232fd191c064d06530339c0d4036c7062323a99148c075645fd89f68238211c50a6889c6466fa19c1191c0648033c832ec1a7c1813023e25470091c0541448321471c12411c1186cbc57447b828b8145e0518028c81cb80f32079a03d103d3808e80476030f01e717a26884f0215010b03a2690064647a32590c988c8e03240325c0c9a0cf603380345c1a1e069103d5214d12ab23d274276813b814fc0a7f053d021f8400c3bde0b5a8fff5e8fad81508b2058817e0a7cbc2acc3ffd7a320ef7527403b7d0874792e0b5a8fff4272217a816dc85506ef50534570f2150014f60a7e1e7ba2e980f5484714a93ad8150dd886ee46efa16202a8c9a5e03528353c1aac079e435a81ae80d542fef5105011883984237e130e105a46a781ae80d8a06c806d781ba80df40dff1e50a1ea91ffebcb0076fa93a009a40ef75e68a3238194c065606638339c19ec21064437810e079a80f0f5d9d211495ff28bff02eb1a15829aa12c0148c26ea0a6a85ad461ba3ffd19be0d1e0272227192ab205e802f5012d40be88b6e45e701540189e8ab6433e233e90c940c97032a01a70420c84380803212e01e3e85300c5683c3d17fcc3ee1ffe843a108323299194e86544647019200c940d1e0337019f02ab21a6f455f8ab683d52f25c1dbea4e8077baf2610bc205f442f43c5b9e4b3c5b9be20fff82d6a3ffd1dee85ea1e350f209191c0d1e05b7255640aa00fff456ba2ad90b3c0cf742d5219200b2c06810acd0471429aa3ffd194c0656033681a00420c9a6f021c03b7d15ae859e02d5216580acc8a9f022901e7976740b360787a2419148ce79e0b5a8ffe07ffa341d0d088c8e0324033d80d00068d068f82db92ab2055017fc9b2d8272215b10ce2864d0d0d05ad461b2f02d16cc05dc05dd02eec0bbc0621039d01ed40f7c8fba5e23a744d6286323e0a68bc2745d3017c4396c15275b02a1bb50ddc858803530353c156e8dce0703033d919f4afcb46470325c09da0a7f053d0341c0d380782430ca2b5944b2215646070167863fc14d120b48d4f06d78f0680f0484ed1e0e013910a70311f110d0cdf5b010670829a214d549d00eee42770f0390a38051d02a4a1e310a6205325df31b894d37ab550c09c14d16c08b7001cf28efc50a94073103d801ee40f58bbf51dfb229f814fe0a6f053d01620618a99f913edac420aaccbffd9b04744d0c98864d0348ba518200211c1766a8816022281118111c088f023c81cf8100e080e07332eefc08e2853544c3841691a9e06ba0362836580da80daf03728373c0dd406fa06ff8381c120cbbc74270093a073dc85311607288290d4886a5035a8eb890b5414d11ffe8e565dbba13b4191c3b56465330fa8238a14d10a6a8c3747ffa1578109e085e082d272601a9e09064358835f80d8a0d96036a036bc0dca0dcf037501bd00df40dff07038e7b81cac84ed1dab2269876ee8c8e03440ee100a9285881dc72311c168e0a4f42d521675115e08df59e1a1ad50d4a06a403603440861ba313d69b6b45a42cf017a00b00856d434621928342c11c50a6a8c3747ffa2998092a0c4f42d5216680b2c0734454f82c58577414d10a6a8c36461ba19d41a2c0d1e034f0ed990a500a66052f8313d0e5a86280286872e0282c16b50b5c858802c0216050b3c0c0e060b8182869b68c7f4396a2db90bda08c602e01ec7829a214d5186e87295cf3a29180a4c051c02a101cb1189e8a1f05a38162076748c8e0332819a819be0d1604cf81605181c0c170305031fd12f405e8138f0cc70673813e913ee8bfe095d04004238211c50a6a85ad461ba3ffd75e48a96054b83d781ede0405040783d5d20b4baf85bad0353c109e06ba0362836581b5e0dcf037501be81bfe090642470e7b875fe84390e83211f1200cb9e745230149819768cbf464701e21189e8648032681a84168e06840350016a90ad8859602f41cc3829a2ebe8088484981aff181386532ebdc653cdd69d79c32380c900d0703409d0b97e59abe8238230d975b08592059381f400f78bae602c402b5d1a0ea7140d091d134647a19200d08b986186e8fff42af0231c168c046e42d5218d0149e88af0b3b3a0f17ff8ea9c0f8015591d62aeb4049d0df5208e2884f082d272601a9e09064362836581b5e0dcf037d39ee8238211c50a68877e57fd2213c08541d13432321925191c064a0e4c032980cf20680034d0197819fc0d3f04832604c1574048e0c41011f12aea850d03c922319b20c16b5186cba5542700e9750bf005f902fd02fd816be0471429aa30dd1ffe8987082d2353c0d6206ba06bf036bc0dd40dff04832123867882fcb1af60e9bc420c8ca64653a32380c900d1603448e9e514cc04950627a16a90b34059607c7a2a7c162c15da1ffe887b02c4015690b028aff42a8811640b3c39e95f650470429a214d51ffe8438021c810e808f88779465d2573173ce8a460647029dc14f6078e46639a158238acd81109e042a0ebd26209091c1c98120d3a5303c23a529d230cd812ab2042a0e89a1919191e8649464b232380c90064a064bb6d382d6a30d90bf00bf60238a14d10a6a8fff482d293a01a9e0779435d01b141b2c0daf06e781be8087409064247014c473dcac0e4427888290a3835ec035221a940d6a21064a422e8850bc20a1f0dc8878e823823299194e94844647019200bc20cba033086e440be89813023e21e3917bc09f75a6da121580b414d109da04ee053f829e86f3e39fe4e89a19190c92864c4647019280c9a069a069f81a457efcc3152ab28d1e4348232380c940ca6032f011c108e28fff482d2353c0d740906424721ae8238a7eed118e049210b82156824b220fc43d414d56bee152608e288fa04838e1c108008470429a214d50b5a8fff42ec01758174e38ec1cce22058088a088e039881cf8100e0b6e482d2e0911a3c8d1f43482353c109e220a4218032380c90064a06af035ec1b5e06a446530331c19ce0670066b815250d4a052803608e6a871e607295c18a10e808ac04550443a1cd10e588a77053d9977829a2269849d004ae04cf8395909da088644e3229dc14f604b5027d0a140396410010a6a85ad461bae6110a940a9607af0dd6820b4b82446a78213c1b5e0dcf037501525730a8c7e02d522cd85f961c490f5b335d6a770534429aa16b5186c8fff42af021ec728085f805fb030fc0f7207c0482d2e0911a9e084f1105210c01abc0d7b036281b200daa0daf06e781ba81bfe06a442a4a1a940d6a3955043b8e3cc0ef2afcb1af60e51c6a76aef905a701e39091a8a1f028e811284fbc11c50a688c37527401e1109a404ed17e58e51c6a768c4f4533a1695179cd58e186e8fff463f016a9166c0f8f454f9c498200a14d10b5a85ae45b7234791a3e86904348a32380c90064a03268329819ec06a1034201a600cbc0d3f03260744c71fab91642a6815380f6007ac57100bffd31b684ed0537829e810de0efb4d8da353c0dc227db585d02c583d7414d171fe84ed053f029fc14ec3900061ba416949d00d4f03bf21b140d900dff0c6da134810de09be45e70313d0c6c745a49d03bfe5ffeae610f79053547ffae3bc20b48d4f06d78152571e62fff587d0774829a213b409dc37e61dbd053443d80e3703b9411c50a68853542d6a14700a4a048c052382938711238db42a501ec00f72077245b7213b97ffc10010b5a8c3747ffae309152c0a9707aba1dc520b4843a06a781ba80df40dff02d52313d0b3c0c7b02fa21784159e868046470341c56bc14d10b5a8c36482d2353c0dd405aa42cf0e2a90bf205fa061f81de509dc0588057fa34591a2e8c8e032403298191e0cbb0e89afab82d6a2db91a3c8d1f4348a32380c90064d034001a100d30064c0e89830dd1ffe86ea037d037fc0b548c4f5be9216780c6c0c7b02fa21784711aae75421d0774829a21ff85ffe84ed276f04004238214d1186c8c37440b01114111c0479039881cf80e589559482d2287c1a3c869046a7832380c940dff0673834fc189ea6d813ef04004238211c50a6a85ae461ba3ffd0abc3825440b01114088c088f039881cf870a8854202928123009120a4e1c2ca213dbfc441691a9e06ea02d5216798c4414d5186eb82602a4a41697048843006a78213c44148d5e06bd81b541b9e06ea1b5d01a910d5086a5035481ad41b3c06ce0237242087062a4e81ad901cb16d6c0734459b016a918fc37d50b4b0fff42af021ec0e528877021d01235166c0734508322c58cfcc559c6d7cdc05bf2c11c50a6a85ae461ba3ffd0abc105a4e4c0353c0d6206c50364036580daa0daf06e781ba80de80dee037d037fc0a92b7701c00016a96a768b370245018f811be85f446b7a2f3d0d5205c806c3900e861ba31f8189e85a54e3b075e46ac2affc6ab136c3446fa1a940d6c8d6e46b7a1bf80d4c0d4f03548313d1bce06ea037d0361c0b548c7b1bbe05f4857d2259829a2de7420b48d4f036281b201b5e06ea06ff8df300f780f5703e00df5149d036060efd046554f505345be70fff829a214d51ffe85250773213b97fec14d51ffeb7ac47af01f406f86852503ba210e90c7414d50a92b7ad1bd8a30dd49d004d21083221bc137c8bce0627a31f80b548b3607c32b9852768bfe61ffe8774421d0841962ee329a080085ad5bd322a586eb42fcb156d2ffa429a213b409dc0a7f053d0c3150ef2a4e80f09084f02150100108e2853542d6a16b9186e8fff42af041691a9e0daf037501bd00df40dff1baaa2a581ebc377b42928123009120a4e02d52237d189e8d6f463d81aa40be88d87170c8bcf9bbc816202acc33d90cf88c8e0325032e80cc4066a066f81951b8d411c54a2604d215168dd99122e048802d52cf0d5462a9ea08e28c3744df226e9179c0c4f463f016a9091433c3446fa8969b81c14d109da04ee077d2a7b43b8c11c10a6885354e89a1919191e8649464b21931191c064803250325c0c9a0ca6067b01a680cb00cc6033801a101a2e065e066b834fc1a1e06911b9081ef008f898131b92015250a50372e4276813b80efca9ed1dcd372607732267c4a26077e44e32727d096a72961ffe843a2acd053542928db1c773414d55cc218131b638dc690a4a07796557053542a4a14a008e08534423e2604c393eb6c7035aa35bd133e06a5035481a900dd80d870f2704039099c84b51b818685076f4a8b40962a96a0a94d91608028471429a214d50b5c8ba602f88d92111f409071b5e8db350a94054d02a701cc40f6007b903d62d96508b236e117fd213b80ee4b0bd029281eb90a92b0ba4a7f8dae829a210a83a26b68343232323d0c928c964537832380c90064a064b8bffc19ec069a032c0345c1a7e0d0f6557152743762377d0d4a0d5617f3b6c3829a23ffd09dc043a08850471429aa1ad40dac08df4244854982940dabd0e62daba08ac0455039a21cb117fe0fff458b0bfe5153e0cf74a230aef9b55b6ad9b548c379b2d21165b4b430dd0a9405da0e5b0549d0dd886ed4377237790d4a06a606a781aa40d6a06e8035a01b701b8c0dce06df0c9f9ad74d98c6d0605345981a16b5186c85f803dc8da140a68b627468b2d87d191c0a7f02c401a6830d414d114f4d87e109e1d1343232323d0c92864c4647019200c94064d034d0345c0cbc0d3f03488604c6ce287b96c4f05344a8e07d800f58152757ef21bb1143e06a503c521ad408aa237e5f78ae3909c90470461b21648164c31884e89a323d0c900d176c5136054200a16b91ffe854a02a6815380f6007b903d62d92c0f5c8b16054f8cc013d8c115861749c3a08dd364242a501cc40f6007b9198287ac9b1cb6208238a23790d6a86a5035c02419091c188208850471429aa72d80bb415275b02a1bb50ddc86a606a7837ec1c0c06ba048322d1c14cc08c63b4b05880b0105ad461b217e40bf43605422c816202c0cd831b0ec30d9187ebfea08e28bb60a93a1bb10ddc8dde43528353c0d5206b2035a81b580db40dbf035d037fc6bdcd36e08e2b608048328b6835d411c5124cd81609dabfea3882549e0e8207ba6bf10c8e0324032981976beae200c8cbb4647019200d0006843a170fa76bdb0a66061ba35780d8a06c806ff81348189e8bce32430dbe6bcd07e06bcb0ce7433a232380c900cba0653b4769a758906829a216b96b5e84ed02770d6cd0be205da05db03dd816fe86ec4376a1bb91bbc8ddf435281a981a9e06a906ab01ac80d6a06d6036d036fc0d6006ca06e7037ec1c0c0dff06df01aa8431a0535461ba72d8384c8786477b2896442ac9ae402a4a311c0c22052508322d3ac63fc3dd9ad8c115536cc1e1953da3bda6b461f0a08e28535461ba16a96a76848a059b031e80a600ae60c9321768238a14d56a0035075ac42d4050dd886ed46efa1a940d4c0d56035a81b580dd00dce035503dd86b1c05494244b0008238ad62c600216aa186e8c7e0e5b05a58238a14d5186eb53c47bb041691a9e06b1035d01b140d900d96036a836bc1b9e06f406f701be81bfe354f0627a1695149c1c7602a4ad5610d4886a5035a81b046ac2884f188ca9494179c2a7a4269011946a7a26fa0b5c88de48072133908ca2a7a4e492273c0b9017d20b5ca20a0ebc87938099caa7a5a2a0130028bc17d208e2853542d7230dd1ffe855e0623831f818f6054942fa212240a4a0bcf588ca1720109e1d2e201d048808dd0f766a710c374375037fce1dc11c50a6a8c3747ffad27c20b4878646a7836bc0dd406fa06ff816a90b2c048a059b82cd809180c4f43e4a15250a60063e054f814a00f3085f442f08d441109e1d134ebd2cf0d191e8649425a819200c940670066bafbc87ffac4655f6209a602b4acfb04c0a9813025c2a548238a24190d748d4f03770d16d1eec549e08e2848e047d0d3650be20f760a93a1768396c06ed4377271050d4c0d4f049382318124c0dfb07030184418fed36e08e28535461ba2d38168c0b47024a8249c15ce0c4f42a4a11b942f806320292064f822c41ba820fe16aa5ffe349b435281ab40d6a0d8e036b01ba069400f76082d2353c0d620d7e0362837fc09a433c41a54016a908e28534429aa1e19623289a61a5aa2318124c079842a4a14a467d80a460c098a9fc78f414d5186e8fff42af021ec3686217c043d021d8092c8542053304ffc4df411c50a6a8c3745a381254189e85494293311987bb03ffd49d00ef657f031198238a14d50d480d5f035c01af80d8006c4036481bb00dea0dfa037f01c0868d884e002988d1d512f6097e1a41a249c68e60f763f770c375a3f2311c38d28d4f68b70c374627a2f7818fe8f761105079393af218463026ae8668e433e047bb220a8238a125009d084d144d303dd9410c11c50b5c8c3742690d14d168e049504938313d68b68d4f1a2d22f7d68a80b76110507294e1343dd882d414d5186e8daf037d0152518ce17d2688216ba0a6a85ae461bad06d68463428082d2353c0dca06ea037a01be80b54b4404ca82299818cc05f442e80bdf8200a16b9186e8fff42af021ec20fe8c4702cead0ac10f40415424b222b8118c08df44c32bfe016de05ed05e785f48200a11880848125a0802853542d7221ec0822d07a0a6a85ae443d8217c4414887a05bb053f04c3414d510f633c544d30cf105f9633e0442f8882910f40efb57d88bf8c0f5cb40742cd01498179c05aa4a10192e8238214d10b5a8c36461ba3ffd189e9950031b01259118c079142948cfb03026047c44432a95108720ca6425c812e066ac0c8e05b72311936c6c92219748cbb465f232380c900c970653019c00cd8044144cf8484d302c100508e28535461ba3ffd0abc04ce59e1a1b091b0c8d8743530353c0d5206e406d781ba81ade05aa446f21188124c0549431a01675115c0f76082b3119421533988e9704ce8200a16b90ffc093e04a381290094a0e4e075b03adc1d740762076303b381d9e0769476b820780820075e48148ce593a26842a03232323d0c928c964326232380c90064a064b8193419ec069a032c0345c1a7e0d0f03488ce5c3b746208ebd45565955c14d10a6ab3624276013b409dc0a7f053d01d551d4e876e59be214c4670c114b45d330c58238a1b051b0c86a506a781b240dfc0daf099c88cd0dd4c11c566da114b4360a1b091b0c86a503530353c0d700d8f0d8da4191120c891621a90535443d817c417cc1c384292826ed1b1c86a506af81b24b2ecbffc0edc95595ff5085e02ec2ffa857d05a5834d234dd191c064a065d01950e9241a790d408c8e032683298197e74920d74bf5a0a6a87fe07ffa2b7c667a3323476301ec40f9c0f9f47d3014557cdc14d113bc085e17ff857005ff4ccde0ffc0eb7079b81e900f4c87a9664f0534442f050905f960ab758e28c4615742853a028703299194e8c8e0324019180cc8c4d20a6a8515029aa13c97d3414d50b5c87fe1976a16f816fc0bef073f03b581e9e07b803e883edc1f7c87c1428a813c80fc2b30545d3055656008905a468fa17a01a9e0648037501a1029382d5e0a68b30017fd229fc14f4c31608541d1343232323d0c928c964326232380c90064a064b8193419ec069a032c0345c1a7e0d0f0348b2ab83ff0c1e8625431275972224f80eb80768596c0535829aa1ff865bc8e4e03988cb6073d414d50ffc32d542a503ae80f6c85150279072d9946c1ff8630a2fa0193da10a83a2686464647a1925192c864c4647019200c940c970326833d80d340658068b834fc1a1e0691195401f780f4a0f9e03ed03dfd65563efe08e286ec4377271050d4a0d4f035a81ba00d7408df45aba45302d6414d10b5ab29a1fff053442d6a3ffd653c879a03d801ed40f7207ac594d0f76829aa145424ae0afa651b151c02c40bf790ab2850d02a802a7c16dc8572030502bfd0b028b3f08c30471461ba2ed80bb41527483c81bb50ddc9c4145aba1a981a9e092706e704ee918fc1696171e8a3e095b0534591a213b009da0a7e053f829e85c3c324019370c65464d230c50f85053543ff01ed40fb4b23b0f0530c519288c01844fa847142d723dd80bb40bb6083c82dfd16ae85ac43772353c0d740dff192a82419166c1f26186e8b470627a16683e4c10011ffe8cf6433e232380c940646032a0c90d0e246d287ffc2cf80b008aff4306046187ffa8419087257a20a6a87fe03dc81f790f08851505db017684462907906a781ae97eac30d9645a8c3f03100bf2c156e85880fc1322803ce01ef05f9615460f850c365910a18840c442fcb055ba16207dd410010b5a8c3647ffac654635e07aa17ff8bf2c156eb1c515d0a3299194e8655464701920192e0646064f832e819be0672033a819e01a0e0d27034f032b80cc20664033a01a880cf40ab642a802a7c0aa20b6e420628c4c188cb1d118fa210e58f8411c108f895e8572f95648238214d1186c847218e50ace90a4208a658ea0c7705bb005414a42018a4095c09f644f3a183408c00976141d31d60210a15f808c00b9f42f5052e825d025d8297414d10a7c04f818bf05ad47ffab765157e05ce056ba2bec210c30d91ffe8abe02cc0bae8623414d1093018134ae9832e919768c8e0324032980ca006840200216b51ffe8ab642a80154416dc840c4220a87850ac06b6208e28534429aa1ff85ff4879a03d2ab8790a800a7b028a813c85f208bb602ed01bb93882907906a78162043c80b5742d621ae80f3c89275ff70470429aa30d90ffc0592059301ec01f3c851517c823e9d3882845902c405519269a16020a6889de042f0c5d51f2e07d003de23e9d0a688511171c0c5e06222c45e199e8c8e0683ae61829a216b5186cb16942fc017e40c4007c043f0214443aa8311d5743316403ce01ef80f84b0030a69053458aea1e885c3c8540053d8c4383d5414d15ffe2fcb0a120c504099484c958a5885c844b884980c09a574c1974908806470331c625cc4be0b5a8c3645dd02eec623e08864c09a32ed0c9006840ad90534453d814e80a22050e15d0a3299194e8c8e0324019180cc80fba07ffac4bd625c89a6021d2eb997d38400820023ffd080413cc2bdb053543ff0b8407db414d50ffc312242a503ae9814414d50a2a15f061f10ca646471d61832a219281a6e05880c3130f91ded2b3644b905344264a1329110c854002c43107868f2323819ec551a61fc04c9426521620156eb1074a1c8cf682d6a2add19f48c97034e018690c3285c605cf0b6e8334a193419f6551a0b10186a0874841a5f503ffe0a68853543ff0c2690e62075c03cd01ec00f6a0f6e43dc813c85c368d4f06b70361861a02fff07bb2bfe9109e1d13446fa40390c8c86494647019280d340d3f0a8e0bf79143e050d03c4a1e4508aa09fb17ea065205abc14d109da04ee053f829bc14ec0a7a077da1dc91eecb0b80aa3233d919f48c8e064b834780d3c069c5fbd0fff454f82c593d8c2cd808ac15ea109e1d13446f2237d201c84ce43232323d0c92864c422c81128129c04b0025a825ec191c06480325019340f128791467381a680cec0d3f0348813f1141c8c265faf307c029aa1ff81ffeb02603ef01da00f4a0f9e03ed0c1f8611284f003bc210e83af42ffa5fcd0471461ba41691a9e06ba0375037fc16ae85ac4d1b21254d1bc14d10ffcc0c60ffc30261cf50ba61816840a42be030731836a1cc581b414d10ffc076607db2b85509dac09260d2b03643cd01ed583443dd981b414d10a6a87fe05d38c0d90eb807b007b721ee40f58b0244aaca13c809da0a7e053f829bc14ec0a7a068f2347d0d2086914647019200c94064d0653033d80d420684034c019781a7e064c0e898841908e08fff421c811f1091c27db4e8b22c580c6c149e43d7217a0283c40320a6887fe181301da0604884ec02768416944ac3c1e0a6a87fe02a503ae80f6807b6428a814d509e468f20ffc300d08148c0640fbc0e7a03d283e780fb42fff0aaca27d829aab84024aec03a08e08471429a21238124e047c4237228fca8d457c0d1e41cc40f3407b003da81ee45ffe15591eed0fff454fa2628c37105a828886550acbc12284414237e0d229d203a37043a5f531d290d6b0b36120d2fcb2a8d2faa1fff0401435aa35bd0d4a06a903520361c082a84b1201d040143762377d0d4a0d56035a81aa84414be8e0d54882a0ffc0fff57d4077887ffa2a7cd68c3ffd087475ea2ab20588030ca18690b5a8c364304018293eecaf1030cc1ba81bfe890e08e286e8437521a941a9e06b806b702419118c237a08e08fff467b219f1191c064a065d019503026141f27630fff42c4015650b028a9f0ae50fff421d10cb87ffa5691087004392b8515c00264a8980096c227c080106804340a32380c900cba06538604c44342c58ad2c16217c6410e97c148984206441ad0dacaf941b5f141511bf0535428a8e96829aa57c10a2a3a1e0a6a85151c1d05354add21d310dd086ea4279012740d4a0d4f082d21bb0a93c14d509e405150a939a3c873301ef00f3807145f0f05865f0b1d230b96a10687ffa2b7c33f2841a08e08534461b23ffd5dbe8a2e029d029dc0a780536051f8148015bebdbe194e8654432401928195c0cb65877088746532329d0ca88c8e0324019280c8c0c9f065d019880cfc0d07068f01a781a8c0c9e034081a380cf806945eb307ca5c152f1f03de030d9188c8e660200211c10b5a8fff57a201c5008f8855a42a88154008188b6e455ba2e580b980b975e4305ad47ffabcd90aa2055005b721c5008008470423e210312ac885ad42e72c398200211c10b5a8ffe07ffa1c5008f89432455d016650aea0acf45e30135416dc8419113801031156c8b9602e6031d9123e10860800847042d6a30d91ffe8741178a210d011ec0c46575d2311971c0b98408e08c36423e231190b420490578182add0ab485ad43ff03ffd0aa005d945cb149e8200216b51ffe88be0a4f210310bd205510d6ea69e45b74100508e28535461ba3ffd0abc087b024e8b7e820b48c4f46a7835780d740d7b06e781ba8120c8b37022a816a9091a85a5443ba1070083478ce1ffe8adf5dab053447ffa126430268752465d28835153e605a0e82bb4e396e17d20800847042d6a30d91ffeaeb94433810d008f408f6108323299194e8c8e03240341c1a3c069e033707174135e8c4645e302db90e2885e90ad9053447d381ea83a3607c24a120ba69420c9d3f06532329d0ca886554647019200c940c97065d0337c0d3c06610332019b80d0206a2033e019e830262e6f45370644d72c414d1186c9d4f0443a6dd9307c0ca64653a1955191c0648064b832e80cd40d07034f035180cc206640337019e809a01c5d026b226bd188c85e91733214f814dc2e7a42622e31973823ffd0aa22270059f0c768238230d91ffe85910593856896f62dd98200216b55c4a040c56eb02db90bd42e5f09cb05e80be90534461b2b984188c85e95c310470572d0c368200216b5097405cc0d6e840c82c902c9c56bc100108e0853442d6a30d91ffeae4b02062b8950a720a5702960b8b423e411c10a6885ad461b23ffd0aa22dd605b7217a835ba85cc0272a50ac0a72052c023e231192a60784e0bd425ea194c86544647019281a3c067c0ae01a7f8c8a8644d2b8014275ba70c464a9802f1c56748c5f42b4a13610b8ab1360b5a8fff56ec02db95bde4f320f3407b030270470447b9b0b82e60b6e8238a1ba8d1741720807415b5567a063a0a83053542d7216f01e0c89df300f04f2300f0fff45e3012a426c414d10a24a8ca0a6887fe07ff03ffd0fac0fae43ec01c680e72076407b30b615142c0a6e16d8a10e96db41bf91bfe86a506a781b041a9c220a08072133912cc096754eb05ad47ffa2f19138c16b5186c9b7e0deb21340172c1c5d04d7a1359188c895e44f7811c11ffe856c42b6a15840b42090e08f91d561fff04ba02f504e587ffa2f18095813620800847047ffa2b7c110e983e06532329d191c064803230327c1974066a0657019840cdc04d004d7a1359098804a8020622ad9153e0ac70453024382ac811f21ffc0fff43eca2b7c5b0e5cc20a6a8ffe03bb213c45b2c0ffe03c0aaec90a688ffe0a93a1f650dd88ddf428681448143e06a506ab01e550e9a8f17436081aa812f604b0110504cc962103ffd15be1d1b0443232990ca88c8e0325019a819be067c04cf8aa4c0ab88ffe02c407d987ff03ffd5b029d1c3a3704004238214d10b5a8c3647ffab1055892843a16872b54d0b980b6e45e302e180b84087f46532329d191c0648065d019880cca069e06a3019b8582284d84270813880a780a3f0290011f1188cad55456f0168429dc0490463b22818084025ea3a3caa36276c19b65a521d1e02382221929dc0ca64653a1955191c0648064b832e819be067e034f032b80cc20664033701a040d44067a169682ae85a722d3708f90534451fac5c829a216b51ffe8a570a15a1505138c8b96026a052745b7411c144f62c7b0a15847c8238214d10a721d1e0443253b8194c8ca7432aa32380c900c97065d0337c0cfc069e0657019840cc8066e034081a880cf42c7b023e250ad590eb2360a688ffe16258b2b959d88a3f167da21fd194c8ca74647019200c8c0d07034f019b80d021d1e16630f7b843fa14d1186c8ca64653a1955191c0648064b81a780cdc067a02a0a13840a58b13208008470429a216b5186c8fff4a7f22b78110c95d306532329d0caa8c8e03240325c1974066203328341c0d3c0d46033701a040cf4047c452b8b3180a828520062322f580b420490463b21080140c0b9e12f50534461b23ffd0a782cc045e3acaf8200230d91ffe84d8565a86ee109741017559e81060589c311a0b5a8c3647ffa2e380ad28c56159e8c468238214d11ffe8adf044323299194e8655464701920192e0cba066f819f80d3c0cae0330819900cdc0681034701a880cf42c7b023e2295c285689c6564382ae8591a0541426a1545861b23ffd18dc0c4645e383158909414d10b5a8c3647ffa2f580bd40c4645b722f1c0a400550162705418200214d1186c8fff451f8b17158ce153002a0a24390a580c4645e3813610ad2995b062fa20b8153e04f9114d053442d6a30d91ffe85390272a31b80bd40c4645b722f1ce51414d115742c51429c830d91ffe84e5463703119178e059824250534461b255587ffc31582b4c13e44af4717462343ff827003dee0a6a8ffe03bb213c458840fff456fac0385d32bb2829aa3ff81ffe878144ef8747161d4229c234cb0d9601c16b5173c05a018ed05ad461b23ffd174c2c05421d0221d194c8ca7432aa32380c900c97065d019a81a0e069e06a3019b80cf404d00e2e8311958221bb845cb02e5c1ffc2c18559e8f7b8238214d129fcac130e960541861b218e82b6c16b50b820b86135d05355118a353c0d740daf15410549829a2182414ac14121ffc2bb20eed0ffe0d1c07d98200a14d10a6a8ffe07ffa24b8125e049902a0014e03026874d465d232ed0cbc8cbe465fa32380c90064a064b819340c9c0ca6067b01a680ce00676032481a400cd806a0028a8549d0fb286ec46efa756815be06a506ab01f110d6a06c1035508828578004cc425a8af0c0f2a955203c0a12f8082a88ae0236a237d08b20586050729f8430d43ff812f615520f0304004200a3ffd129c04b1020aa20fc0818988202a8810650ab8844a02c308df95a0228580a68853547ff0261c144c0514028a81f650f2a8f1743a6a126456fc2ba007bda57d87ffc11c10a688ca64653a19510caa8c8e032401928192e0cba033a81a780cc20cb6033d05470570e845c0234a225c08f8852a02a0a27b8503c14d1186c8fff551daa7f514ac0439044b8ace8623414d11ffc0fff55a303ded15bc1d1b0443232990ca88655464701928192e0cba0332819d40d3c0cb6069b819e82a382b5415b18a8ed0a540502464d0470429a216b5186c845c04bb011a516dc889705ff011f1185c852a030484fdc2a0c11c10a6885ad42e6012f108b808d64234a1850112e047c42950150513dc14160a688ffe07ffa14a409701d1c547b0ffe15990a7b43c0c30d918dc0c6f0adb053447ffa16600a42243a0a68892f024c029ecad8414d11ffc0fff47bda2b783a362b1c424c014e0302695d3065d232ed197c8c8e03240325c194c0cf60338019b02aa41f660a688c36444323299194e8654432aa32380c90064a064b832e80cc4066503350337c0d3c0661033701a041a4c067c033d0267c55982ae31553a11c10a688fff5572a14d814ae047c42cc0243955e609c742f506ee10bc472860b5a8fff5576015a50bc40b6e42e60ab68200216b51ffe8550041782db90974aa0e55261498156d04004238214d10b5a8c3647ffa10e428c2847c452b8a95109c8aa93025d0108017ac0ab64ddc21241188c85c102b50522c2b34100108e08534461b23ffd14dc2a5442722aa4c17ac05ea062326ee10bc42ab9421c85185554811f21a9e6ece08008470461b23ffd361e856942b5016600c58047c5555812410840050112f504b602620899836c62e3e188c852c05eb04e4821018dc8238214d1186c85e10315017d10a8286f8437ca295c0d4a06a6023e21b100d5c0d8f54b905ad47ffa15440aa02a834d380b6e87ffa3299194e8c8e0324019f80d020aba0567a10e4ab1c89b880bc11c50a6a849a54ed0a1754a704b202f304039275217d208e28c37424a831f8533c24dc483410050b5c8d4e03772a568200a14d50b5c8c37454701520190e064415168313d0dfc8dff43528353c0d820d4e037701339133c8b7f4260a39482690241cc90c10050b5c86a403760105509822dfe547c221a08e08fff444323299194e8655464701920192e0cba03350337c0d3c0681033d0351c08f8899f1506210e42a38a872219c329a54761461110f053446532195553fa8c8e064b814780d3c067a0a8e054182d72130012fe2a2316ff04b202f3026790d8286c2435281a980d880d8f026909bb8200a1bb11bbe86a506ab01b040d5461c20a688c3643ff03ff81ffe8529150621391138c8c6e0643218a818ac05ea025c06d8c2b4c14d1186c8fff4294813910a8289c645eb017a809700c464a3086d8c18bc062e0ad30470465321951191c064a0323032e8196c1017423e21134ca4c3ffd15be058d02170a19d2c3c14d10a6a8c3747ff03ffd538aa22f43228321c0c8807d507d781c640e340738039c83b1c0f4007a103d901f281f2c0c4f437f237fd0d4a0d4f036086ff43ca8874d4427812640a240adf02c68961d107e28674c70996f8200a11c51ffc29551410a111008900449047f023fc0900070407278397c0e640e6f039ca39dc1cfe040e040f823ec08fc053547ffa21ec15be297642a101498532e884f02170a37d0e4a8d4f0236a1ac40d900daf037d037fc0d6a9ccd0352810f0d05430dd10f6298c14ac2353c0d6206c506cb036bc0df40dff52fd0c37443d8a5ec52f8046e435aa35b90d4a0d4f06af81b100d9206fe06d7810f042e0313e52dc3ffe1ffe86fa46a7835b852dc11ba1ffea96946a7835b851bea95842372213c0b0c0b1f039aa1d09153e9ec60a6a8c3747ffa157810f60d5e0358836bc0df40dff043b015250a64043c0627a8a41179c6ee610f606ac0218a8df829aa3ff81ffe892e02a20151852828432038281c240e220e27038c01c690e42049d070721c5515bc042e505504004238211c50a6885ae461ba3ff810f628d744278a37d1a9e0d5e035881ae81afe06c806cb01be81bfe28e4038c81ce00e720ec703d001e840f6407ca07cb093fd50b206c1436121d350d4a06a6042b010a00dd806f20378010310c8c8c8f4324a3ded191c0648032501980198c065e147d82dfd341485ee0248810f10be8849e4c8ca2f38120e0c4f423e23078116e18dc429507958200a11c108e28c3747ff03ffd0abc087b0259017980be889bf45ef0243c10ec8c4f448321074091c05c9423e23018180e74f60a6a849d146c0a375085c1c961b0c06ee30eb1e5446a781ae82be4842e0e91042e0e99053547ff03ffd518a85900717839b80ec20f3e07af83e590f9a07d203ea212740e988adf14110f7a87ff0a3011cde0f3f145387ca829aa3ff81ffea8af428b01c401cbc075a079b01e851e8e07a8024e81d2115be0f565411079d87ff0a2a8514a8e4f14538ec787ff011100e70a8591448287f829aa3ff8512c8704072f81cc80e728e77073f812740e4a874247ffa2b7c5044399e1ffc28591441aa2400f4007b2511915f2435d2353c509e79521ffc0fff43ea83ebc0e32074d456f83ff9434c1628dfc43ff850fe071903d028778af921ae10d7486a506a781b040ddc283a3ca90ffe07ffa2b7c50868d4f06c301bb83ca8a83a0af901f541f5e07b203a6a3ded5044a15e1ffc0795530aa117011ac8659432e232380c9a0d1e034f01a742ab227e143dd0535424d22819421a353c1b0c06ee0f2a26ff4509ea0f20960452e08028471443d812440844043c4cb7a357d0962041a035283639416c3ffd0abc087b035d036ec37b895f20ae1283a0af9282b835c21ae50d4a06a603650a0c0099a9bbf425f01798c9c416b9096409972bab1bbf42f309bf87ff07d9829aa3ff80e34871c024e838390e2a8e4742c6a7708200a11c51ffea7cd4219010d4086c086e0240812080e0a070903888389c0e30071c039088a411a9e0d860366836980ddc1875442782b7d3ff41628182e190e045d823590cb28c8e068703458c6741c551c8e8534526d016200a6899f90443229fc14de0a7a13eda14d519ec8cfa46470325c1a3c069e034e055640c348619460709f841c3c897b052f06600ae0c16b5186c8609060b031190bf82dba08e08fff50f8258911a3e86904220219200c94043906630197808f888be31b90ffe07ffa9e7144628d4f06d781ba820d627a142c8038bc1cdc0761079f03d7c1f2c87cd03e90885137c28586058f815b80fa88f87454f89ec52f90744e0a6899f902ad233d919f48c8e064b832e81a3c069e034e0604c110c95590a8e029e8ead4944d4a3a25255105293dc6efc11c5186ea789428d028d8146e106b436b236b91b5e86a503530353c0d920d8f06c30795128a4192c32df053447ff03ffd4ea285900717839b80ec20f3e07af83e590f9a07d203a62126415be042e13b6a36191a9e06ea110a216181ef487d4429a2144833f296520a6885ad47ffa1f510a24058d12c3a20fc32de84b10266a25ec0f28845c046b219650cb8997f4647019340aa00d1e034f01a7416dc95590a8e0305830cc14d14a26884f128e89bdc47222737424c829f81d0c0e8f074b81c900e0c074903a801d383a361813465d2323819ec07524aac893d90b0c2ade4e040e97039209c081d0c0e8f038301d240ea0074e074729ca9482e1d4a0ea48401527b216184e208d4f06a701bb80de20e964cfc8900d107e0415521c212c408bc04cd425a8108528c4865046470192019ec0d1f2c490daf074b267e44e10106442470110148706d460a6a852602a4a14c43636886f31b70400429a216b54d9884a104a309bdc1d5e850c03b6a1635370c10050a6a85ae44bd82978229684b10259065bd08441a0a435281b580df0054944db8136409b8229042fa2353c0bdc50ce11769b5a0a688c364537829d80a0889f64304a6d7825804fe831b02fec623414d111ac8659465b232380c940675032a0281d14de221a0a68a64a437621bb50ddc8dde46efa1a940d4c0d4f0354835580dac06b0035a01b280da40dff036701aa84d2226ae1350a96490e1c8654428601928196c05892d9f04004238214d1102c0445022301ce80e7c072d4286011a50e82858d33730470461b2866c4d24859102c902c9c1ebc0f9703e8011d411dc07bc5103888247d3c99453454100508e2a2ab4d7229a24108c0492119d05894d070401443d88aad35c884660423043c829a299d84a6a04015339a20fc082a84b10266a12d412f621d6422e0798829a21448435a2670532ea323932f410010802a65e46470191808189b5c420b0195132de864a025f02118196c1b4211558235d089a3c3a194c6d72080084704323032e808189b5c432a21928196c08d6446ba22d8df4c100108e0853442d6a3ffd152c0a974c7104004238214d10b5a8fff5292a353c1a9c06cd0368036984c468a96054b81c480e60079907af01ee90a24058d02ad233d919ee8cfa464701920192e0cba0340832dc11ac88d7422c88aac0f2088b6023e210e51a0c98001ccc261b038a01ef00a68a61a428907c282c687c28d85898190f8487be03e021ed87ff01f541f5e0795422e023590cb2865c4647019341a3c069e034e855642a38186a4c041f0a1ffe886f021c230f83df01f012c3c14d1186ca5c412d4a18840c440e36039d03ee90a24058d10e9086b52e9c10010a688fff4443229d84bd8a5c531b70400423823ffd3104189b12ee232380c8c0cba0206211f10aa208960567a235d2a121a0608e08ffe07ffa19640d00068d046ba15a1090a166608008fff42ad2154437d023800206270180c8c878c4647066000cb216cf0f2d08b6377d05ad461b217e00bf20c3f0310038fc0e7c07e0429a214480b1a21df10e902359435a040047ffa15690aa2040c4df408e0011761c060797a66003c74100108028470429a296190a24058d0cfc866e411ac844612c90963d4336083f022e01055096204cd44bd83c9c438221d2156f0400423822198220411c1186ca19b12c3a1644164e047504772209912921f0929f810050a6885ad47ffa3e9c1c8c07aa03a0895680f30850c12ada20fc08b80415425881335377e84b502e0064a528c486504328a1949191c064803250325c194c0cf6068f81a1419dc0886508322db914de0a0e5138217340ac015b20b12955a0a6a897b052f08e4c8a5c100108e0853447ffa87483250055a42a8810310c8c8649464701928194c0659032f0221911ac8a7611570620808f888bb319b05861298894d81c8c074110cd83e9c37d0231b31b705344286028781e3c99800f310401429aa20fc082a84b1041b0133512f604f510d6a8df9148c13fa0df4245d42f7025f80be8914b45e701370eb6c14d5186e86c146c321a941a9e06c9037601bf80df494220a6a8c374f2a2353c1b2c06fa06ff893fd0d8286a50376091750bdc097e02fa22f3820c89d6d4627a14c50bec1005099c899e4c3aa12f809620ddf420aa355835543ff81ffe855e043d88e4449da074d5118a353d04fc916449d00e8611bda213d273c751d081c14d11d1e0e97039201c180e92075003a703a590ea4a37b520b8935114fc18134e8d832e9191c0cf634f904015256a1238498686ee46efa353c1aac1b1b4355021bc083418db420aa3299107e0c8e4733053452532353c1a9c06f11201a902c107e08864cb7a29fc096204cd425a825ec1d1c845e0210a327d191c0cf6034d243b924706208493024a646a7835380de2900e0a6a86c806d781be81bfe0e07122ea73640bdc097e112c817d1229684dc0a93040043772377d1a9e0d56111501aa80818a3e30aaca3f48200a14d5186e883f0cb7a12c4083404cd44bf091a50dd886ee43528353c0dac06e8037c037fc3636853102a4a29180a4c07464627a2f78168e05f442d52165848708ca64653a32380c90069e0351140b8238214d11ffea45d46a781bc4481608864220229fc0872241208f906c806d781be81bfe7bae08e28535461ba1b050d848d8651a001a940d4c0d4f112c81b240dd806fe03810363c1bce0daf037d08e410a929ccd0f75a1498341485ee0627a12500be8a18318ff242b121c016210f8411c11ffe883f0cb7a1101096204390266a11f1096a097b065da57ac7474123831b6886f0d8da353c1a9c06ee03788900d47aa883f068fa65bd0c9004b1032801335096a097b11c90421829a21434143e0e8e4cc00746865d21979191c064a067b01a680d208f56194c86544647019281a3c069e033e034dd1fac10014786188211f18556447e8040c432321925191c064a067b01a681a7e151c47ab0401423823ffd082c05510da3a1055156c84be067b233dd22968c8e03240253819740c9e397504004200a3ffd0d22864d032601031082c05510da3a1055398284be04a7114b82d6a16b91ffe9559055b22a780aa00b6e42e502dfd096405e60266a172512f60bf7074723058617410010a6885ad42d7230d91ffea39946470329819ec06a104432636d14fe0a76021c01031191e86494326219200c94064d0342034fc0d221559055b28785153c055002b2015940b420b6e46232172818be8b7f45fb812c80bcc172608008646068f010312ab26b760962105609646e9608bc3a3a15be3ffe0d740dcf3f430400465321951191c064a0323032d82bd81032116e63720f2499800f150534428f0225ce044636d116e5b160a68850c050f0f0e8f2a2353c0d7406c806cb036bc1b9e06ea037a01be81bfe0e070e6688da1468004ce44cf212f8096265be0a6a8c37512c86d650a9285260627a2f78168e05f4463fa13704306899e4ce106ec91898b6e825f043c86532329d0ca88c8e0324019281a0e0681033e08d24432c858902b622e5855bc16b51ffe85500567a6c3c0b8219f4458b855c82428ace8360a1b091b0c86a503530353c0dd806fe03810363c1b5e06fa39b3049438d305890dfc222e811ac8659465ba3238192e0d0e068b033e80d2a18d931ad04004238232990ca88c8e03250191819740cb6020626cbc23e432990ca88c8e03250191819740cb602c4a1a382f482cf82b6c2db90aa051be0800853447ff01031310486464647a3259091c092f064701920192e0ca6032c8339c19ec0cc606730221909d804ed0537829d814f407e107dd81f650edc22d842c303dd845daa2950f850f5603c321f500e840e47077b28b78455215270da8a353c0d9a0da6111e28ab846b416a02be486ba4c7ba353c0ddc549e1eec07c2429aa3d580f0c87d403a10391c1deca295115ba12742be48752435c21ae50d7486a503530353c0d8206d2036681bb82a4e18dc422c822d80f30897b0e14a1335096013d2455215270dae2353c0d9a0da6082d01d4931b88459045b01e61330004f438530471429aa1bb10ddc86a506a781af01b1c0701035d041913656890645e702938166e09e644dfa1235396818d60a6a8515051301d4945041e620a6a9bb0186f0471429aa30dd0d740d7b06ff88a0d42f6090645a706f74627c85ece34c22d8c6e411c50a6a893708471bfd83ff0fbf9137040c829a216b5186c8fff45eb02e58188c8b6e42f101480170c13620b5a8b97156d06464324a32380c940ca6032f0507c30266ed20a688a6e0263053e8865c2c382ae469b47ffc16b5099284ca44b7133a8d3f88868292859d835286b5829aa14c40a6485de1a9e0fff42af021ed1284100144963ffe0d740dbb0375037fc0ae2890e19ec867c4647019280c8c06540206210e1083411c50a6aa238186f07fe07ff053c4445e3eba0fc20fbb03ff088cc7dfc16b116ae9a364298814c880cc1d081c8e88b21a9c220a3ca9053547ff019143ecc884044461d4a0a688646464703298110c9b5c027707448200214d10a6a8ffe07ffa3d580fb287d4024e82be84206055a477b2154409dc513e08e28c3742ca016542d543ffd0ea498d707ff01f65163e1f26208c10060b1a19f943f70401441f8105515ae88370342a452d0c9404b504bd8194432523c9e43f21a84156f0fff467b233dd191c0648080321a0408700551159d0ab745d39c238a8e06198200a20fc082a883708a5a25ec0f24845c0cdc88d687ffa2a7c34bc15721ffe99ba156d0534465b219710c94064d032a01a74110c8a7f185f08d64210a1965191c327e08008fff467b219f119f48c8e03250325c0c8c0cba032a032dc11aca1c30c71840c8238286bc7ffc100108e08fff4aaca34790d2086914647019280c9a0659067b019780c9808d642ad215440818845a09d821068200a20fc11740415446b220dc0cb2914b4647012d4a314235911ae84004238222dc1174047c444b040c8238214d111ee0e8f424c9b0b8200211c10b5a8866071f853c9083432381974604e34f4841a08028471443d88618087884154249217c8200a1088108e237a0b5c8fff42af02dfd179e85d1026d13398e8c04018362836581b5e06fa42e10dcf42bb040142372237d108c233e1ffe843a3a77053545ef014c842ae85f449d285498200211c10ffc081602230223c11de0479039881ce81cf4873e0473215382d29c6987ffa2a7c161c0ab649a685818eac85358238a71a5124e169608028fff508a210e80e52a10345d3084b1109e15274e20a79510dd88ddf43a0a353c0d4a0d5602c401ae81b9e06ea035a81aa811be8e6650982323819ec0559454f81cd1385c88ae023104158683834581a5e1f6c3c330e66461ba549d388286ee43a0a353c0b100ab7467b232381a0e0d160697878650b02859e060b871a50e5a8c4704631064833a2192067bc843c1ccca0de10770840c394c2e981ccca0de1083219510c94067c055ba16203a0c14d108828a7e08810535482d2353c0d7406c806cb036bc1b9e06ea037d037fc36b2a0b50298871040a929eeb42f7025f80be884da09d30534461b213b808828ca64653a32380c90066a0683834581a5e069e0337013403cac786608008470429a21ff81ffc084f0216010a840e6205745d301560155e20a6422281118111e08ef023c01cc40e708e7a4f2a2353c0d7406c506cb036bc1b9e06ea037d037fc15f420b20fdda82d40e5284d10277078443c161d0608e285354fe11b59858f81d050e689559468f2347d191c064803440345c15de86120b03209d470f8744d0c98864d0348855643d5436ec0ae06f720800847043ff0823908680e4645d3855651a3e8648034201a6015ae856c459f05ec8238214d10a6a9d134ebd219250c9884ee053f029bc0c94064d0fb0219780d22047c4aac81238117e0f76077b21e6137fa8a5e06a7836bc365c419208028470429a214d50b5c87fe04a3812940e100e4e075b01da5301e90544ebd21b091b0c8649427701a981a9e064a0753a363c0cbc047c424706cb0832411c10a6885ad47ff03ffd3d2e1f49453f029fc14de0a7a100321618405a0719039c01e80202e86464647a1925192c864c4647019200c940c970326833d81a2e065e068781a440ab2847c42a802a7c167e0b6e42b902bfd0c141f661ffe8b1f10130809d0f54a0230f3d1eab40430fff439a21d05153e1a5e0ab3047042d6a3ffd3a2686464647a1925192c864c4647019200c940c970326833d81a2e065e068781a440ab2847c42a802a7c167e0b6e42b90682c3e4c1ff81ffc1ffc07d721c640e7007a007b307eed08b27d8208e087fe07ffa157810f60afa0fab87f7c0e3c0e7a03bc241613ec08649422c8192811bc865e035aa35b908f886a506a7812380d7006e606dd81ba80ae2703208e285354fd007f450e6207294f2a272603f768d4f06cb036bc0df40dff3f870471429aa7ecc3ca89c9806a7836581b5e06fa06ff87eed08b21f60470b272c50a62092702490152538d29ba9426d1a71846f271040d6a8d6f435281aa40d480d873c9d0470471301dc93a269f604324a11640c9408de432f01ad51adc847c43528353c091c06b8037301ba8dacc16b51ffe8bb60fc8238980e620f764e89a16200c8c864c46470193419ec069a03489f318200211c13ca8952746a781bb11bbc9c41435d01b201b5e0dcf037501be81bfe0e07035281aa408b206b5036d036fc1b7c0ae70fb907d8108680e164f7d2504cf81c100108e0888f03a0a16203be47dae3bdc16061ffe8cf6034d015650c348619454f82fdc182e07344eec993e82382744d191e8649432401928198c065e0c6e047c8238216b51ffe8e1f0397011d8200c9d1346470193119ec069a032681a44f99c11c10a6885ad47ffa79443d8c1f2e470f81cb808ec10064e89a32380c988ca6067b01a680c9a044243488150014f607aa42c4015650c328550276504004238214d10a6a8c3743ff03ffd3d068afa0f74075e90868071e470b279511a9e06ba0364036bc1b9e06ea037d037fc1c0e1efa4647032980d00069a02212150014f61f030e58a14c40a9285260627a2f78168e05f442d521784a374549d1c8c9c4142c4018653d568c170e172231838741ff81a0e0d2f02b622b5d167c05ec42e507bad0dd886ed435281a980d6a0dfb3b5d05ae4a93873345bfc100108e08471429aa16b9186e87fe02230223c1cf487294f010795139300d4f0364036581b5e06fa06ff872c5399a053102a4a1498189e8bde02fa21368375284e94249025f838822dfe0800847047ffa16183d341e83458f87aac3af4844502230223c0e828734454f8156519ec8cf74647019201a2c069e0344816052a380aef46139a5e8200211c1186c8fff421a01c59153e0559467b233dd191c0648068381a780d020ad74d879e55823823ff83d1c3ffe08e0853447ff03ffd134c04ee0f25a16183d088e1f039701e8108ec1006458f832380f3c8cf6054f85598f4003ff80e3207383af504004238230d91ffe8b1f0f34075e9088c088f03a0a1cd1153e0559467b233dd191c06480335034580d3c066e02680160538ba6f0208008470461b23ffd10ce0434072321c59153e05594eb5a33dd191c0648068381a780cdc0ad74e2e82cf8623435381b0c06ee3c9d0e26039881e68ebd410050b5c952730f70470429a216b5186c8fff4f17a14641c3e072e023b040193a268c8e0326232980d341d10432681109178c069102a0029ec3c642dba3af2267a0f548588030506198200211c10ffc0ffe057d077603af48446044781cc40e708e7a4f01041691a9e06c506cb0373c0df404d10f08878483a0c16b5186c87fe02b6a2c190c70683e178e15a60b10782e1a2c8d174647019203b168cd609a1053542c0a1601182e059e0396a71a514bc097b2673152743a0a1bb10ddc8dde42c401a941a9e06a9035a836fc0dd006ba06df02b9c3bd48c8e068b016050b008c1702cf01cb52c8016aa0a688fff4653033d80d34044242aca150014f60a9e054f818690c32873445fb8305c0af296400e5b04004238214d1186c87fe07ff0219c08680e26038ca1c791c8c85880ed2217682a4e86ec4376a1bb90d4a06a606a781ad40dd00dfb070301ae83b5c8d074342232380c900ca6033681a681a7c04424e2e8547014f60c4643040619829aa15b115ae85e802cf071a50b5485320b200184463fc30d91ffe905a46a78373c0dd406fa0ec5a32381a0e069e02b622b5d0bd0059e059f017d10b548c4642f08165838ba8568466f21934683411c539f69d1044a701784133c85f44360a361d17bc06a50354871a50d480d6f02d2a249ce13474fce89c100508e286c146c3a1a940d5206a406b78709911be88c70232140d829aa36bcd69c3ff81ffe866d067b01a000d1a1c5d02aca2b39162c16661a0e15b20a688c3642fe02ff8188c852228cb0b162a490bde029909d685fd0c46855b22afc2b6414d10a800a7b0c09a5d746174604d1974865e464701928194c06490e8984418e3b041691a9e06c806d781be81bfe0e0739b306464e94064983e22546078bc74c930268cba432f232380c940ca6032485220220c110928b88ca649d2148886c3a424046fc28fc18ec85a108f906a50d490c8e0325032980cbc1813088515594348a56890c9a064c3a270ffe07ffa2b787bdc3ffd2b4484392b9708de441b046e861b21ff83a063ffe0800842a0216040c829a232980cda0442453b89af8200216b51ffe8a96054b9c7a87ffa10e80ee2620a0bd80c4642b622b180ac40560062fa18542ad414d1194c066d0221229dc26b411c10a688535461b2110520500ca64653a32380c90069e06a3019b82a3804d64e2e826b90a380536051f831190bc20549423e217d114bc05a102f4042fc757c14d50b5c8c374e6682dfd0bdc05f445e70313d20c8853202d21cb5829aa30dd0bcc04b202fa22f78189e852602a4a273886a4502c2fa41158483411c11a3c86904647019280c9c065e020ca227c23e4182462344fe082d471d8a93c183863fc112817ee094e09f90471429aa6c6d20c88906448b02f380910054942fa2237d139e0d6f426721aa46c3c16600aa015a617fe186a08e288de446fa11640914049042cf05aa835c21ae90d4a0d4f03608603c82d414d50b5c8b7f42f70721d0be884d1426d026d80a92853136370535443d817b812fc04e94275213390a62043c46c3a11900d520d6f36870ace4567a16580bc2713e08e286ec43772710538bc86a506a78231c086006b5035d0241908a8237e08e28535461ba1ae80dd40dff02d52313d166e107f429889068e2a0401829a23ffd0a400bc7135f047047ffa40f4159c8b2f08f90ddf4e20a355808c806aa082b06ea037d016a90be8859e02f40ad6858b055a8200233d90cf88c8e0325019180ca86f8a0dd88ddf4352835580d6a06aa384d140f0b5506e0435306b68238a3ffd0abc087b048321ae10d4a06ad06c7021d826f411c5186e8906483221670da9c14d512f60a5e0a1104014da18411446f410011ffe9bd342eb055650d22864d03260103108706d3a08e28535461ba3ffd0abc1c0c447d014c40a92852602ce8313d168e2d5a08e28c3748322602c4834235d2a0013ea08e086464324a32380c940659032f0235d112e11f208028d4e06c301bb8208c61d6080084704df401101194c86544647019280c8c0cba065b0103111ac88d7445b8225823e410011ffe84380c4121031116e65c631c8103208e28c3742ca016545ab42938246c30dd0df40dff02fb22fb917bc54c60a6885ad4db80fff829a216b5186c8fff4d4702db90aa0055c467b233e9307c8c8e064b829fc0d3c069c030d218650bf80608188d1bbb0b5d08d6421c04fe832cc36180ddc6c46139c17d20b5a8ffe03ea83ebc5b746208443c36ec0df405700bed06c806cb036bc1bfe1ba942a1014c8c3ec14d5186e89d64d6f05498200a14d50b5c8d8603770416816fe987542f7025f8099a84b10cb7a1088341486a5036b01be00a9284dc0be90535461ba36bc0df40dff02a4a17d10a4864e60a6885ad461b23ffd0bb805de0777213b8087409af4a818886829a23ffd09dc043a05e30221d194c9b68194f053442d6a3ffd1f7407e0077b213b8087415a20443a2db9194c8ca745e3032380c90066a033701340d37c10010b5a8fff43230347808188aa716dd1b51088108bb0a0d0c8e0d010471461ba241936369064448b8311c0b4a16aa10de188242471b1b82d6a2db91a3c8c8e342d05e202cc056989f385698707065bd0e8c84be3685085f11bd05354258062b50a6205354cb7a12f8099a86c246c321a981a9e0d8f06d781be820c88bce029306c4c86042258234c14982a4c16642b341498860411c50a6a886f0c412123820c8890645e701498166e09bf4246a25380960044a027d0f1e829aa1b201b5e06fa083222f380a4c09be42fa227382a4c2dfd12fc1336186c8fff4567a18b4567411c10a688535461b21ff81ffc05160517014600e220e5f03ac83ad80f32079a079f01e810f440f4603d2a3d381e9e0474023b01878187c06450d1483a3d093a1a6c42b701e7134fa84ed04ef029fc14f41ad00f550535461ba25ec14bc054944eba1498c9cc3ffd0870055102202419855b415b115f605ce08430664033a1a1582a4a14c483242c382ad41ff81ffe9aa84d5ea5565174e0d1e468fa32380c900ca6067b01a100d30044042f6015b10ac005880ab51546467b233e9191c0c97064f819941a0e0d0e068b034bc0d3805880d2f018650ae4060a060b8684d12ee0afe084305ad47ff03ffd0b1019f90d4206a382c488cf6467ba33e9191c0648064b840190d02068e034e010e00aa20619430d269780c1405990ce40b6e820023ffd1a3c869146470193419ec064c02ae21544206410011ffe95594348a1934d13c3ffd34da56da34f61eaa0b105892110c858833f305ad47ff03ffd170c05c1020ca15a50aea166617bc17d20974271a1ffe843a135f0551156d1257029a23ffd0f549a5342c302c7c0f3c8adf054f8605d14fe0a7a02ad216b519ec8cfa46470325c1a3c069c0aac818690c3285fe27650535428a811c50a6885354d1ea13b409dc0ef7476fa68f12a4e85da05db01bb920f20d4f02d622d5d0d741a36429894008d1d868d0238c3ffd174c0adf0c1f1546863f1019883fa2d1c9dd4416920a28d4f0375016b134562d5e0b588b57481aa1254168e41fe34481e720bc8159a0c98040c421c044087ffa2b780b12687616ae85ac45a301688a0f414d133661a18453d19328c98855a8d0707aa832419f486530440825709f6827689c682d6a1ff80ada8aff42e685ec8cdc82359340a235e0c142bfe0b5c86c9037602dfd0bdc646a338e84f60200267fc114e882f33df06564657232380c900d1e067b9624865321951191c064a068f162587ff03ffd0d02068e02cc8ace829a216b533c0855a45af02e9c19ee8cfa4c1f21920192e0a7f034c81a700c04186a0800853442d6a3ff81ffe843804178156919ec8cf7467d260f9191c0648064b829fc1a3c0681034701a7016dc955902cc81869170e15a61e1e844d0cbb2323819ec67020d4a1b0608741792080096244348a19340c9808ba0819056015af0659465ba3238192e0d1e067d1624829a214d532c684ec0276813b814f40ef7476fa66910a280f0f43d5265e12a00544a1ffe99944af921ae91a9e06ee0a9382a7c0f54997f0cc5054481e3e8f0f44bd812c0a3bc662c1e3e99800787a227811ae8cb7464b833e8c944637cb67c100132fe08d6446ba1170089c040c4c510193132e8157232e614d60cb28cb746470325c1a3c0cfa0aac855c844f02ffc4fbc22e880341931279c556612f60a5e315b06464a1b08d68200a21ec082a86a4435521a941aac0d5703608377c086261d632be8886432a219280cf864a2302e8fff42a881540c1843ffd0b3005694487215440aa0089712bd0fff421c010e42b96570a08e28535461ba1ae00dfc090645330c4f845b04698238a6508120c86b8486f21a94a35411c5092a10c9495013a78200a3ffd0abc0af64a94057985ef0c4f8200a21ec1aae0d8e0218a1068a35c605d1ffe855102a8182d83570363cc90c1005097c190f09d1045c08430fff458b98d78200a2c1d0b08884e0aad05892ef7040147ffa157810f609be44dda107043b425f84ebc1005098409d7421285d2829a214401ffe843a0a2e25688ae041088267414d11ffe8ade0c76229d814f41905445b822e8c4dc11c10a688a6f053b029e811ac8659432d232380c900cba03310198431b8615e0d7086ba46bba1a941a9e0d56037c01bb80e0005f64c748bee8c350573030d8612e0b5c8c3745ef017b828bc313e1ffe843831b70a460a9304b104bd84cd865ba325c19f46366167e12421ffe8ade08810fff456f82a7c2ad416b50ffc055a455ba17080bb285b005cb815c82c0c14d50b5a87fe07ffa3efd0fc20f7603f001e191dec879844bd82978144c18ad078f2225c11ae8659432d232380c9006720330819d00d3209e70487227dd09f4859802e30601829aa291809600549436b236bd0d4a0d4f0376036182a4e133619ec8cfa46470325c200c8cb7022708d78200211c1311c040c442b0113811ae8659432d232380c900cba033098578238219190c928c8e0325019800cbc615e15bc1f0a194e97a2432401984be04100108e08fff421c010e48094313d179c26fa099c899e44bf012f816fe84b4082b05ae42672267912fc04b216ff04154258899e86a781be82fb4100130ac3ffe08e0853447ffa10e0089c088746532329d0ca88c8e03240192819740661065b011a911ae88b7029d05f0023e410e408980887465321951191c064a0323032d8081888ba08d50470429a211f1116e0b3f0443232992f448c8e05370198824843ffd15be60f6303619f20a688fff4c0a01d4909321817454f815440aa0074103b683ee80fc060b61d7c07c507c782219080085ad465321951191c064a0323034381a2c0d1e033e010310ae40b6e445d01605172e2ade0c945176302e98134c0b0cba8bbd08868647033d82ad410b83a9411c12b3214d2178c095e09ad040142d72251c09481332188e0b372de105ad4a850c368200216b9186e8fff45bd02dec176e0bbe05df817800c4c0c4e071b81c741cec073c03b303d180f6807cc03ee016e00b7406240312841c520f206f8437ca1be91bec86a503530353c0d5206a406b381ae00d9206cc036881b981bf40d8f06cf81b900df80d6e036c057c82d8885860b7285eb12f82978403e323eed15be042a021602a7c081886464326232380c9a0cf60348855642acc5ef0b29c3ffd08720b2f0226090e820022c7c1f7687c64215010b0081886464324a1931191c064a032681a681a7e06912ebf0534429aa3ffd2e40178242a105b382f2a0e9e424c97878200211c1194c86544647019280c8c0cba065b011f111ac88d7422d17858238214d11ffe8b1f07dda1f1915be0a9f0b9825688125e04980aac8540823e43eed15be5cc2089c10320a688b1f2efb0534429aa15252ede8a7b2ef10e9e42890fbb8443a19510c94581a0a68853547ffa3eed143e0adf03c6a5cc1148c5c861ffe975c074f22c7c1f7687c6456f82a7c0ab48cf6467d23238192e0d1e034f01a702ab2151c2a49141319750471429a214d51ffe8468024c85cf40f8c974b04832291c0a4a078d4777a2278087416a011af047047ffa12381efc8ade0443232990ca88c8e0325032e8196c047c422608d7823823ffd0b1c0fbb460f82b7c2d940f2e4b95212382e6084390ae6047c8ad10221d2ab206544325019f055bc100508e2853544832291c09e8050a4284a1098467410e8777c14d109da04ee053f029bc14f40f064777a5be81d3c97100274a12d412f60f2e4a880fbb8238a14d51ffe8542029885b38137c89bb44832245c09600b5643c6a3df90b4a8ade02c7011011f7687c6432a250dca89411c50a6a8b1e058f85bbd0a84053104df22419122e05a516ad0471429aa3ffd0abc054944eb21494120c859d024a0b56829a214d5142c0a8602a285ae02d9c16d74276813b81e0c8eef4274a26584ddc14d52d688534429aa12642da00a261e5d16a0045d88d687ffa21bc087409be1ddf0fff47bf22b7811760886499188d6829aa16b116ae859602cf059601e5c969d450b02a180a8a16b64217040a474f414d52d6605151d3d0471429a23ffd0932167d0238a14d11ffe8906448b82cd8137c07c64777a13b8087416a0045d82c3c46b432d90c94065410ff0471429a23ffd2cb81670074f212640a181681048324f0d120e09170246014a0137c0eef4277010e82ca404704443a3299191c0cba0331011f1116c124208e2853447ffa1254092809d607bf23c1915bc08bb0276822190ca8864a065b023590b143eee0802847147ffa15782cc888fa04938167508dc88de44570217c20ac100508e2890642450237d08dc8846208b043c09d504714427810b8229c3a7a0a6895f50783213b42ca23eee085c3a7a15bc3dfa08e285354b1e03a79144e1645424a8249c2bf885494237227e827a411c5120c848a0237211942d2c11c511bc88df44631013829a212640a2415f70217058140f1a8471429aa3ffd2c46849502a4a3df9148c0ade02c503bbd110c843a032a256880c94067c0aac8ab78200a11c51ffe890644838245c09180b360245026f80f8c86040777a16300a00843a04b301055107e0f7e420023ffd15bc08874ae9819510818864a0553019f02ad411c51ffe84f6027a057f0120c8b3603e322a7ca85c11c5092a092705a30307c2854289829ac2b78443414d514bc097b09d304714aeb0535829aa3a1d093a4e8e2b9e16b608b4235a0c900650023004218238214d10b5a87fe064f832e80cc40d070697811f1125e0b3f045f012410ada84214296817382f6424d8addc2dfd0bdc275e08e0853443232571c324c2db912be096f0991144d19750470429a234790d208c8e0325032980cbc141408f915c02b7f04f40a1312db0b5b05344ad8224bc2b6c221a0938241a08e28c3742ca016542d4c3ffd0ca8943d4325015400cf82ada08e085ad47ffa504408f884c9465d24fb5191c096f067b13cd854f855c82d6a4b6cacbc11c10a688d1e4348232380c940ca6032f0221d125e049808f905344ac9a24bc0930562a110e8ca64653a32380c90067e068f01a041574562208e0946408f905ad4443a5170194c8ca7432a232380c90064a0323019f80cc80d2e033401329211413d74a2282d784afc16b5186c8fff4a8e054c0159c856842a802ab816dc8619430d2303c18ae311a1a9e416a0a68892f088508be08430470429a232e80cc4066a066f834bc08f8892f052b953e82d6a2e9c0bac2dba0a8295300296052c82b4410010b5a8fff4220a10e00874040c44cf8271909740b6e42eb13cc82c40ab7861b23ff81ffe92124567a3178153e166608008c3643ff03ffd0874146144cf8271909c884ba021002f5d0c721242179c313e08e08534461b23ffd0b3004860623214b02a0c20f82aac16b9176c05da16ff05ad461b218690c3285fe05fd02db9181e311a0a689478186d044a121d06481a6d053447ffa10e40a3c0b2f0228090e829a21264a36c22ec182e08d645072504832cc1630a25c2eec55d4192032d410010c9206900206253f499244c4c653c1571276a32ea21a0196a0d4c1b821ffc3dee211816b614be08c6092d053442d6a3ffd14dc053a0263026382936139628a62dba0a6a87fe03228fbf8443a3299194e86544647019200c940cba066f819f81a0e0d1e034f019b80d0206680238216b5186c8fff4a678531d0b220b2702b422f1816dc8b9604b70263d134e271e0a6885ad461b21770177405de0272214d84d7c11c10a6885ad461b23ffd296c896e0a58a2db9145c0536029002f180b840c464567a52ac55d416b5131e8b8602ea8b6e85e38c4682d6a3ffd12dc04c505b722f1826c411c10a6885ad47ffa2f5809ca896e026282db9178c04d8451f811f10b4215b60b842b3e0b3c15b609b085ea05e30b6e829a216b5186c8fff44e3213910b9c0bd605b7231190b8405c102b4a315818bc150614ae271a080088570214840c852b84e48238214d1194c8ca74647019201974066a0337011f109a00a3f135f0641282d0471429aa2a3c126c049c08a5a241920d81b06178c2b3e0b2c15a20b18089e11af04b2137f0c37437401be00b588c6617dd052d0a830cba464713e8864f8421820023ffd0870513e0bca2dfe0ca8221a1ffe843a0443a19510c9406680265212a4095050f62872329a08028837020d09ba820621919191c0ca6110d0bff044f0235d0af0865a432406898200230d90ffc0fff421c0106012ae04a827bd05ad465324fd816dc8c8e1a3d08ba11ad064a196d0c8e0cb305344288098f83770b7f87ffa3299194e8c8e0324019f80d02503a0a688a57088d141f888c0ca6829a21438129e263e0cd09411432501950a0fc1a98374c505029a411c5186e8b3602cd02419189e8d7746ab070083210c4684570415849788868647069a864706758667a4ed89ff42cdc627c2ae85674105508a8241a0a688c36461ba178418cc0c4f431b031190c840bfb051f0c5f880c106486330c4f8238214d108f8849827cd0c8e0323040c86a786fa851f0c468200232990ca88c8e0325019180cd0040c44b784c987ffa32e920468c8e021c03298220c1920340c11c11ffe8ccf4334232380c940cba032a13b18567a2b390c5a17920a6a8ffe03eaa12743a7416b51ffe8b6e455d01710171c2b3e0a6a89df02788ede8326869185b72154055b416b51ffe8ab6455ba15400b100fba03b68b6e8238a14d50df08df6435281aa40d7006d806eb134b8238a1ae8275e241a0bd815b6191c32ea191c33da19ec8c8e1a0f060a16dd0887421c847c8238a14d51b5e06ea02a4a12302d641be91a9e361a254a90d117dd04da09a30c8e0c8d040142d721ff81ffc041404a381290094a04a6038401c281c9c0728075b03adc1d740762076301d911d9c0ecf03b4a3b5c0ed8081e0208016e416ee130f0743a4ca0085c05354998013c89bfc4d307ffc11c50a6a8c374994a167826be10de09b50313d0dfc8dfe435281a980dac06f8037b015250bec90ec048324ce05efc11c50a6a8c3745a3831ec120c85f64876037d90a9286a90db10c3747ffa2e980edc8adf02c684c650d4a06d1037f0313d0c78050903ac222ec182e0ab742c124c4067b42b789a4415250b58848c120d040042d6a2219194c86544647019280c8c0d1e033401329099284b604b7108184ab8b6e85ef04e98238a30dd168e04940627a13a11bfc86a60d9505354543830dd26528c7e0627a4c6837f44c5c5abc30dd188e1257098b9322825404ca88548cb682d622cdc08e2931705aba4ac0120c86b843528355c0d824c4a0dd48d4f03560361898941920337421ec08621332191c345a0a688535461ba3ffd0abc087b056f84959188e062809732241c149c0b3702d621ba50dd486a606a781ab81af40d8f06c3043501d4e88770277010e8091a8456075fa2a7c09e40470429a2452d174c04cc442781db9162c45ca08e28c37496c8495c22380b5742d624ac018cc090648368bee82ea82ebc5b7411c50a6a8ba6094c24b410d4a06b80483213c8958414d1186c8c3747ffa1ac80d6a0d9e0374016b10c68063102cd027f81d7e8eae422c02a7c11be884f03b72287c162c0bff02ae233d919f48c8e064b81a780d380c464320861a8238a1250092a12a00952a1aa41b2e0def06fb013a017be17d60a6a8c37436c0375821a415260a6a8c374633831980a9285ac436ca35586ebc11c50a6a8c3747ffa157816ae86e84374a1ba91bac8dd7435281a981a9e06a906ab01ae00d9206d106db81b780dc406f506fd035981b3e0db60370035b81bec06d904832155424ae126742a10249814be05310237218400aac0bdf02c2817d515ce0c660318015e4867c14d5186e8549431a014900c64125902372142008b085794573a18400aac161608e28492212d04f20a6b0471429aa3ffd0abc087b08aa22e98233291f0090482d5d0dd086e943752375d0d4a06a606a7835581abe06b8035f01b240dbc0dfa037f01c080d5c0d8f06cf8369c1b6c06e0037e036180db20906443b0155414cc04f2029a24861118e08c6057381d610998884f023601db90c2210a0428681620182e0af7455ba2fdc19f48618464b869c843d812592194087b0274887a825c09c687ffa1105194c8ca74647019200cfc0681055d05688238a30dd1ffe855e02cf031f8168e063c048321ae10d7286a5035301ad41b8e06e8035a01b480b5890be02848167511bc875842ba115e8238a14d511f404f223d7055016dd047147ffa1578235486e84374a1ba91bac8dd7435281a981a9e06a906ab0359c0da20db7036f01b880d5c0d7a06c78367c1b6c06e006f381bf01adc0df6036c81554236211c508542245c0910046e42ab10b98238a14d5186e8fff42af0150809180a4702448149408dc8bcf02faa31dc0c0a05560284815f0119e8ae6160f0471429aa30dd18fc10be02a4a1224237411c50a6a8c3745aba16b118fc048a0246015250dac8daf43528353c1ace06d106b7042f8237411c108e28534429aa30dd1ffe8c4f437f237f90e0086a50353035580d6a0d8e06e381ba00da40d7705aba16b10b3c1169448382cd809140917024603afd11be8a9f0427813c81374076e4753a2c5809dc043a02ae233d90cf88c8e0325032e80ca8047c449788878238a3ffd0abc090642cea249c092a05740284023790eb0884f03b72305c0b100ab7467b232381a1c0d1602b90aff861ba4524189e86fe435281b048a5c237911be892720270535427904cd829aa4491120e113a46eb2375d0d520d5606fb01b6409e40535461ba17d921d843c208e28535461ba2d5d0b58859e063f031ec0914048c0896015250bec90d10db1053547ffa13b013be04f103aaa3a9d0874443208e28535488e02d5d168e11174483213c486f414d509e443be194c84e546470cdf8238a30dd1ffe855e05a3831ec120c86b84352837980df043c608e08534461ba3ffd18f6075e456f043e408dc88df422c8213c08828ca64647032e80cc4047c4497908f87ffa15780d6c8d6e43530353c1bce06fa05e78be7831f054983752353c1b0c133608e2853547ffa15780918052502d621ba51bac86a603548379c1bec0bcf17dd0c37435c235dd0d4a0d56037401be00e000b57481505f6829aa13c4860418d02d641aa46fb4192033a427f822c432380cd40cdf04cf89c685ef087a8238a14d5186e8b47024a8313d0a9286fe435286d685e709bb83048c76861ba31f80b44063c028488cf829aa30dd1ffe855e043d813f8091a8605043ba15f009e20ae602a4a14c018f40b07119f064a0ca90535461ba3ffd0abc054944dd018f8179e17d60a6a8c374627a181018fe89ff02f9017c00a9284de149f0535461ba13a00a928bdf063385f583548d6f852b849084832353c35d41750175c2dba099484c94200216b5095409560206225bc5b74283c27ac2db912ae10320a6a8c3746d7837fc0a928634189f05ae4374237590d4a06a90376037d816fe85ae461ba2ef8177e17d60df086a50d710471429aa30dd0a340a360a9306544325067c8238a14d5186e86ba06d7837fc120c8c4f4292814c82a4c10051a9c4126080087fe03b401ed820641001127c0eba0819104e481aa353c6a7410050a6a84f2081aa353c1adc0d8608222217c08601056080288df446f24039099c841e02130415861b23ffd15bc0ace4567a2b5d0c5a05a1188d0471461ba1ae80dd406fa06ff8241916ae85ac42fb22cdc18f6313e0a2a14d61ffe8cba46470329815be110608008cba432f232380c940ccf0324813290992893f08190c4f459b8906820023ff81d8e07b20819048a120d047c4206219790c9419260a6a8515133d05354322817d90b588df643548dd68200211c10c8c0cba020621e641ebc11f2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15791 19886 == pos 7 ||| neg 8 ||| pos 35 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 7 ||| neg 8 ||| pos 35 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15791 19886 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 19 (by decide)), (sz.holeEC 20 (by decide))⟩, ⟨(sz.scStep1C 7 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 2 (by decide)), (sz.scPropC 11 2 (by decide))⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 17 4 (by decide))⟩, ⟨(sz.scPropC 18 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 7 ||| neg 8 ||| pos 35 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 ||| pos 124)) (b7 : f 7 = false) (b8 : f 8 = true) (b35 : f 35 = false) (b36 : f 36 = true) (b43 : f 43 = true) (b84 : f 84 = true) (b100 : f 100 = false) (b103 : f 103 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [14, 17, 70, 73, 87, 169, 200, 206, 248] := by
    by_contra hno
    have : (pos 7 ||| neg 8 ||| pos 35 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 70/2=35 by decide, show 70%2=0 by decide] at ek; simp [b35] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b35 : CertH5.Sinz.extAssign p w 35 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (35 : Nat) = CertH5.slot 34 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (34, true, false) (by decide)).mp ⟨i, (coord (q i) 34 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b35 b36 b43 b84 b100 b103 b124
