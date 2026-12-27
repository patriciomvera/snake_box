import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 4496334851))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134926016521)))) (.fork (.fork (leaf 92919001325703) (leaf 92919001325701)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (.fork (leaf 120294539230241169366663302) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 26939175854089) (leaf 44532435656719)) (.fork (leaf 18143082815497) (.fork (leaf 26939175837705) (leaf 44532435656713)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (leaf 47830836371463))) (.fork (.fork (leaf 47832447049751) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 88253503491431971867082756)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 31338833174565)) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104984289445) (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 130303739125901) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 35737416572945) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 65424633159703) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (leaf 105015642742935))) (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453874649108426571926) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (leaf 12953559217))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 127008023109831) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 57729259986953) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 59929625501773) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364644900102929432590)))))) (.fork (.fork (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 131406606491851) (leaf 131405532684431)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (leaf 44535523155985)) (.fork (leaf 44535388905489) (.fork (leaf 132506252353743) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 51132995624981) (.fork (leaf 51133264076821) (leaf 102762974726248130400632900))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))) (.fork (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)) (.fork (leaf 1761367) (.fork (leaf 65426915254343) (leaf 65426781003847))))) (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 135804116164807) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (.fork (leaf 66526426865737) (leaf 123709622509721)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (.fork (leaf 15772475619) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520101) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 128108608643239) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 132507192107241)))))) (.fork (.fork (.fork (.fork (leaf 132507192107217) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (leaf 8523849851))) (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607261) (.fork (leaf 68727732019293) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4276485) (leaf 4210951)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4358455)))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4211067)) (.fork (leaf 4243835) (leaf 4292987))) (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4424077) (leaf 4440461)))))) (.fork (.fork (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (leaf 4424101))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (leaf 4407763))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (leaf 4489709))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (leaf 4555259))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (leaf 1990667))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (leaf 1990803))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 11543207980) (leaf 11543273516))) (.fork (.fork (leaf 13087637548) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 116560312827956) (leaf 12080341044)))) (.fork (.fork (leaf 123157382692916) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 16308928564) (leaf 12214296630))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 131953610063926))) (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (.fork (leaf 16644989048) (leaf 38656098346)) (.fork (leaf 38790381618) (.fork (leaf 38924746820) (leaf 39193231434))))) (.fork (.fork (.fork (leaf 39327498320) (leaf 39730249820)) (.fork (leaf 40133034092) (.fork (leaf 40401535092) (leaf 5538369)))) (.fork (.fork (leaf 46176444995) (leaf 46981849669)) (.fork (leaf 5817021) (.fork (leaf 5898951) (leaf 48458424905)))))) (.fork (.fork (.fork (.fork (leaf 49129595467) (leaf 49263829579)) (.fork (leaf 6079197) (.fork (leaf 6095583) (leaf 6161127)))) (.fork (.fork (leaf 6177513) (leaf 6243057)) (.fork (leaf 51277341265) (.fork (leaf 6259443) (leaf 6324987))))) (.fork (.fork (.fork (leaf 6341373) (leaf 6406917)) (.fork (leaf 6423303) (.fork (leaf 53290852951) (leaf 6505233)))) (.fork (.fork (leaf 6587163) (leaf 6595163)) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2380814c914cc87fe07ff03ffd8e4607e003f081d000e820ebe075f83bd81dee07b007bf03dfc0fa207d207db81f700fb0c71f4507829d814de472f6399a15140a921cb5466b8dd51142e0e3f439121e791b1e0d9713d7a375c0e220dd602f291b5c0f14857a1a858705919bc8672466f833981a3e06a10354035386dcefa5614cc87fe239191caa183c29990ffc47232393a152409e20795609c377e87ffb1c8c8486b782396b07fe07ff03d5d8e103d7e14cc87fe07ff11c040fc00ebf077b83dfc1f6e07d8638981445bda414c98e184704429e8223c08940897388f0fff4667072d50af5163e14ccc6a44337013ba294c1ff88e020fb78dff0a66427a46a4853321ff80fc007e103d801f480fb809370299229990ffc0fff42bd0705919bc8675466f819d819ee0d6e237081e2913cc424344ef014f80f2ac6c723692589a35e414c914cc87fe04ef8dc7d860e84f103caa11008270d4964f5e895e02f28de048d7683460ffc1cb503f1229990a2437f14427881951b2c0db70bb23e618299229990ffc05e5235d912010a7c0a76235e01f89126ef9868c7a3ffe14cc8fff466702a3c396ab754471fa1c851b1e0d96037301b280af41c9a029921ff86ebe850a050b81e8d0f3c84bd04af09978299229991ffc4694234621ca01d6c866e2294a277813be053d029f014d414ec45fd8c570532453323ff80e8607da4337114a513bd18ea0a648a66432123ff81ffec660466702a3c396a866e0334833581f5c0faf03ec839dc0e78075a03bb03bb81eae07ac03dd03dd80f9a07ce032821c851b2c06ca0386872ac393415b403c9285484f5e09de0787a1e7110de0a1702bd0707dbafc14c98cb089de04ef919698c1b18f21ffc0e778caf452981570532453323ff81ffec63c07d703ebc0fb2075a03bb03bb81eae07ba07bb01f348156879242888277c0a7c0a760787ae13d0bca05f107db215e9bafc14c98a5289df029e814f80a6a0a7622fe82999126e462b2311239fc0e8a072e472fa40f62c1c1005103e041003af01d8c0eca8e9743a6a17c5064c29990b6c8642630c217200b92061a061b01f913f8907728c2a87804597bed29b5b22cbc1e5e8f1747df81ed00fac07c570cf0a66421701ca01cac0732039a81ce80e7c07430396a39790a221cab46cb01c085db0e71614ccc5f0424e0395c0e92076d076f83b9c0ef0077d0767a1d990a23121608008a6642dab1769152e054c02a681cd80ea8077007a703dbc0f7807c103c72ddf9877619a502888efb1109e0af67ae50a66629c9171c8b668514073301d440edc07a603d501eb80f64078c43c12144439568d9603810b9c5ce2c16d50c828fff45f302f9c0bea0e7e075b81d740ef207bd03ee866946efc85901df627059112c0cde4d7f056887ffb16980e98079603a68397c6efc859002bd115e9382c86754cdbc24c8533266948b2a8451039481d200ea00ea703ac01d700ec20e964288872ad1b2c2e6d038139c5a2c683c581d2e072e1bbf315e9382c99b86ebf0a66449b915808af441ed2074829990a2245831e8dc5808200a11c1081d151e7da40470457b0ddf908fa37358391059022bb115cd15eca0960c2c05961bc80f978200a29990a22059622b521038103c07441b8338939f4d8e6710d688cdf0350872458ac23bec5ce407729ce407b68e0b233790ce48675466f833980cec06be0361835b815ec282522a00100508e0c1eb20f68e67d103c043204330219c08fc08fe081ec541840f010c810cc0867023f023f8730ae24e0b6a864142c8114e9185c0c2f18ef162660350a6642cc039d80eb2077407ab01ee01f3e0fa703c821e190a221cab46cb01c085cdee71611be864143ff03ffd23f0450142cc82cd8166e0739073b03abc0eb20ee603ba03db80f700f9e07cf83e9c11cc047403220ddf90b203a86459781f550af43a85421482158200c8cdf035401ab01aec0acf4567312c4cddd12c10f4a08df4533216d50c8287fe07ffb12c10a280516051781cc41ccc0e9f03a881db00edc07a603d501eb40f5c07b103d9011c811ce0c8e049b8ddf90b20059502cb02cbc0f508f6742bd0ea15109e04290e0b2215c10ac10064338219d519be0671033b014440d4206be068b01a500d7a0d6e0b1301571154c0555173882df9181c430f4c37030f82b68870c4386a1b241b2c0dde0375112d012ee0f3f427310f683c6414c90a140c5e0c790c3e15ff05b54320a1ff889008b7605bb82f9817ce05f402fa817d80e7a0e7e075b81d740ef20f5e03de81f401f6e87dd053323ffd6efc859002bd0efb108521c16466f219c119be0671028881aa00d28056844378111831888788624081e4d39568d96038102bd9ce2c5194299416d50c8287fe2226216f00b7a06160617030bc0c30074203a201d800ec4077e03e101f780fc0c3bb046fa14c91ffe846a1bbf2ea41165e057a1d42a1f8d10ac1c16466f219c10ce48cdf03388339819fc06ac035f0357c0d040aff42c0a2cfc08b48478450b818f1156c0b17448b858982daa1ff888728a9702df01cd00e6c075403b801ef01efc87c121dd83ffd6efc857a1df62215c15ecf77e080085b543ff10c1d0938049e049f024fc0940072a072b83a3c0e92076d076f83b9c0ef00ef643be82dbc0b740af6029930eec87748a0f053b829bc0a648a6647ffa15886efc89371e8982cbc0b2a387843b8a15e80a140a1703f42edbd1dac8769442790c3d0bca15b445ef817b41c2e870c4386a1c391b1e06c906cb0365c0dcc0dd70378837b80df40714071781b841bbc06fc0380836dc0dd40dfe0378015400ac20fce61a310f71154c055c435121a8d0ce20ce60348019f409ac089e43b321100738a3b3e14ccc3d643060e7140a5804bd494b0ecf61e9022792af10c3614cc8877043f10f1c0ecc895e02908e32d869a89974281370a826b30dc01a3e869043492337c0ce206760352819f00d5405607c3305906efd0a6647ffa1588126e377e5e8982cbc0b2a387843b8a15e80fd0bb6f442781444861e85e50ada22f7c0bda0e17438621c350e1c8d8f0364836581b2e0dd706f701be80e280e2f0370837780df8070106db81ba81bfc06f002a8015841f9cc31621a310c6910ee43845ce2813440c1805764c4a09d7846fa11c10a648ecf4220021f886bc076661b8011e10900051e047fa13590b5a069042baa19c40aa406a20ab906804340a1a1119be0671033b0347c19ec0694034f0357c1ace06c41720826b909cc85fa03010613846fa2698869a8480023c21a010d088cdf033b01a741a7c06a1035601af80d88055c4ad4baf882382299911feb72842d6815002afa12561ffe8435043781d99738a04d203f2adce41fae876944f7018a00c4007e647eb21fb10ffa07ed43fe01fb91fee0fde43fd01fc10ff007f247f703f9d0fe807f543fb03f981fde87f103fca3f7c1fec0fcf42b2815900fd487e9460f82d7cc8d419056df837020ad4bb7282992190514fc044a04478dbf06e04edca316a186e8527053243ff01a4c0d7804e55ceb89ce82002237d0ffc429242170217810be04310394039580e640735039d01cf80e808743176c03ffd0af442e903a322cbc85be1c6b433e219c40d52145b0a270b1c8b594164885b442df0e35a19f10ce206a90a2d851382b685aca14cc884f049b8ba5d0a22db9a77d885324533216d50c82884f049b816580b2a05110c5a861b81cdec29342f282f7c0bda15b448420385d1b1e0714214ca337c0d6806c10ad490ab914ee089e433e219f50ce20ce6035481a8c1afe1aa502ae219250aaa0c5705bf230f863b414c90c828fff4ad8ae7581afc889e4338814d80d521aa502b422b3d0c9285fa02cf0315c0c268b66430101699419c14c919ee06be044f229f814eeefde315af666080088df43ff1090d08a2045204530229c08a8072903a401d401d4e075803ae03af90ec2377e42c80b9b41ffe857a0299229990c848fff42b10eb5d7a26084f049b82cbc0b2a075643b221444316a186e2126a2f7c0bda15b4470ba1c310e1a8d8f0364836580e220714037e037f80ac2424e5ce2818303234861342d301805195c241d4527014b01d3c850a062f0f2d02804f4443a646d1de58c33790ce48675466f833980cec06be0361835b9e8c414c90ffc0fff60a1108500e820ebf1bbf21640165e059603f121f290af4350b0b130dcc110ae1c16442b010a419bc867043392339d19be06710673019d00d100d1f035081aa01ade06be067b0357c0d1c0d4e03618355c0ab8b6e70268056a482988a176ebf41c220f5307ac1ffec1ed02bd0100508e0c0e920fca1034103c047e047f0397d15ae0af60d682e6c10aa41c165a858589819bc8cdf02c901a842ae4100508e08a66456b8ddf908200455022b011f008fa2eda049bbec583a281d8dbbf41cb20a0c29990b6c864247ffa15e883b685c802e481868186c074503b181f91126e05116ddb40e9056b8100508e08a665f65824dc0a220af620e50dad9103c047e047f0397d1d1c9acc367f0470423e8100508e08410022a8115808f8fb1614cc8fff42c802bd87ac2282520cc815e86a161fc4049b82cbc7a488f2f43b283a380f6807d603e281e00382c8429056b833790ce086724673ae19c19be06710673019d01e2e8d1f0354033d81abe068e06a701b0c1aaecd2a0a648fff42bd0d42c2c4c37304e0b2215808520cde4338219c919ce8cdf0338833980ce80688068f81a840d500d6f035f033d81abe068e06a701b0c1aae04d00ad48dd7d142e417442cb03e5d15af053614cc893702cb105b90ee4b6e7829b414302992705910ac0429066f219c10ce48ce7466f819c419cc067403440347c0d4206a806b781af819ec0d5f0347035380d860d570268056a46ebe8a0f02850285c829a41497379055c42daa19057c103ffe0f6c0f3643d0adb9c337431360f0b350b6e5b09bf8281074a6efd0a6643ff0131082680741075f824dc6d6c87fe02c8016587d54de7208028470607aa1038103c04320433811f811fc0e7f03a2823d8207a412142c802cbc0b2c0e8e5e408738a08a0e3211d1c884f02f8816d915ec186e0c5a8acad099c860902f1994587ffa15e86a161626205b02bd8316a39b044278705919bc8672466f833981a3e06a10354035380d8615a902992dd7d14de0a171f4a81cc10e5c895e1b9ca40396e40375e14ccc0eb43a5024dc6d6c85900597816580f00bc810ee540e82070a2bd9e0341d8c6efc85900597816580fc8bc811f2f40de07ffa15ea066429990ea40f4f0288824dc20ea8dee46f7a363c1b2c0e170ada0418d0b200596059781ea579021ed2080284704533302b908200455022b011f40a220937205ab02fd0b20fad2508886d646d7a363c1b2c0e17071f81c585db456e27d9214ca719087654427817c4165e046d576d283e9bbf2164015ecfaca0ffc0ffe07ffa3eb81f5e07d843ec81f681cee073c03ad03ad80eec0eee07ab81eb00f740f7603e681f38803c89bf2049100686f04e2e6109e05324533219091ffc0fff4235013100a220ad702bd0d42c10ac1c1642148febd19bc867043392164019be06710673033dc19fc0685068f834f80d4206a8035f0343c1a2c0694035e81a080d1c0d4e0361861300ac040534b130fda82b524022202323c3d2b688e174386a363c1b2c0dd706f701ba80e4204d2180d21428142e07a25dfe079c8299216d51ffe9ca15f0ca21bc088c18c444cf862f50a52046417ad2ef88299216d51ffc16260ad4900881e1e899f201aa111831888529177c2273d176c0977428530148299229990c828ffe0e2c2f8644a0ebf6d42400285c0f3888b704af01484471e099e4324a373d0cb2dc520a64b71f5283a1479f4ac3ff80f248ad7030640058299216d51ffea817429c829dc3098becf434021a0910de373b466f833981a2e0d1f035b0560d503e14e909938b7e829922999098805110e55a36581b6e071611068ffa0502eb8b9429c829dc3098becf434021a0d19be0674068f8347809a01a6842fd0184d0c24857802f2b3c087ff03ffd7f9285e502f883ed90af4350b02148705919bc867043392339d19be06710673019d01a3e06a8067b0357c0d1c0d4e03618355c09a015a9189b03c3d4d8add7e0a648ffe07ffa6694402606124787a17e810ac1c164437833790ce48cdf067301a201a3e06a803470353809a005600d34226b95ab00a37095b05325a858fce92c4c3f6a1fd3a29f814eedd7e0802853247ff0dfd9109e1c16466f219c10ce48cdf0338833981a3e06a1035401af81a1e0694035e81a080d1c0d4e0361856a47efe85920ada2dc5560348e17470f21428142e0d8f036681e890f3886d603660233d9e5c11c10a648ffe0dfd8fdb81e1e899f0ffd81e496ebeb21e02850285c6994b22703d129ba43ce4fdb1bafc5ad5283c14c914defa560a648a6642db23ff81ffe849602a1015104526220d5bfb290740db48db7442b070590f248d8f06cb033790ce486e603868337c19cc15b4067b8347c1a7c06a806a701b0c133c84ce42b00fcec1e1e886f1b8fa941d2d6a851e050b8a0ad0f3885d602590b96906d3bfd82db23ff871909acc07db2213c08521c16466f219c10ce48ce7466f819c419cc0674067b8347c0d500cf6068781a501abe06bd034101a381a9c06c306ab861300ac03f0c5106a1b691b6e8d8f06cb01b981c6e070d04cf213390c808c7f42ea817885cb43ff820c69bfb1b84036580c808c7f438981c580e423efd44df87f6809a031361e1f05b647ff01e497dd689a61f70a267c1b1c86c8590f0363c0d9206e6037282679099cbc0302f104c387ff03ffd0ac40f0f44378f8641f1e8624031105111b83c100508e08ffe04d30267c643c041259138c79011bc8f8f422e0f86511fe848a31890ffe03a50ddf877743ff848108f0f42f2a3f98200ae3682db411006e60bec04497372f9cd82213c11ae86d64c598daf87ffa11006dec37304e23a10a410ac1c164437833790ce0bea90ce505961e408eae83ff0fa5c0fc00f7e03caaddf96f38bd131e4087ca866f819c419cc0cf7034401a741a7c0d6f068b01a500d1c06c304cf856a5ba8418580efc07c203ef3bec856b8f44df49c3ffd10ded86223f00a665f46a24dc6d6cbd617bbf05b54320af9b90c2c0c2e061781df81ecc07c203ea01f780a648a66449b8dad9165e05951df621f8d109e1c164c5a861b80a220cde5ecca337c0bca06be031e214f063b42999126e05861f32a1da10ee4b6b645978f2043c04f97d1e5c8f975f3022cbdb5b4f2043f24f0186d6cbd611a85811a8165e3e554d7321ed979023c7a14ccbbec4427810a410ac1c16466f219c10ce48ce7466f819c419cc0674067b833f80d0a0688068f81a840d500d6f035f033d81a1e0d16034a0357c0d7a06820347035380d860d570c26015807c5e85117c310532453323ffd0f6807d603e623cbd0a2218b50c370f6650bca055c42aa8f86510de04460c622267c0a5218bd5ed4aef89f0a88df8b13056a415aef84e2d56328008f1053242daa19051ffeb75f45378285c7c00bc8102ae213400aaa313605bf2255c187c0c7645cfa315ce02c3ffd737887a907c703cd9116e18b50c370f6652b688bdf02f68385d0e1a908406c7836581bae0db70375013487bce843504378dce43c2c237d08e096ab023c21200090688ff42cf17a08200229990b6a8fff454b815300a9a0734075301d500ee007a507a703dbc1eee07bc03e08100c080a05b9049b816580b2a051102bd01ed577d8884f1eb901e397b50886e043781128088c0532456b862d430dc3d9942f2815710d428cdf068701a280d1a0693035e04019133e05290c5ea139508c825de316a186e1ecca17940ab886a1435121a8d19be0671067301aa40cfa32800b5590068200a29990b6c864247ffa1588201c84ce5e522175012cc04b202ea818550e288715438b2363c0d920d9606c701bf81c7e0da70392036bc0824856104270108c084a057642baa2359182c0b5f0230a19410a4c19621ffe9c5546cb01c080e2c39c503c1a21bc1ffe860c0da3a184d0bca05fa02ae215a1262e1a8a1ffebd591ea8a2a5c0e6c077003de01f05ea9c3ffd085c0e56039a81cf80e86057a042bbbec87ffaf51d17cc0e7e03ae81de40f7a07dd02bd0215dd6bcf49d0b2c3d414394839981cecf46a1ffebd38475781d640ee807b807cf83e9c7a52ea1a7a62845103a403a9c0eb80761042bbd1787ffaf4690ea2076e03d301eb80f6407a842bd0215dd42c3ffd0af408570597872850eca07c503b203efc1d1c078003f23a8583b136b687ffa15e9b82456a580d429991ffe857a1dcc377b853321659bbdc29991ffe857a1e83a24dc0a22084f1d502ee600bcadb4214cc89370288814c91ffe85620c37062d4796285e505ef817b42b689084070ba1c310e1a870e470f2363c0d920d9606cb81b340dac06e306f701c180daa06e506f381bf01c6c0db706ff01bc00d9805611e688265d78a4bc5a074f2142818bc0a4f028021a691a6c8cdf033881af80d6a06c2676d0532425a0f32d12fe3cbf42850e9e8200a11c114cc864247ffa1588082484c35e25a11e40b5a052d789d04014299225fc109c0423074f215d518bc0a4f0280a1698162c8d37433b06b0829921339133c84a51e52212c80e9c8a170310013e50b028699433b06ae8200a29990b6c86425e0e018550c2885e0060b05111172c90840657019581c2e870c4386a387916cc8d8f0364836580d9a0ae602d681b581bdc06f5037e036dc0d980a964298a25fc7896104a0a6485b54320a3ffd0af4379e5a858215c08521c164b13033790ce08672466f819c419cc06a1035401af81a2c06940347035380d86055c4ad48db9c0aaa3bf742b002df90a68050a061f025dc18ecaef8062b9aff85332f0f5119e095e04f701415141c852e0c6b040142092f10912bef0f6152c8b66465785a582382299911febc1d422e0511111ac852602818a968200a1049083008d64ae204698200a11c114ccbc27460b051110c6a3c2b0209212c4105e041804f70141927040540047fa169098341005101e08cf172189678200a11c1323485ad047faf075101e08cf04b3a117446b415689d44100508e085b647ffa15880e28871646c7836580dfc0e171098236bc0ac20b964407810600c1205e3046b24e95092215d214cc87fe1dfc07dc8200a12c012be20de020928e202674257d0ab4148412bc38cb4867a13d8337184182daa19050c7a863e462b818b40c3c0c3e0324a2df926c61b0e080088df42daaef010a98054e039a03a980f4a0f6e07bb81f00080a0b2f02cb01f110f6a9a6f4350a1a8d0d488cdf0673019d00cf4068006af01b040cfa06c00c26056a4778e089f4cd60bc18335411060a648a664320a29d80a22372642f2bb7282992299977588451039401d240ea2075903ae81d88165e07655b982277813be053e053b0c08d0a2205e56f710400446faee61080c085e042f81cf40e841c6b45978165819ee867d43a3239bd19be0ce6035a01a8c2c4cbb9e080085324533216d50c82bad7424f024f8127e0e8f03b601db41dcc0ee7077781df016de05ba1c3c216580ee2bb6f44ef0277c0a7c0a760767a1d990a22384f42f28bb9d0d4286a4466f819d00d8206c0031ea18f918ae70ee1ffebb5d1773a1a850d46af06066f833981d9e8680033e8613008a0886f057b061b80c1839bb0ecd08df4299229990c8287fe07ffa17940a223b3144378ece119be0680035e01b040d8a184c0ad4811410cf8867d4338833980d2006a3026b26f2434de8a67028f01925154c0478462b8ecdc0b500c0f197f1c130a6508df434001a4c0d780478443f39dd846fa3ffd0eccb84f0767abc1834de8aa6057b062d430dc3b1c466f81a000d2606bc1ceea21f808f0886e059f93d1846fa14c91ffe8cf7034e834f80d5006ac06bb01af827163aea02282227d086a086e043b811e10d0286844338819d80d2806c40ad48ebe10a68050a050b813991dac87694301081550c2884c0311f0fff5d7921878167c0c7745878aff8299219050c92852a062b829fd18ee86200a4105324320a1ff81ffe85360c2621a050d068671033a01a500d7a0d4f0273213950ac00c0e44470190cdb0c100111be85324533219051ffeba95422902298114e0454023b023b81d6e0760020202cbc0b2c076443ab2ea810bca162645eb017980a2206b4435aa1ad919be0671067301ab01a2c0694069b0357c0d1c06c30da3816010b02874c459f018e40c7409de0324a2c5973be052a032e8267c0a00097709cd05b55773adc6d0d428c3e066f81ad00d82301805bf21554e39ce7f0750a3a861d480ea3ce50c16587cb416580a6487a81b982277813be053d029f029d9ce8416583e34237d0a64864147ffae98d0b320b36059b83e980c880b2f03eaae9dd13bee77a0ffc0fff5d358bb9d0d448671035481ab41aee0ace457fa30f82fec1ff81ffe962642f401ad119be06a806bb19e18200214c90c8287fe1d20a1ec40c8a28304597829f814ee053d07b3ae77c39149a540b13217a00aba86b4435b235b9154c0556066f833980cec06a806bb035380cea05fd02b00dce8407414c914cc85b54320a13107172ba034617030bc0c3205b803230144474103a2644ef0277c0a7c0a7603cb23c5918eeb84f4360217940ce806a45dcf08df429921ff81ffeb430055fa15750bca0aa602ab06d1c0f2ca2a04a11833dd27868cdf059f81a000d140693034d01af008f08c0e043f014a409d0897742852d758299229f814ee184c4bd10c7782992de7913bc053d029f029d86130e6720b6a864145f3817d4191e064807af01f400b2c07c8457b0e79868600abf4d37a1794207a05560da381e4d5ddc373a5ddf053244ef0277c0f2687884306061b9cddc3ffd10deb9fe0a6485b543ff0273909ca8bae02950c0e867ba19f519be0ce60360835fcad8ce6710d688cdf035087245737e8a66449bb9c782ab1a6f853321445ce241831cddc155847f49a6f02f28806dcde416580aac1a6f0f0b05961e3f0a6647ffa15880a221cab46cb036dc1bfc0716039088835c2d414c91ffc399b424b024b814fc0a77029e84de4383439a103ec83bb86f90399c717337ed5cce8dad90ec4e6720e8816266ebf040142382e5350bca39565cbba1038103c043204330219c11fc0744029922999126e398444ef0277c1cbe872e481e87f2cfe4cd0c03834241e05332dee91d1cac72470ba4fb91b1e052505ff8375c26f4299972e889376fbd397243aab77e9cb7a5c496e40383e0a64b9614507829d868600a665caba24dc5088a3fa036b21d951b1e0e1758e5395c1a180706872ae87627215053244ef013c00a7c38d4729d145b2b69053247ff01f641ddc37f64278014f814ec375f71730532453323ff871f03941077703dd86fec89de04ef81e4941903c3e0a64b9364b8921c291b2e0e2e0da5018550f2285fa04ef22a18200a14c9723089de04ef8bb4c7258881e072fa83243974100508e08a665c8c8e47d08aa04560204011e80e9a8e97449b8144505646639289c145b030a25954283851120eaae32a68601c1a1c88239b80eaa1ac10cc72e41078f41005721a840e721504015c842207c0988241e717339034d60866390ed085fa454306424a270516c0c28941c060b019410e4686cd036e85d90b54414c91ffc0fff43a201d880efc07c203ea01f653582198e4a270516c0f2c85fa030a2507013bc22a0577701824182c237b067ba56451e2c8cdf02cf021bc0d4a4642094204a2039601d281dbc07755871061603a201d880efc0f6603e101f500fbc1c6d0f2d38c914cd1ac11e3d0a1f31d90a6642daa3ff871728a9702df03d381ede07ba43e2213d00a2405f11b9302cbdc12c14c914cc8ffe08fc0e2841f5c0e77039e01d681d6c077607ab81eb01eec07cd03e703ed90a2405f11bfca277813be07925c278f0f8200a11c114ccb88e440f011f811fc0e57073f03a390a2405f11c4982cbdc0dc14c913bc09df072fae13c3974e21d0e500732039a81ce80e8c8b2f58e9385942c80e20871028b2f0f690b2f0fad0fff42bd0e1c070f00b2f03ea81d901ece2cb270ef0b2f1dff0a66459781d940f8a07e31c27224ddc37c2cbc7df4e19c165e053247ffa1f8c1e5e89de0cc822a0853323ffd0ac405110e55a2bd830dc060c06cb036dc1bfc07160390815852034e11c0eca07b403eb01f141dfe07e307df0e1395756e12e137e831a0a64b6d744ef8f17857b0516c289c19f233a5384547a7b82c8ecb814c9706a383444ef0277c70728a66478721e450a2405f1417305f10533214486f70b1d20eaadada7060383143a4ac7482f8b8258533272950a240af632570a6647ff0399c0ea407ac42890765db7943ff87040873603aa0b1d03dd43ff870368e7e03ae8b1d07d74100508e08a6647ff047e0701c8432043381cf16f7485120ecb82bd9be5c29990a240ffe1c0323ad93b2e2eda141f284487ff0e0051cee9d97176c36d4853323ff8529e37f41bfdaddec7abcdfe56fdadfde1ffc07d96fe52c7407ff01f6540bc3ff858e81d6a6e7690220a648a66453b01449bda414c914cc87fe024b029dc0a7a37e41bda2144c3f142b5c6f7a37de1bee21d140ec6dada0e58074a6d6d04014238229996f8e36b6440f010c810ce047e047f039fc1d1cb7ba428982bd813ce05f11635a66050a4a4f922e64dc2608028470422a8115808f8047d03af01d955db405f156090e7e03ae81ef5b0741d106e761cba08028410074ba82e43a6c1ff81ffc07e003f081d041d7e0ef707af81ec01efc0f7f03e881f481f6e07dc03ec2de3d0b20379b1bce23ffd0af41c1a1a1819b983ff3794829921ff813bc053d029f066946f260b2f0fc507fe02cb01f2934a8c2560a648a6643ff0ddf56efc854902a50de0d13bc09df03caadde83c543ffd0af4dcc20b6c8fff42b113f89bbd8a668533272d4126edada0802853243ff03ffd199c1cb55baa238fd0e42872346c7836580d9a06d6036501b740af41c9a0dc22819511bc85e51bafa1428667007a3446784129811a705919bc8672433aa337c19cc0676035f01b0c1adcc28614cc864243350335c328414c90b6a864147ffa1100113cb72f5b8f821b80a5209cf4272adc5d0c0c0bb602850192516fc8a7f45fb07111b6d42699b6acdcd87ffc299912bc0521136f04360ad105921811a67184054b6d62c4d350b6e0b04290c621c479b82a5898382c8cde466fb72185332dc4c54b414c913bc09df03c7283183c1c1a85b73c363d764414c91ffe89df0437889e82ca0bb9d0d4494030b032ef8548d89cf8dcd15b486cb37128298019090da006ea037681c8409a4065045ff9989822ea00e9b4caef39b7504018300861282f2b0238b1333c4842b82f599e241af91afe8cdf067301a000cfa708a0d8286c4466f819d819ee06843845053242780d42c2e64dbbe14cc84f402f8a8ec842b8d0c1b6c410050be20c7e4dd1a6e510840c7de154cbbe608e08e174386a6e691b1e0d96036b0383c1b6e08de45b3a44682da42e7d0a3a255e154c157a6daa3c5e27e61a865dca3ffe505a8d96038681c75b67c5d88d05c16d90c808c7f5b5d8db1016ce85b4540da38fd1b1e071431f906424707a1c291b1e0d97071f838b80ca08ca70c2b064243308198016ce90080c2904014533216d90ffc0ad71b0722a5c153c0a9f02e503a9c1dbe07a607a781ee00f7207bd03df03dfd0f8407c30205010300b840af609ba0d9e40f8a85136d2f040058dc2ee48238229990c8484f40d660afad26ee1ac11416a66901b2c0650438c81c741c7e872243202363c1b2e0d9e06eb8383c1bac159402da2572909a406294a3501220fe3c11c10a648a66432123ffd6c9e84ee04ef0277c0a7c0a7609bb83c790f08860c0da5214440c26934e02bb217940af40bff0221816480ca0906d471fa1c8d1b2c0d8f0366836bc1c1e06dd0aca016d111fe87b6448707229109e237a1ffe903d1b25215e86a16589a0a648a6647ffa131009e8137702bd0d42c6c2c85340537814280f40b3c442382213c382c8429066f219c10ce48cdf0338833981a3e06a10354034580d28068e06a70d8986c3e847902d68bd445b3c29990c18052c0309a4d38248c12db0ae90f1e49da2bbf00c0404e6577c0267d505685555df333c44e0b233790ce48cdf067301af80d86ceda0b6c864243ff0d4950b920616030d030d8186e064c0326819380ec2077d03d901f041f4e07dd064b01f8515ec0532453323ffd0af435864277027780a7c0a760797241c026b205111af4217940be235e70fc9189120c704705ad32d70411feb5de4707a363c1b1c1c9a6ba505b45ae2a1678382c8896066f219c919be0ce609b581af80d86c28608028fff42b10383d0e128d8f06cb01bf80e000daf02b08237908b8d6a60b6885a307cba1648e454100508e08fff42b101b691b6c8db7436e2363c0d920d9606cb81b581c1e07010365037fc0b689c9a02b082379121c13a1445f81049088404260aed04705ace823fd0db48db746c7836580dac06ca370904705acb06e1108d88d8e44870363c9cc41b591b5e8d8f06cb037980e121b8702da21e910b460f9742c9031783914863d4db31c168238214c914ccb50b1a9c81f912c4c0511027a0cf11109e1c164214833790ce08672466f819c419cc06be068781a080d86184c0ad48d5651b1e06da1aad011b91b5c8daf4364836580de4070905b3a16d10b5a08ff448701220614284fd6a9b04626a990470429921b581c1e08de45b3a16d10b5a090e09d0ac28508c00a171e7d30a14238214c914cc8a17028503cf90f4888cf02330cf39272e08ff46cb04f6925c2852c0797221f8850c11c114cc8513063f238dd0e3a8e3e46c7836580d9a0d8e036d01c240db20b6742da216b411fe890e0e4d08de853321ff85e1007e0075f03bd81dee0f5f03d803df80fa207d207db81f706026857818778d42c6a2007e24289b3a68533218e02c4c05111a49b50986b727070e0d411c10a648a6643ff03ffd6996b4eb44f3013c40f14879544378d0bd388e884f0e0b221f80ce4b3bf5a2683398142e050a034101e790f46900c59e7211980900425a08e0853243ff03ffd20c68d9606db837bc0e1233c44427870590852067059dfad1340ce20a77029a0285c0a140d0f03cf21e8d67f68466043781118318888ff43c52c89ce024d3259e24c89c237410050a6487fe04278705908dc8cde4339219d50dac86d8466f833980cec0d8f06cb833dc0d7c06820361835b81b1c06da037001ba02b5234a2080721339694e0412425881e79142ed0960a6487fe04bf81e8d0a14c28608e08a6643ff03ffd0a8209e6027881e290f2a886f0b558711d201888770240150c8299229990b6c87fe07ffa179468be854304f3013c40994099603c521e5510de342f4e23a7059111e087e066f219c90cea8cdf0673019d80d0a0d1f069f01aa00d040d4e0361835b82018856002400147864da32800b5aaa0ad0f948a1702eb01e79172c846006270237909fc98f31b5d34311a16acf11382c8cde4339219d519be0ce6033b0347c0d5006be06a701b0c1adc15a91a24214c90ffc33bf4467814283d1c14c90b6c87fe07ffa6e6808dc86d846cb81ba061428a6f050b814280f3c87a344bf8265d12bc0ba603c522e5910de05d65057084f67892f065fc90fff4437b42683ff03ffd67d2078a44378d090684a05925d0b33bf382d04014299229990b6c87fe07ffa1588088a0a17028501e790f46b3ce46cb01b401b6e0def19fd811b90dac8dae436c2363c0d920d9706c701b380de406e8038801049117c04b104cba2ef80be485d102e9013f90832852210ed0470453321ff808cc08ff422e81488678888de454b210a4388e86d642960363c0f2a8d8e043f13da8200a11c10a648a6643ff0cf0d142e050a03cf21e8d0a42095e19e48cf391b2c0db7037501bb41bde04d204dba2a590a5a08ff422e810e03842237a080286ca06d781049117c237a14cc84bd02960265d35ee2a5a676acf02677e1c1619dab3b497f223fa866f219c90cea8cdf0673019d80d7c06c306b7056a5850cbc191fd41648674e9c16466f219c90cea8cdf0673019d80d7c06c306b7056a58514bf9055fc14c90ffc07e2595e229dc0a78053405378100508e0853243ff0ce1d3dc88e174386a387937348d8f06cb01b340dac0db703660726811bcb338020921194119e1d3c11ff07fe07ffa158865ba106346cb036dc1bde0dfe038101c840ac233210dca031fd0c80b36d442787e896350b09402ab0c7900f2a87ca57831a6f846fa1ff81ffeb34903c52c6a110de1c1642148711d19bc867043392339d0cea8cdf0338833980ce80676068f81aa019ec0d5f034101a381a9c06c306ab835b80ac032764240011e110fc04d0626d040142db2c89c08dc88de59978cce008248d8e43642363c0d9206e60372813390bc4050409870470429921ff8117c045c03cf223fd0a1004660f4704014238214c90ffc1fe74d3f01b990f3c8d8f0284036380f4684124233134f829921ff80834042c19050c7dc3f6e8c7f4320270590c5431f2066f219c10ce4867543e52337c0ce20ce6033b016441a3e06a1035401ab01a1e0694035e81b180d04068e06a701b0c1adc0560197601e29133e324003caa7f9d34fc06e6437421e791b1e0d970284036380db007a344679b84846fa16d50c828fff44378a0ad388eb2800d528155408f0864942ae21234175c32fe08e08a6642db21ff81ffe89e6027881e296350879544378213c382c9c47466f219c90cea887e066f833980cec0685068f81aa00d040d4e06b70a0ad2018856002eb0120064daca4608e0853242db21ff81ffeb1b703caac779109e1c16466f219c10ce48675466f819c419cc0676067b81a141a3e06a803560343c0d2806bd034101a381a9c0d6e0c260158064c2078a443785aac20188480028f0a0ad0bac326d0f7202e59650007ca4312071bd64fe864046cb038dd1c7c8db706c781b3411fe8d8e036c81194dc2462b87ffc10050c480640471ba38f91b1e06cd06c701b6576bc11c11ffe90634dfd8365811fe870902d68bd482d9411c11c2e870d46c7836580dac0e0f06db8237911fe88ae02d69c2a8200a29990c848fff42b10269813cc099f192027b910be00e174386a387937348d8f06cb01b340dac0dd70388836dc0dd406cc046f2c84809a4041244af820b809ba89b746570600846fa1ff81ffe85620831a6fec1b2c0dfe038101c840ac2320503e521644643c1b94032021870644e046e446f21188115c0582459fb20c8200a1b590db08d8f06cb836380dd0041244af900e8200a203c6424046e436b21b611b1e0d97037404039099c84b0426108df42382118808ca08ff4240011e110fc62f608028e174dcd2363c084a61360802864258f22c7dc18fe864043110c7c90ca09b9a42d6019800844042615df0401438f26e8d1b2e04253963040142db219090c440624032822e590b58060d02ac818c415de8c7f42111ba3832126e5063828c7f4320218c5431429990c8487fe0fd12c6a15e0c041a04f30155834de07ca58e487b9020c69b9418e0a31fd0c808d9603188188897ac10051c2e8e1e46c781b340dac06cc0e4d2ed782db26e500c80862405cb2387941a086cd03661c9a825aa28184df829990ffc04c402788c094634a1fa257f2010680aac1a6f03e52c6a160bcc14a0ffc0fff5772878a83ff0213c382c8429066f219c10ce48ce7433aa337c0ce20ce6033a019d80d0a0d1f035081aa00d580cf6068b034d81abe06820347035380d860d5706b70613009a0313603c52c5a10bca0ab7055b0418d3fce8d96037321ba10e120d8f06cb836380db0071e0dc22237918fe864042310c4e4115c062a030e016310f9485a60fe60582846fa14c90b6a85b64320a1ff81ffeb1290831a7f9d1b2c06e64374237bc1b1e0d9706c70385c0db0071e0dc22237918fe86404231022b80c54061c0d3f01e79627207ca42c88569c0b04855c423c22cf80aaa064945bf225d814ac0b97028082e590c681e8e60a486220232906d846fa19051ffe886f0de489291388e864942aa8317c0882848d048b3103846fa19050ffc0fff42b107b910be005ee070ba1c310e1a9b9a46c781b241b2c0462036b037b81bbc06fc0380839381b6e0dfe0390823790ac2310003c5221bc379224a44e23a19250aaa0c5f0220a12340b18858d42c88af7823821ff860bc9e33446781194149c07a34836a23fd0ca20480022f073190f94855502c8855c846fa11c10a648a6643ff013b813bc09df0278014f40a7c0535029c029d80f2a878a42888c281109e1c16444b0112010ac0cde4338219c90cea8cdf0338833980cec0688069781aa00d7c0d0f0341035380d860d6e185101f89604a30a5185a27b9160bc8e174386a6e6908ca0d8f06cb01b581c1e0db7047fa1200380811e20ffc1b6b4ff3a36580dd08def06cb81b600e3c08de4320222b80c381a7e027d079e82daa12b116dc4c2e2c4c05926035308242f286dad1b2c0def184a258990b2406b4466f81a8430c4724611be864243ff01f893f6eb025020d069e460a40556063fa19010f94862a0d3f016440f3cb06b0abb08df432121ff8604607e24fdba1068604a0556182f06dad34f2064058290365818fe87ca46f7818a80b221a7e02af21e790d4286a2466f819c40d000d5e03430569c08f0848a0231841b537fa163214cc9ee4581ea385d0e1a9b9a4296011981b1e0d960836a37b8d68c19091ffe85620db5a69e40c808d96063fa18881b6e0dbf03710377c1bde0dfe038101c840e4a065042b0818c4eeec29991ffe85620f72217c00bdc0e17438621c3537348d8f0364836581bdc06d506ef01bf00e020e4e06ff01c8408d28561052f1e338f8f26f90f724164834dc0abf4350a1a9119be0674036081b000c7a863e42daa190518ae062d405923b80c7b0532453321ff81ffe903c08130bee40f2aaff44277014f814ec05110e4d0bef95eea057a17f1017943dc807ca57f721f890d4286a442ca0337c0ce806b4036081b00ad8c29990a220fff42bd0bf885fc80a6643ff0726809e22f7517df21f290bca1ee4177387e28350a7208d79429990b6a864143ff03ffd109e1c1657ba833790ce4867543e5213c419be0ce6033b01a840d5806be0361835b85f7c85e50f7201f892b52059402ae2155416fc8c3e063b2315c161e0649459f0aff8831a6fec1b2c070903909cb88238214c914cc87fe07ffa2778098805110e4d015e85e9084290e0b233790ce08672433aa337c0ce20ce6033b033dc0d5006ac035f034580d2806820347035380d860d6e02b00bdd40f94af7803f127b90507c08de44570be2016ce85b442d6016b4121c2d740ae50640846fa29990ffc0fff4384a36580e3a10634320227980c38078a42c8821bc0b0496ab378516260ad48bd98e1f4100508e095944707a1c251b1e0d96036d036bc08dc88de445f811780824846511ff053242daa1ff81ffe8534028501e8d5eb2886f177c21118133e256112ef08df47ffa5aac08f0848017a8816d10b3c2b3e08e08e0f4384a363c1b2c06da06d7823fd08cc11ba5e0c2eee0e0d0bc992c4c2f3f177a816482846b8d20a64892e0497814d8309886804340a1a090d068cdf0338833980ce80cee067b81ac41aec06940339034781a9e15e842b0022385dcc8b82080287fe03f127edd3dc8041a141f0104911bc88bf03e52bc4130988680434121a0d19be0ce6033a01ae40ce40d4f3e7f22a0467ba19f519be0ce6066f01a940d747cfe15ec2ed35dc508df47ffa1a850d468cdf067301a000cfa184c09c592e382daa25dd0bba05920ab90fff443781118866c16480aac2afa1ffe96ed421b021b8b99cbb8c20041aa10d528cdf033881a000cf8184c45410594157f05925d8f086f5b051e8e0f70080e85332144409e81841176b241d51bdcaecb1bdf07fe057b0ebf83ff2e8089bf08de8c208bb4428b6ba5e14cc85112ec50a664b892383d0e1284f4049b8363c1b2c1063470b95b4853321ff85d0a2e93175b0ba990a280e6603a881db80f4c07aa03d703d7d0f64145b049bae97846fa19050ffc059802cc82cdc1cec075903ba03d580f700f9f03e8a3e9c28b62de95d3307fe173ba11440e52074803a803a9c0eb0075c075f21d8428b62d8c02282125814cc84f40288856d0d05c100111be885f02188113919ee867c433ea337c0ce20ce6035a01aa40d46b4860ffc2e6d17378b9c45cee8af60e810590172e215e05cd62e6d17378b9c45ce62e344299224bc14eeb8b20800ae5711bf07fe057b0f5f83ff02bd83e8c1ff815ec3afa080088df42992b7a1338c045204530115008a08a7e053b816580eac9c8a45531c6882002237d5b9c2de817232217c08620fff42bd0113919ee867c433ea337c0ce20ce6035a01aa40d46162616ac0b2dc55f4b7e05c6628305c690a0e44fb08d682002997c08828836020e019055c6e058c462f0197052bc19051ffc0cbe0b5517d01fff05324497024bc14fc0536029c829dd714c707c5bfe179c38d70fff42bd0b894338c71ae080088df4320a1ff85bfe8514051781db80f4c07aa03d703d7d0f640c8e02cb01ea139149a54081e815750bca162642f3010700d6886b54c5a8337c0ce20d1f067b01a500d7a04d64220a3038094a281c09cd04004b0f86131383e1e254340210709734237d0a64864147ffa1664166e057a16f48114114fc0a7702cb01f193914a9142c4d13191fff053247ffa15e45b722db84299224b8125e0a7e02002237d338c044e442f810f85baa2dcf42cb0b6f03d44237d0c828599059b87264522866e6383eae96080088df429921ff81ffe88a6022a011d408ec08ee075f2b6dd0af22dba16dc229f80b2c07564553069502aec14c914ee19c608a1053247ffab6cd14eeb63a0a648a664320a3ffd5b1e8496053f016580eac857a0e45217942c4c86b4435aa1ad926d684f4066f819c419cc059e059f01aa01abe0d4e0361819250ac00c5702b422c590bf405a6030aa40205b343ffd0af40450467ba19f10cfa8cdf0338833980d4a06b4035481a8d6914237d0a6486414e5a8b3950a2a0539029d0299c0a3c0a37051f066956b541190280438dd0e38871d46c781b241b2c06da0acb81c242ec816d208a08cf7433e219f519be06710673033780cf20680035281ad00d8206c5067781aa40d6406a35aaf1bbc1fff0a6643ff03ff815ae2d3d42cc039d80eb2077407ab01ee00f9a8f9f03e8a3e9c0faa8f37551aab38015ec051002fd0516c289c2c7214232c71846fa19050ffc0ffe0324ab49108a20475039481d200ea00ea703ac01d690eb80ebe43b081d9115ec0b2f0a2d8513858e413c342cf1577968b0b47c0ac005b5568d0fff82002237d0b6a8fff4218815a10aba8abf45fb987982c80100111be85b547ff03ffd59f8047849e1a15800b428afe02b422fdc09aa0b7e420a87da83126080e455701579175c05d9065fa245c41fc100111be87fe07ff03ffd085c04310394039580e640735039d039dd0e7c074043a181d19159e8af60a2d81678289c2c722aef0fff42bd0b2090b200ad759bf2c840fab0532566401d900faa074607b38706859a0973215fea5e70125c092f053b855f8b7bcb2c808a0979c42daa114119ee867c5653067d82002237d59082c9c164e8b2d910be1c6b433e219f50ce20ce6034801a8c157e855d53b301554e44c3ff8165e0f57140ba61310d0086824341a337c19cc0674035081aa00d72067206a798df866f819c419cc06a5034801aa40d46282b42ec055d964d2c8f87ff02cbc3ad4100111be885f0e35a33dd0cfa8cdf067301ad00d461732157f053247ff02cbc1eae28174e0d024b814ee17320b76a4de55ffc3ff8165e1f360ffc0ffe1633a11440e52074803a803a9c0eb0075a43ae03af90ec20764457b05139635c5a482db419092aee95a14308a19500c4a511214cc851202f8813d0c96416d90c8487fe07ff0b1310c340c36032601704192c07e143ed21f9114cc8fff42b102bd80a2405f1027a031f90e38871d4364836580e24071621b50a6643ff03ff8588a87dc47d7a2bd9410410050b6c87fe07ff0b0cd094204a2039601d281dbc0775077723bdd0f008a664289017c428c66ace080088df4533216d50b6c87fe07ff03ffd581e842e042f810c00e500732039a81ce81cee874043a3271ad19ee867c466f819c40d68069004d7a17e817ee0b7e42eb02bd832820b9645ef013d0cc7410050b6c87fe07ff0af81153c0a9f073701d541e9e07b907bb23dfd0b8407c5457b2beb95a927a38b844114119ee867c433ea337c0ce20ce61373233780cf20680034981a940d820690035481a305650a0ae14cc864247ffa15880a241acc027a0a118331c99a409bb999c853321ff81ffc2bd543e721f490fac8af60b892144809e864ae56ea85e515d50a0c008a08cf7433e219f50cfc8cdf0338833980ce80cde034001a4c0d4a06b4036081a400d5206a303500aedd57742af50e161b5f846fa190552863ffe0b6c87fe07ff0aeb51cec075907ab01f350fa2ab8d0fab282b55bb81ff95d3c1ff8092c2ba403da06b303f141100e1d41ff8572eaba042f88f5f95cc861313874868042200337c19ee71ae0ffc05f10fa305b643ff03ff857162b82473b01d641eac07cd43e8a2f780bd86b0e0ffc0ffe073301d441eae8f5f45ef017b015ec40c230989c1a034021a0d19be0674068f81a840d500d4f1415a17c44daa7ede08e0853243ff03ff85646847e0733039d80e788741447b03a3938342b464497829f80a6c184c434021a050d068684466f819c40ce80676067b8347c0d5006c6068f0353c0d88044e55a8ab2e8a1996e082daa1905088018704268070e937ea9bc905d702ebc555c19260a6486414228233dd0cf8867d433f2337c0ce20ce6033a033780d00068d034981a941aac06c1034301a400d5206a303500ac0850568af602eb0299909e80512560b0400446fa14c92e642a7732930401423821ff81ffc2af3422a8115808f8075103ac83ad91d7e847a03b2a706815ae0af615820114119ee867c466f819c40d4a069003548a0ad0bac19a60a0f864acc9fc2999092ca10255ea04d00dafa6f2409ac89af4553819250c061bcb1556a14f00a68a8560a64844055a9053243ff03ff854de0fb643ea83d9c0f6807e24e0d0aa1555a484400e35a70a019ee867c433ea19f919be06710673019d00d000693036081a400d5206a303500613054208534528305324533219051e5e84f215540114136329af2067ba19f10cfc8aa7066f819c40ce80cde034001a341aac06c1036281a180d2006a0026806f2409ac89af4324a180c37962aad429e014d03ed40b4e197f040054e02a6a1087c0414101d05324533216d50c828496053f014d830989c3a434021a050d068684466f819c40ce80676067b8347c0d8c0d1e0362014443956844e53b3013401b2c087705bf26f243f8c8bae05d7870ac324c2bd8289c145b154021258b544299908a08cf7433e2337c0ce206a5035481580b5b412d80a68098f425302039155c043d14f226d482002237d0a6485b55472aa49c50600450467ba19f10cfa867e466f819c419cc0674066f019e40cf40680068701a340d260695034d01a941aac06b4035e01b0419de0686034481a400d52068c034e01a8c0d7406a0151525cc8503e141745bf214d0546084b604c7a1298101c8aae021e813952d2809a7151a8a79023c4237d0c828fff42cc82cdc2b4c29991ffc26e647ab01f35504c1e42080088df4299216d50c82a9d74507814f00a682a07550806c8409a00b7e4de482a9c542a8599059b8a6e926385d120c828649430187da8169ca0ce080085b542200a12c101ca73105bf2181452aa13a2080088df42daaa53c0ac028175415aa77553ec0478443f0a55409d085da05d706a084e2c203a080088df4320a3ffd53c8080e42b426a94159e8649424081810082a89a7025501399331404b80a1b064147ffa10f4097204e854ac05239390c47e009a009af42fd0765c51d8663a0b6aa97d08fc06c8409a00b7e4de481359135e85d60252817e8536c29c014a781580502ea9c40f9f99c094c2a12a8378a151d331d05324320a2a9c537406494301a829846fa19050b340b3715bd0400446fa16d50c828fff54cf22a9c087c087f0407210500abc8bae14a18237d0a64864147ffa192508f0848342b1815b9196ca09e11be8a6654a78a05d0ac0298a023c2624d09180916098e212a83ed4059e027a814002a1e0937057b064ac2da4100111be84710220a1008095a95a70533266390f1a87a9428986414da54100111be85b54320a3ffd5290294f02b00a0ad52ca887e021e8997c08f0880e49e8a15a1354a04810324a10550c0809a711c504e6846fa14c90c828fff54aa8a5600c9285fc08cc216800ca4047842948a7f8299218100a5413a2080085b5425c817740bb21a82101d0a6647ff03d580f9a8af60289013d0cfb4237d0c828fff42200a5050b320b37159f0400446fa14c90c828fff549b8203950968a6e0294a929846fa14c90b6a864147ffa9cc416fc8aa7030286a090bb204e849de029b80a54285808f10532453323ff8092c092e04978a4690a280f574289813d015ec682e0c0a25de14cc8ffe1486a3d580f9a851352210fff435a2337c0d502b3e14cc84f4057b1a0387ff03ffd30989379034021a090d068cdf0673019d019ee0d1f035081aa00d6206b90339034781a9e044e547a2110028e005600fa08acf8268026bd0bf40a6648fc0a3a9331c85130831a5d7c83ac29991ffc07924289892e8831c10010a648a664320a19090ffc0ffe07af81ec00fa207d84fdba7068083404021459a1258125e0a770c2621a010d04868343422144c19be0ce6033a019d819ee0d1f035081aa00d720672068f0353c0d88044e4a01010f80f2a84d00b7686f240c9284f10dca0418d0cb2a19e08e08a664320a1ff808a08cf7433e219f50cfc8cdf0338833980ce80cde033c81a001a1c068d034981a940d7806c1034301a240d2006a9035181ae80d40287c421f010f427e4a82b43caa6c8409a0048002eb0135937920649432c8a1f4095a851202788569c0f949c6f449b836581b6e112137af17324dcd0532543b265252e640534142b26e68533219050c8487fe02890a1840f2a84d0027886f240c928659049b86e5020c6864046cb07cfc0e4207ca43110650942b214c90c828fff429a029b80a52052a0806219252b8671220c828fff54258a0ad097204e8430209c580c92900c42fe272182daa15504e980b7e53b3055e853322a394174100508e08455022b046c8289811b10dac8daf436ca363c1b2c06cd071f81c241c7c05b4540d8b678320a1b040d8a6b4a11be88ef35430548329d0470438499fb82daa96187ffc2b7d47240cbe14ff04f235830a6642db217180f2884f2308304f430830fff45fb8253826c412d088cc190918fe864043309b228299229990ffc0ffe07ffa3ebc0fb087da039e03ad81ddc07ac07bb01f384d348a0f029e014d014de26cd443789b4c4e1e04f413d221428142e07a243ce29ebc4f6219a502daa3ffd38340450467ba19f10cfa8cdf03388339819bc067a034001a340d2606a5036081b1419de0689034801aa40d4627c713e7258984fa8101753ec02df94e4452120b6a8b6e025c812b53abc16d54e621a824da229d280bba13a214cc8ffe03c9213400a581cab53e189af843b89ef54e6227bf368905fa120ea36580a886caa2c4c1c2c4f731017421e86c8409a061220b6aa73102af26d110bb40bb702ee817593c4429994814190a1c7e872146c7836580dcc06ca0e4d04039099c84b1025921568e5a89d8d334a05b54e0d0114119ee867c466f819c419bc067a034001a340d2606c10362833bc0d2027660da2217580bb20bae05d789da510ee0ad702002237d4efc843d09de01399101c847849e1a7d8d14f4237d0c828ffe03c9213400c181bc904d7a19250bf40cbf430921698091a07144220a363c0834058606fb81568f41c3ff809d027580f2505b547ffa2fdcfb7c3ff84e9007924cd28114119ee867c466f819c40d1a06900268244e8226233dd0cf88cdf033881a4c0d6806c10348013a14e3813620972060509d1271c0302a29e87ffa15e838340450467ba19f10cfa8cdf03388339819bc0679034001a4c0d4a06c1034801aa40d46272e42af29cc40aaa6d121ffe8bf704ab04d8820022039087a2729441f055e846fa13a14e3804d8539122ab84e429b522e9a4c2e0c828fff4302018144a1e19260c828fff42fe02fdc0c928604368904004320a1ff82d288aae020f01550ae7c100111be864147ffa15e8383404504b99033dd0cf8a6e6466f819c427700cde033c81a000d2606c1034805224131e894e025306d11101c8aae021e8139509d0883f44d3818100c0a11984324a118c0b4011e211bc8466022e88ff820023ffd0af404504d7906d7d19ee867c466f819c419bc068d03480134009ac84a6040722ab82af45a5023c43ff81ffe85f107db215e84d525e7e14cc8ffe0787a279c4d660ffe03c9283190a648ffe02f8856d11f6c8e17470f21428142e0d8f036681e890f3886e60366012f412bc1c9a132f09bf134e09a991ffe857a1150219f519cc06a3055fa3ff80be205921f6d0a66432128e7d0cd20cd6032821c8542a48d9603651c9a87ffa9a6127743ffd4d2e857a38350400446fa14c90b6a864147ffa93ad137e250144378988d4cc285d905bf22fdc0b9c26690226233dd0cf88cdf033881a001a1c068a036081b140d202421426c2138009c4053a028f028f808f086495335215e40b5214d90247232fd13fc041d12ef19a5453d08df443f0110009c2150a1210a11e125d2347e4c7619a54cbb053252850641846fa8a8119ee867c433f2337c0ce20674066f01a000d2606a50360833bc0d2006a90350098fc0ac02647023c221f9322c14c90a3c94960a648fff4294829fd09ca84d40ad108df4fbc894d0277811e211be853245370669445408cf7433e219f919be0671033a033780d000693035281b0419de06a90350094d008f0887e09de294f12a1414c90b6a8fff5281895814bba851e13002983408988cf7433e2337c0ce20cde0352835580d8206900354866944b6c961e09c2260704d7a1a410ce2067c4afd05b547ffa2fdc368885dd0cd2869fd150410010a648fff52f588a810898843d02720138414fe8d3e469fa337c0ce20cde034301a40202e89af426b21598fe6c14c90c828cf7433e219f919be0671033a01b040d2006a0053fa13800a549422080088df4299216d50c828fff52cca15e435ec84400bac033dd0cf8867e466f819c40ce80680068701a281aac06c1036281a400d5206a0023c214a44b6c0a7f451f019250c0c05a90247232fd083a09fe02ee09778299216d50c828fff429d096ad0bf80bf70324a6d110bba8e4a0b6a864147ffa13614b441b4442ee88e484a1619260800864147ffa2558101c8ad6441f019484724192611be853242daa3ffd4aee853a12c0811e110fc044c467ba19f119be0671035281a400d5219a512c202df9261652120b6a84b902eea57d83402337c19ee19a54541044c467ba337c19bc10174cd29a8287ffa15e811be853242daa3ffd45408cf7433f2337c0ce80680034981a8008f0887e0294829fd453c8bf7026a06d11176c273e11be853247ffa15e845408cf7433e219f919be0671033a033780d000693035281b0419de06a90350094d008f0887e029484ef109caa53c02b00950814fe84d42bb7064147ffa19680c9285fc032911988299219051ffe86060324a17f0147c250b14ff05324320a3ffd0a3c25254220094ac14fe852a3ef705324320a3ffd14dc04e8432d1f7b846fa14c90c8285601287229b84a2a843d080ba4f0d453c9aa5024081925082a865a3df3064147ffa13a10cb4064942fe016808cc414c90c8296231fff065215ad052a027186f24324c237d087a087e09e9101787ffa15e8a0bc29991ffc0f0f44f3893b814cc864247ffa15e848168669066b019410e428d96036501c342b681c9a42a505e511cfa5898e54c29991ffc0fff43c9213c80af40ffe0d7909078396a0fb652350902d0a648a664320a3ffd134c086f0a0b8114119ee867c433f217c40a240cdf0338819d019bc0680068701a280d1a0695034d01a941aac06b8036081b140d0c0690035481a8009a01bc90324a913d25bc36580c1807160c25053247ff092880c1824a45253090d00a648a7f451b028dc09ea055e4533216d51ffc0bb748d717160b6b04d113ad05b54df50fff82002237d0a6485b552452924414fe851e023c216a410fe048e420e812e912ec89fe05db0cbf8200214c90c828528032f09125107c12ea0a648641520b813d449020a7f4d89a1978154e9126080088df4299216d5146c0a67028f011e10b52087f0247291bc197e8adf45db8107816fc9ba6202f0a664320a3ff8196e09ff4847064147ffa17944810886f0228233dd0cf8867e466f819c40ce8068d034a81a680d82069003500134037920649521086d110a648a664289090e10a7409af42fd018300c249fd80e2d0400446fa14c90c828fff453382958197c09af426b211e10adc8adf42b1810f809068414202f053247ff0183048568a670294026bd09ac87a242fd01294097a18670c250532453323ff814fe8a36051b813d433a007a24296241d82daa17300b9c26ba2c4c8fea14cc9cab46cb036dc1bde220d152d0400429921905146e0a7f4d89a13590cbc065c025501779155e203a480690220cd20cd60ca10ffe11cf8f0f91cd8184d17fe711a1ffc05f107db28fed4540867d467301a8d1fd46bc80b242afe08028532453323ff81ffe84960497024bc14fc05360c2621a010d0286824341a1a1119be06710673019d00cec0cee067b81a840d5006b106bb01af80d280d36033901ad81a3c0d4f0362017c40a2215b447db2385d1c3c9c3e02bd0363c0d9a0f8f436b01b980d981c9a11d58265d096823b303d128edc0f2484be0209222fc11ac88de4231016400a02a0300c7d15e84220022380ac08b8208028ffe025e825fc0f2484124af42104ca0141001080284a504af810490834080e4c6201055157e88ae02c808de881e83ff8471620c60f2504704533219090a480525047fa194108860b5e15dd0641432d032d856fc14c91ffe85a0051f848384dfa38782ee817642af47080373429991ffc0fff456b88c69146c05240290814940f38857a0e0d23758321230582888865045ff0840071fc8d0445408cf7433e2337c0ce20680035281b040d5205600200a1909454285fa11a7a363c0dcc0dd7038a018490c2a8c160a22215c80ca087214391212c044e48d9606cb844650d940dd60210813483f9c104a11be84704320a19091ffe86da071f823fd0ca0848a032c811e10c92886e354b04004299216d5125c092f029b029dc309886804340a1a090d068cdf0338833980ce80cee067b834bc0d4206a80358835d80d280696068f0353c133e0560117022238318884e544b7820f8097204f602af26734da2410010a6485b547ff066943834228f1168a1258125c092f029b014e414ee184c434021a050d048683466f819c419cc06740677033dc1a5e06a1035401ac41aec0694033901a581a3c0d4f04cf8158045c0888e0c62213952bd0041a04b7820f809720fb643d1213d80aba855e4da2216400b9a05ce0dca027bc2ebc1e72080085b543ff03ff81ffe85684d5285a4d159e85a142fea100831d005cc0d580abf9150233dd0cf8867d466f819c419cc06a5067781aa40d640d77035181580080285b543ff03ff81ffea29e42fd018490e28871546c781b241b1c06e906cf81bb009a404dc426f26625094a082f021a8120008249aa50567a10680b4285fd514821730082a8afe157f229e07ffa4ba0ae6c3ffd19ee867c466f819c40d4a06a902b0015a1086c086e2cdf1c9a5106a425436547b8080bc182428aa05b6514202e5942068e1e42b901b340d981c9a44e5228046c7889cd06d45cc826441b981bae040142580836922329435426e21084082c04d242092416c37543638e4d414c914cc864247ff083240f2489de10a90882844ae84b005ff013350dcc8dce46e7a363c0d920d960374838fc0dd8071602690184909b88525286f04014238229990b6c86424288813390dcc8dce46e7a1ba11b1e06c906cb0365c1b1c06d4036d01ba40de80e17070f838fc0e4c0d9f0376037bc0e2c06d8026902e59441a22284304019410a4a0bff0857a2a5909bc998944af8121408f20412446b2233c298c11c114cc85b643212184917fe0650510d02a590a4808ff45af019990bc27a0e08028a6643212665d0a5c05300331017910ab205580209211a408b8235a08e08a66424c2157829923ffd096821e54497814d8309886804340a1a0d19be0671033a033dc0d500694068f0353c133e04e54273211000892088e0a01218080ac0041310f4884c11b1e07140d350612825802ff8201c92ca0c2504704533219090a2221ca425802ff841b4900e42a2015000a48052503732373d42468d8f06cb01b680dc00e3f038b023fd0ca0861242330198c24ac100508e085324533216d91ffc0fff42b108378425407a24527886750a80213c44af884c142ac8d8f06cb036781bae06ea037b037f80e0404d202b08868443460b965068221380aea8aef460b018400a628479331305b642f02126823821909092806650a6304704533216d90c848fff42b1086191b1e06da037f01c001c2e0e3f107f21584172c85240292817800bc608ff432822d78577c100511be84704533216d91ffe85620373037b8133c895f10ab236581b6e0dfe03810158442c00b96506821068109c20ff467ba337c0d00068d03498267c09ca84e6443f0180808f0a1250577a120041be2a5a08e08a6642db217800bc621250577a2a59123c049a11ff040142db21b280e1a84b208028a6642db219090a8a0a8f03348335841b40650471fa1c851b1e0d96037301b280e1a04ce44cf22e5909827f3e0a5c1942133c86e646e72363c0d9206e9109821bb009a410af04dba10e0ccbc10050b6c8d8e070b8104909822e5a0af018b510818843c2674178c577c1b980e286666080285b647ffa1588088a0b7f025802ff8133c86e646e72363c0d9206e403748367c0dd804c342690203cdc4416d91ffe85620c37018510e288d8f037f0385c0ac20b9642f1857682db2182433ea511224dc185628461142080284704533216d91ffe856206c701b680dd206fe03800385c09a4056105cb218240bc604c10577a104912be099e46e72373d0d920d960376037bc136e8a9642420247847fc16d90980097f10680b96825802ff8133c86e646e72363c0d9206e903760134826e410051c2e8e1e46c781b340dcc06cc312d0a6644df8144414cc864247ff082e50cdc0669066b01cf01d6c07ac03e7019413f861c860802847047ff081a440968455022b023dc08f8047d075b2102008f40a665049a14943694864247ffa15880e288715438b238b91b1e06c906cb0365c1c7e0e0e06d781c280ca0846c42cb0169415ec05ac16cd0a66432123ffd0ac404450fe2a36581b5e0719023621658165e060c0da522bd830dc0714438aa38b91b1e06c906cb81bf81c7e0d9f037601c900df00561021c82a5940a88a5f0258025780ca0862805ff8196109bc8b5f02748aee8533215080a88205240c70dcf0386989c902c029991ffc205e449b87ac853323ff840b489371d6d0a66424c1fc2853323ff8126e1f3a12bc446636908bfe137d0401423823ff808640866039e27ef8da54100508e08ffe100da10c810cc0867021a011f811fc073c440b07f251b2c06fd030602bd83694986e038a22bb9328a8d8f05ab01bb80ab4897e2e1d05b54320a18b00c5c0649430e8b7e846fa3ffd392299b9421f01ad50d6c844d43388339810dc0d0f0341011e108c663aa1ffc1cab46cb037bc0e2c10751009a6d283e747fed400a200d4e4d27f7c70f425784fbc1c583fbc860a04bf0184922328bff04db1c468533219090dcc8dcf46c7836580ddc0e17071f81c58ff8429990c849c5546cb0377c0e2c07210ff3a1b991b1e0e170fef2182812fc061245ff841b5388c8650452f1c808200a1339133c989c425f0257c1c3c8412436686cc8376837bc0e2c072138b7060c0feba3658e55c19090e2c0721030922ffc0ca0906d42219c7f84af8412820b04dd820a048382cf05b286cb01c34ada42999366a190a12bc26de38fe6f5e0e2c6d2a165e1f921b2c6dae08e08a66424d04258db5c1c510e2a8d8f03648672d0dd80bfe286b0a6643ff03ff80fc007e103a001d041d7c0ebf077b83d7c0f600f7e07bf81f440fa40fb703ee01f610fc485120fb1213b838340400453321ff81ffe84c40278827980f2a878a4f70021bc101c9f6e4220071ad19ee867c433ea337c0ce20ce60340035580d820690035481a8c3f000aa602af27de456fc19051ffe8b4f05a7040310c9285a03891053242daa19051ffe860605d70192516fc8bf6051f0173826c414c91ffc13d14fb39f4e82daa2edc175e157a19ee867c433ea7cf8f7ac269cf72c10010a6487fe07ffa7a280f2a89de09dc070683dc0080e421b02cbc3dc2053247ff07c7d15ae13d14f9f01141125e184c434021a0d19be0674035081aa00d6206b906a78610c354a05a142c898df846fa14c90b6a864143ff03ffd19ee867c466f819c40d000693035281b0419de06a906bb8610c354a05684324a17300a540b7e42fea1764175c04e649de0269c3dca403215ae7c7220c693e73a4f053242daa3ff81ffe93d14f7c04e2c08a0892f029b061310d0086814341a337c0ce20674067701a840d5006b106bb01a501a9e055e455fa610c354a05684d5821685261698e842ee81768134e139a19ee867c433ea337c0ce20ce60352833bc0d5206a30c2181579157e9aa5046fa16440aaa19c049858120420ac16d90be005ee172d1d973db10cde43392337c19cc0cf7034104e2c30986d021ffe8413021b07ae42e640401429921ff83d1c8a770284828583d12845043d1a1e791c6e8e3e433ea363c0d9a0ce606c701b640d4604124467811b108c007ca42c88abf8299217943d1c8a77029a029bc0a180a160228233dd0cf8867d466f819c419cc068d034981a940d820cef067f81a400d520d77035187a71133e84a60a44898f8320a1579157e9e9442200273d0c0c056c35ff08df49e8a610c27fc041542409a6982daa1321099284b6254f09bf3cfd053243ff01424142c07a34baf079e87ffa15880dfc070002b08aef82db23ffd0ac404c40f0d217940be005ee05cb2385d0e18870d470f2363c0d920d960366837b81c1e0e3706ef01bf00e020e360727036dc0dd40dfe039081b302ec805610597810010802853243ff03ffd39708ad70f12879040f1484d104ef821bc08a08cf7433e2337c0ce20cde036081aa4101c841302092713d097c044202b809d7853321ff83c66854002960297c388c9bd745ab031bc18fc862203e521644ebfc29990c848a9642928194120da945902d6073a5088604ed4333212f80c64156a0a64892e0c26263100d008681466f819c419ee0cf602209c6b829927835125c184c4c6201a010d028cdf0338833dc19ec1c6b456b84418238214c90ffc0fff42b1076450b201d970ecd816440f94906346cb036dc1b7e06e206ef837bc1bfc0702038481c840e4a0e4f0e5c2158415ae1dc842eb077740f1489df04378114119ee867c466f819c40d1a06a5036081a400d5204d00c2186f24389e98c5338104014533216d90c849dae054b214940ca0906d460f016b039d284430276a1255084a1b9402ad219010df8862438f704014533216d50b6c86424ddda76b8152c85250328241b5183c05ac0e74a1228088604ed43332178433c00495421282df90ab48b970e3d86fc8238229990a800a5e052f8711911fe938a0deba188808bc048942b8015c40c8086584dca21368097c275e14cc906346cb0393cecb424dc53342d5837ae8c1e052f818c8333429991ffe8562049b82cbc20c68d9606db836fc1bde0dfe038101c240e4205610e5c22b5c3aa804004299229990b6a8641432121ff81ffe8abf4350a1a890d469af2466f819c419cc09df029f014d419bc067a035281b040d520d77033e81e29101c9843021b06a940ad09c6b4324a17f50882865902d402db80ca09cfa0292863ac3d1c11c10a648a6642daa19090ffc1d3942a9017603a349bbb453b073a430c286504deba10d40a4a05b002d682a5911fe852c0244a1e8d08ba05080f3d04004299216d50ffc0fff4e9322db80aba86a1435126bc919be067104ef833780d4a06a906bb9b658df21be78200216d51ffe855d4350a1a8919be0671066f01a940d6806a930cd04004238214c914cc85b5432121ff81ffe855202ec06eed39d206504deba19440a4a05a602d682a5911fe8a4e0296012000f469cc60407210d830c2853e0e7d2337c19ee73ca0c8287fe035e01b040d8a0c0f0324a18c065fc16d50ffc0cee035401ac40d720bd742e701730e71c19090c940c1e02d6041b508862bbe080084704533219090ffc0fff432826f5d0ca2052502d682a5911fe8a4e0296012000f469cc60407210d8082a9c6b445706af908b2079e4311825782a2413fa0c8286704339219c419cc0d16069b01a080d86097608062192508c806300a0304704533272c032141ff81ffc14de0e5487d8837404ce82da22d9d340a8a5e052f9019836507268e2ac29991ffc066e03360fb68238219090b38059d0b650ffe0e4e83ed90b2c1f321ffc0b2e05978f8f8829040187ffa1a850d448cdf0338840190d520436159f0532455fa17982c4c9c1a44ef86e042aec695055fc100111be85b5442f0217c0e8414df38d70cdf0340184c826c92a683750377c1bde071638f30b964364870c85332305c14be1c70430924b2054b416440abc92a8162f1c3d14cd05b6438698ff830602bd8ce9414c9089c853d089b0b2f02cb01d910eac9626435a21ad519be067103560357c0b028639162f05b64ada0703c5cb43ff81cee075a388f06ca06e781c34080285b64ada18a28320a3ffd37ae85b2432c816780c9285fc15ad1c28382d0a6646f79a7b8299219050c3a0c3f0324a1480a1a41650ad8c305c14be13b20c3c19260a64892f0c2621a010d048cdf0673033dc0d4206720e0b0113930e09bf54553855e82d30cbf82d921678241c33790ce48cdf0673033dc0d04184c113d1adc0dad0d8f1b1d162646b725bad0cec0675382d0fff4b75a10d810dc5d0e08008429042b080e867b8347c08a0853909ad0a66432122ff809600612460b819410a4a0a96427510cf85fb06498238211b911bc84620487012390b4c16ca0b4c064a37af06da46dba363c1b2c06e60c23906382daa1a010d048683466f833980ce80d1f035b03478374e2dfa26160b7e45fb89ae8dd0a6e5108d06e8e08e08e174386a6e6937988d8f06cb02338085a06d606db823fd08b8237a08e08a664321236dc0e12072102d9219410b48108a452f08ff8de08401843f816a456fc14c91ffe8a3e02fe09af829923ffd0a3c63ba167e11e21c3c9b9a4366811a00d98104a17ee15a20800853242daa1ff81ffe87e003c52277c10de19e9022822df919ee867c466f819c419bc068d03480203909a00fff45fb825584d7438f9350c6e520b6c8642463fa190118ce06320cc60b96870ba38791b1e06cd036b01b30dc2410051c6e871e471f2363c1b2e06cd06c701ba00db2041242169050821c84dd8533212f40a58141608029ad30828846e820021ff81ffe9b5c42f4058990d6886b646b72337c19cc0676067b81aa01aec0d4e033a82039086c044d4db00610cdb1410050d940dcf038684148c4e44b1c35f4610c101c84360d52817f42b4415b4d7ec14c90b6a9b0c1fff053242daa190534dc0b7e455fa1a850d489af2466f819d00a7c06c10360018f90c7a861d062b8649830602bd830a46d182db46b8c200c373c0e1a6a9e0b6a8ffe07d701f645bf46310228419090c180af60c95816d10c28871649f2236580ca8536a0dda0ddf06f781c84365c8540052f98bf85332190909d89a83152d0a664321237bc0e2c0721054b218490a46662e0ca819420a648fff44ef821bc17ee0450467ba6c1033e414c90b6a8fff47df01f8c36183c5e0a6485b547ff03ffd1f5c07d90787a277c10de16eb022822df919ee867c45fb8337c0ce2068d034801340d3446a94324c337c354416d516fc86b4466f81aa0354a6b6a259237be1ffe99ac4228210d8ba643ffd0d4286a3466f833980d00067d0cd601141113e934b0437189387ff03dd9165e1f160c180af6030a262b50e28842c02168363c1b1c104a0ffc0fff467b81aa01aec044d42fe9a6b8216046e865f864982928a96857b0183030dc194533a505b647ff017c417be05ed07db21d941d1c07c505cb22bd8a2dc2bd80c18144e0c2908df47ff03ffd0ad08ad642b0216850d4c84710338833d8220c3ff81ddc8af6258d0400446fa3ff808f085a1434122bf819cc041528090b9644bf04cc8320a3ffd0ad08ca6159f08df4533219050ffc0ffe028a01454145c0e6603a881db00edc07a503d301ea81eae87ad03d703d7d0f6207b202390239c191c066e049b82bd8d3341b34085806d908dd052533170fff421b0113520de157a14cc8521031182a5914bc41b608028e37438f2363c1b2e0d8e070b81ba00824842d313905910abb06b4466f81a8455fc15b42b4417e82b442bf845b43ffd10de26be23f0053247ffa6825341c859002cb01ea10af41a4944ef014f814ec1a540cdca1575154c055633c105b54350a1a9119be0674035a01b002c4c063e431ea30f8972410010a648a6642daa3ff81ffe903d0d08a1a850d4486a34cdb067c119be06710673015580d4a0d5e06b301ad00d3006a9033e815800b54089f4228221dc087a0836043781e310b18858a43c1218300c5a0c5e05bf23cfd172e0c3e029604bd11b1e0dee038a02a590c26852102fd01e65159c8a1702bf04f88cdca15750aac67a614cc85110d050680423844bf0ada429991ece851305979a038845216b8976411c10be21063482ea36580e1205b44cfc0b6782da22d9d2092849402d7108a8a27192c85ff82e5925fc1856283814540c2b0fff4350a1a8d19be0ce60803219f4977410011ffe86b446b72337c0cec0cf7033a92ef82fe8ace820023ffd0d6886b546b72337c0ce20676067b833d80cea04410407210d8226c516c289c595a0b6a85d905d789ff82e7017344f7c16d90ddc0e1705cb21828cc1433dd0cfa8cdf067301ad00d4666e61ffc0fff435481ac80b422b3e10de17f63350299a2c4c2afe0cea92ed2c4d0fff4350a1a8d19be0ce6033e81141113e8436021f1006846fa63c87ffc2458091a162a097a052c31a1051214cd057a1fff0642457b06639194e06560320216d125521c760ca0860149f30e3f8309226d84cf411c114cc8642436d038fc11fe85300ca11861421b1878857b0513830ac18843284305c3284164cc6fc10051ffe856202228137909b8882f0873097e09db05b643212659832e01714030a21855172c8bff070ba1c351b1e0d96071b81c8418fe86600ca105b6438a21c551b1e06c9070b81bb0172c89b742ea04de83212655d0e288715438b2363c0d920d96071f81bb00e3a04de463fa2ffc0c6219420b6c8642430a218550c100bbf05ff831fd320e19422ec886da46c781c501c6e63e21ffe886f0a0ba5bacb994100508e08866021a0576821701ca0a2dc16d90c848fff42b1064b10e288715438b264141b1e06c906cb0385c1c7e0e0e038e82e590c808621287919160c8505b64707a1c250e148d8f06cb0365c1c2e071d071706470172c8bde032022e9c30ac17b00c12185208028aee42ba210902ad418553220941c46538385d320c19020b6c8642430a21855182c144445d3819410c808e3f46c78e3782db21c510e2c8d8f06cb0385c0e3a0b9643120640830a21855174e0bbf172d0642430a2190118fe86602ad506c90de50450444fa21b810fe11e2167e08af09070521152d052c152d087f05a7848e82daa19050ffc0fff4567a15a1167c0be705cf05fd8200216d50ffc0fff42bd015750aac0aa602aa8203930860436055fa15a10b982f5e14cc852104af02a591bdc8def46c7836581c2e0dcf0ada04cc8240112182002237d1ffe843604371012832822ffc26f414c90b6a87fe02948273d091c84e542d4189783732373d1b1e0d96070b838fc0e2c56e2167e2b3e080285b64306018510e28871646c7836581b1c0e1706e781339133c897e025f02e5912cc104a0b6c84ce44cf225f809602e5a176c303a0824895f133d04be0ab504004a0688df86cb01c5830a411c114cc85b6432123ffd0ac40714438aa363c0d9206da037f0385c1c7e06ec02b082e5915dc8bfe02d6816b0309450d60bb02dfa08008cf7433ea337c19cc0cde035186188407410012eb05d120e00870146c781b240e28070c039015b88965111984072610c16fc8436309d05560abb05b547ffa11412dd60cf7433e219f519be0671067301a940d5206a3055fa1575154c05550c2182df90b9815a20dcc133a11be96e20a6508ff42930650825684d68200a16d9094204a2132f05b54aca86418200211c10a648a6642db219091ffe8b8e05c782f9817dc0bef02fc017e4193c0c9f039f039fc0eb8075e03bc01eb80f780f9f03ef017000b880c97083e242100e288715438b238b91b1e06c906cb0365c1b1c06da037701c000dd80e0e06d781be02ec8177a42c8040f42fc297f2453b029dc165e0fbf450b815e80852085603cea203919bc8675466f819d819ee06a106b7058980ab8855202bb215d110ee0493044f223fd0a445dfa08008b2f02cb03efd0f928429042b0203919bc8672433aa337c19cc0676035f01b0c1adc5eda14cc97980be7a15002efc08df429923ffd165e0fbf42bd05e7d2dd6092e0497858982af411e20af45e7e0a648a66454b25f0114ee0532453323ffd165e0fbf450b815e80f3a979f42909799823823ffd0ac40b2f02cb03efd0f92857a0bda05e8447fc58982b5256c611be8532453323ffd09000522029201e750f128620043785e7d2dd6092e053f0589808f0863e49bd068082d2816b45b345bac08a09626033ea33980d462afe10de1e260a6489de04ef81e510f1284014533216582f108540026f21371105e0412425f011084ebc11c114cc8fff42b102a5909d88524047fa169409262d9a1ffe84350437813783c4c16d116ce903d0200a11c11ffe85620bb5a11e4092205a54236211b9117e042c082504014238223fd121c08de423621080828c11c12ec0299a14cc8937258d04992e2b0d961bdf0642463fa190118cc06340a7914e0846fa14c919bc8672466f8339819ee0682023c224b810fe227e0aa8157a0800868043412337c19cc0cf703390227d087c203a080088df429921ad10d6c8d6e466f833980cec0cf70341019d408f0880e4497010f044fc5cc524da16d6080088df4299216d52dee892e0b840227d0918043c048b0203919bc86704673a337c0ce20674068b81a841a2c0d360697013210992970a05bf217742af424d847fc2ff817bc185608e0864242ce016742d8c100508e0886709520e5f82daa2db8b7ec100119ee867d466f8339819bc068c035181579101c883e099104bc425401579157e84f50587050082002237d26f20478426421a01264c8cdf041f01a842af416d524da5b8211be8532435a21ad919be0ce6067b81a0808a0892e04978478829925b71125c092f2da70450467ba19f119be0671035281ad00d5205602d930400446fa4de408f084c8434024c9919be0837067b844e82daa1141282e0cf7433e219f519be06710673033780d4a068906bb81a30099290920985a4ff816dc12ba09e85aca1ffe95a90ae18acf87ffa18510c2a8c160304817e8288c56460a64892e043f089e829923ffd2cc2963442cf05a55125e086e0228233dd0cf88cdf033881a940d52056002b4a17e823f0589e2d204f4608c620fe2804113a0bd80bde172d0400446fa14c914cc8fff421b021bc2cde8cdf067b81a84271615cd4a01011e10a6c0681434121a0d0ce20ce6033a01a500ce40d1e04072267c139e84e54301020f80abc85e527cb0400446fa14c919bc0680068701a340d2606bc0407211e1087a092e029495da82db23ffd23f0162742fd058cc2ca0886f0b2a82e590c1215b40c2905b642e802ff80c28860c0f0308df429923ffd2c848cdf067b81aa008a0892e023c21a0d0ce80d4f02b01636846fa14c91ffe86800352811e10ac0092e0228219f10ce206a902b4a16782b7616d20a648fff4497821b808a08cf7433e2337c0ce206a50354815802b4456d030ac16d50bcc05e816fd0a7f4ae1814a8291c15a611be853242daa3ffd2c0004784497021f827168529067ba19f10cfc8cdf0338819d00d2606a5035a01b040d5206a002b0056a414fe95db426a02fdc09ca89cf45db0b7e82daa19051ffc0fff434021a090d068cdf0673019d00d4206a8035881ad81a9e056009e8a15a1194c05a145fb8165016fc85e6157f040042daa3ffd089c8436043782039133e04e5425c820f816fc85e80abd05681fff04004320a1ff81ffe886f0a11a267c09ca89cf425c81074181c865d091d0fff444fa4bb8a01419090b688b674aca019500b5a4e860b5a55f611be85324320a3ffd0b4004820324a14a853fc383d1b1e0e3f05332190909e8143942db22f7c0bda2e5a0b6a8641431f218f5187c061e05bf23158324c14c928c819060a648fff443701470167e045809071577432021c710e3a86c906cb01c2416ce85ac02d6811c12754190a0bea15820b688b6742d615248238229990b6c86424a0e02e590ca093620391a16d10d9a0499049b01b7447fc10010ce406b60407253a4952c4ee0a19c11c1123e046523970abf49738680866f8cf78533219092ab2154b4ab0a55a8258c85b442a30383d0c2a8d8f065394368238229990c848548024c824d80c2a88ff465393858238229992a8e8a664384a36580e3a05120c810a66460b016b00c2885b142a30279c0e1087094364836580e24071d0a7406408238229992a6a154002da22a38093209360320223fd20ee38de14cc86424707a1c251b1e0d96071f81c740ca0864042a3141c8533216d90c84952942a4016d11c1e8d8f071f81941194e0621271b05b6430a2185528380ba7288905a205332190927148650424c816b49ee411c114cc8642428c014680f3487b443d4a14400c4c04fc432021bc90d921c7214cc8a1e02880798847fa16b424ac100111be853247ffa147809b08d1f434821a450d248cdf0338833980cec0cde0352819f00cf006aa02b0011310ad4843d0240944582db238fd0e428d8f06cb038dc0e1a064043128b96884a05b582db219091ffe85620325030580c228ba70c0306230ca1140e16fd0a6643ff019b80cda1f8a0e3a1902080085b54320a3ffd08a08cf7433e219f519be06710673033780d000d0e034981a941aac06b4036081b140d2006a90346052e5087a080e425302639096c04e104d722f9ca38c237d0b6a864147ffa52a829448599059b815a517ee0b7e45d7012d8131c89a7139d053242daa190517ce05f402fb0273d14ce26be11be853242daa19051ffe9492425b0523516fc85150533828f817ee064942b42520c2b0416d5131c85ce05e78b7e82fe064982daa3ffd096c04c6290b05b547ffa12d8098a0b7e45fb84d8846fa14c90b6a8fff4303013a1096c04c605bf22fdc09b0851e029d011e10b520adf465fa162024742fdc5bf451b41ffe886f286704004215010a0407411c11ffe856202228243c21cc14a44e7c333c9bfc11c114cc8a8e024c824d8223288ff483b86e682382514c533416d90c848c1e0307144085ff82ff8a2241c3525f88d96024c824d89bec11c114cc871449ba2363c09320936036d08ff82cf0569820a880e82db21909182c0609032822e590e428d960e1b065042d2816b02d8c185128380c160ca10e3f0ca104b0137d0a5614ff08df4299211412716044e4497814e414ee04784a0121a01094c0cdf04c72347c09c2135a08008fff421b021b8a04c29990ffc04f41d7f05b6430a218550c1205fe172d0fff4437811410cfa8ce6034601325129c04a627ef13f319ef0cde034002039087811e2101c8cde466f833dc2804227e0ce4203a0ce21ab6080088df49c5810f4809419050ffc0fff421b012a4094c4c3a0ba018020b6a8cf7499782df919be1ad219bc06800830a10f0806419091c2e870d46c7836581c1e072127bb0d960e430d8f0e2304f40c290642438a238b91b1e0d97071f81c282212194216ce90761c7f04004200a237d08e08412447fa104c0900404a202011e211be853247ffa4f0c271604504497811e10d008683466f819d00d500d4f26c90fff467ba19f119be0671035281aa49b2414c910fc0529087f138b834624de519cc067d27170470432124e951b1e0e0f02da22d9d0b5813a84364836d80e404066088a06d2038093a2822281b440e0004440aed047047ffa158811fe86da46c781c181c1e05a50b690e0f0b69047046c721b291b1e0d96036b0383c1b6e08de480985b485cb21824308c4df0299411c10c8485a302d1023fd0ca086dd436687238533214380a5a141a0cd01926117e104a1b6e23fe125c087e113f0cdf0d7d0d174974933382d603058269c15d208e08642438a238b91b1e0d97036d038fc0e1440761ffe86b4435b2337c19cc06a806a701580567c339835b419091c1e870a46c78365c1c7e0e2e0328217f830ac3ffd0ac405ad022182d9d1c1e8d8f037f01c000ac22bba08b823fe0c848700499e870182002237d0a648fff4201010d8089c84504497024bc08828478467b219c4340c363c0d920e0f038a01c800b688b674309a16b00cac194211be8532423c224bc98b4100119ee867d466f8339819bc068c0407225b826443ffd0d008681481d2337c0ce20436067b833d80882113a1ffe8436022822b3d0cf886710d5308df47ffa345d0d188cdf067301a000cfa4b8e0ad08acf465305fd82daa3ffd16fc856005cf056882382385d0e1a8d8f06cb01b781b6e048911ff071446c78e178533219090e1a903c46cb019a819ae07210ca105b643770385c09da84c2172d080e421b0450833b0d6e8238236dc25c223fe19be1a0210dc114219be1a8619be06a1157d062d16fd0450443704788238229991bde0709054b212202da411c114cc86424328238fd0e468d8f036681b581bdc0e0f036e82a590b688488047fa124423741c591b2c373e09b2134619be337a080285b643ff03ff80822049c025081288094604a4072b01cb00e90074a03b703b780ee0077403ba83bb90ef2077a077ba1df81dfc0409040b8170c0b8a4a8a1b2c1c2625461a8609522dfa182e275a094c13260c18275e19be357a0a648a66432123ffd0ac4044502bd047dd0c940651093ca12000a4c05a402da21c210e1286c906cb0367c1b7c06ec06e78433c1d9c843a04ef821bc0912845e03b9213d011be8532488ca1794132e85f1042781e010b2844ae08e086424935847e022000b6742da216b40cac08ff483c061586c7871485e7817a85bf411c10bca123e4932a363c0db444860a6486414321236980dac06f10707816d1195e065402d1013f00ee4876a423082379109e05f103c02285c0b280620055fa1a850d488cdf033a01b040d8006494667863e853321909195c0656054b216d10df286cd1c2d0470453323ffd0ac40b674707a1c210e12870a470b2363c0d920d9606cb81b340db406e006f3037dc0dfc0700038181c140e340da706fb01c100e480daf071701be411fe856102a8847e0241685400248012480a5a046c42f8818d815dc8575460f81569163c857c42c18161032c429990c848a9646578148c0caa0cae0309a47e408d88505024aa11850b0a85f102bea18d815ce2c7e239811c209e8299a08e08a6647ffa1588224085e508a6a463c0b580b674707a1c210e12870a46c781b241b2c0d97036d01b800ddc0de606fb81bf80e00071a03930369c1bec0704038901c601b5e0e2e047fa15840aa2048a0298013d008e090ee48e4a247c119c055a0aeb046c4282811b9092a8ed74427821dc0be20c1602002237d0a648a6647ffa15880ccc861344eb031b90bf4060143b4226980a4209de052782b5c0ae884614627816380b0a859e08cc210d810dc04784340a1a090d0686710673019d00d280672068f02039133e096f09cb0fff4227233dd0cf88cdf033881a940d5205600ad304704533211e409e80a66432123ffd0ac4044508af2383d0e1087094385238591b1e06c906cb0365c0d9a06d1036a037980dfc07000389036bc1c5c06f902b08459422d60a9643320297c08882bba14cc8fff42b1014900c020c160c2704704533219090cca10ae054b21218236411c114cc864245b3a16d10cca090e024402a591bdc8def46c7836580da80de606d7842b82364237d08e085324533219091ffe8650471fa1c8d1b1e06cd036b0375c1c1e06dd05b3a16d12244848002d182438121e048803b922379109e04f402f8826dc0f008ece42ca0277c10de0abf4350a1a8d19be0ce60340019f408f0892e08a1047042d688ff83212445c0ca08e3f46c781b9888cc1244809c299909e8133214cc91084884a1c291c2c8d970366838b80df204f40533219090c2890e721df05ac16cf047045332440016ce85ae087da23fd13ce436614cc84f421d50cf742742337c349c11c10c848fff42b1016b80cc608ff436d2363c0e2207140300861183320a968238211e4217010cc16cf070946cb0373c266411c114cc8fff42b1012200a4805b4438421c290d920d970389038b80c0218560c8486da436ea363c0d9a0e0f038a01c8c16ce903e0c290a6644f390af84cf84e5832123ffd0ac404450707a1c210e148e1646c781b241b2e06cd071f8367c0dd80712071701be40ca08439215304704533219090b5c0494032822a591c7e8d8f1bdd0bff09b90642433282d5c0cc2050608d30a66432123ffd0ac40a9644db819900c02184e11be84704299236dc0e1208ff45b3a12000b4c04784294848e847fa36586dbc2f380bd22dfa099284c84200216d5129e04a80407225b85bf429990c848def039082a59195e19420b6c8e0f43852363c1b2e0e17071702e590b6c864245f702fbc309c1c511b1e1b6a1b1e383e08e08a664321214600a322a5a0c183cba0cfa8ce60d4704704533219091b6e0def0390823fd0ca08524052f8a968200a1b2882ac10010ffc0ef607bf080e882d241251b2c1b2a08028a66427a041251b2c0daf06e7841410858042d08250401446f211b9201c84ce420c01094209411c10c848db7038481c580e4208ff45b3a16d10c2885a40331865082888a668238240a0321410010d008682466f833981a2e06720264a1321093a203a08e085b64321214500f5407ae03d902e591c2e90220e1b04704321236390d948d8f06cb0383c1b6e072105b3a16d10b5805ad03282169047fc10011ffc077603dd080e848708ff823c220390d048ce60ce50a664288899e846fa1ff81ebe07d108f10e2e46cb870a82002237d19bc0680040721e941edc11e2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14191 18286 == neg 8 ||| pos 34 ||| neg 36 ||| neg 43 ||| neg 76 ||| neg 84 ||| pos 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 34 ||| neg 36 ||| neg 43 ||| neg 76 ||| neg 84 ||| pos 100 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14191 18286 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 7 (by decide))⟩, ⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 12 (by decide)), (sz.holeEC 15 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 7 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩, ⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 34 ||| neg 36 ||| neg 43 ||| neg 76 ||| neg 84 ||| pos 100 ||| neg 103)) (b8 : f 8 = true) (b34 : f 34 = false) (b36 : f 36 = true) (b43 : f 43 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b100 : f 100 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 68, 73, 87, 153, 169, 200, 207] := by
    by_contra hno
    have : (neg 8 ||| pos 34 ||| neg 36 ||| neg 43 ||| neg 76 ||| neg 84 ||| pos 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 68/2=34 by decide, show 68%2=0 by decide] at ek; simp [b34] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b34 : CertH5.Sinz.extAssign p w 34 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (34 : Nat) = CertH5.slot 33 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (33, true, false) (by decide)).mp ⟨i, (coord (q i) 33 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b34 b36 b43 b76 b84 b100 b103
