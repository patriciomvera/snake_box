import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 79791760605869319544422404)))))) (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42334217707533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863667727) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 114908697059469)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 46732801155093) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47832447049751) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84628054252196339615170568)) (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10671579275) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 52229017165851) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 103915460010125) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733)))) (.fork (.fork (leaf 99517816152213) (leaf 103915996881045)) (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575969) (leaf 12953575613)))) (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 51132727140421)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121510062301381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 121510062301325) (.fork (leaf 130306155323533) (leaf 130305886822541)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594172850320))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327672045637) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254343))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 103367511405016791359471638)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 119311307448473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490649)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))))) (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440393785) (.fork (leaf 66528305946681) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8255332459) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358772929) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4260103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 4243733)))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4342105) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4506065) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473305) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 98967723868206) (leaf 100067235512366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x28d91ffe581d449b81d081d740f160797a1e681e755dc211dc8a3647ff9604908b0047c039f01d701dbe877203bad77087ff960190f1807c003e081f281f2c87cd2c04144807c3c1530ab05199e146cd7bb6c0121d06bd0c23bdaffc8482074b554b87ff95fcd1cf6076603b823b980eec56f442d083ad9aede28da146c8fff2bf6a3edd0fbc07e1aee10a3647ff95f20afce8c3b2bb80ffa87ff95f501fee0ffb075303ed81ffe57d503f2b3d38afb684d5ad330a3644d703ffc231607826ac4d67482a652a8851b35de8146cd7712be684c64aa0b5d96146c85a1289001f98135d5cba1ffe0bff03aa83ee81ffc07fc451b226bcae00d7bd27890f0782d0817e07e7428d9170ed7782bd322e98174e0bff075703b9c1f740ffe08c583c1d135e570042fc813f8a23a0fce6aeb1544ab42428d9af468f2eaedb0a366bcfa3c781e775db20802d795420801d981dcc077608c5944740ed0d557aa1b0fff2bc403fdc1ff40fb607db828d9135e570047ff84d98aa38d2ab0fcb0a366aac95de8146c8b876bbca1750187607fe04d7944740fd0d51e48c5d5d187dfd770898cd765851b23ffc10de0e7b03a083a990eaa075804d7d76584d793c4ab80426bebb5426b81e6d3d5e1ffe0752076f03fbd1fec575c43a881db80f2c07d903ed01fe00ff4511dad7904006bac210280f1d5b86170cd74e45cb01f80aea451201f9f054c2ba7a168632ad4a1ea86c1001ae8c880f03a5144800e98918b2ac10e7eab9f21dc41f76118b078335cfd0add4472ab041f9aae6c87c207c30462c0ef8d12003e221686a8bd5cc10a98526b27aca14b00bf15c8eae5c8765ad9757296b9583e9a5ff4462c0bf35a46ae008fa6451b219d8ad86d6bead730a3647d335c240cec56c36b5f027bc09f004f6077d21ee10f5c849a2b86a14900a540cee0804b362c1cdc9cdd03624cf682b893f8109b055a80f4506782b83216889b9c15c423160efa424d027fca5ab4a9211de8fff2b6095b9d08b00480073d83ae80ee08ee7077715bcca23a1da20a98552203b5215c8add44f3d433c0462caaad5a46146c85a12b6c8eb687ff95b710f1c07960797a1e68a2400f1f6b6ea16861d4d4a3ea86d5b610eaa077299c10676ad7d0fff2b6a03a981dbf3382ad9c876e03ed03fd8aa90854cad7956c843b294480a4d6d52342d0a318a61794474213255526b5dd6b8851b219dab5c423bd09040742aa970a36427d56b888c5d686851b2462c09f35a46ab960b874653a3ffca2405698025c15a6d0ba40604030303b9c0ff88fce6b53157f81e0e85a1ab55569f623aa1b01aa444f11036093092b4a554889e2255ca459d87f0a80b33a8023175a421ffe0fb747d3a462eb1e43f690fe0870d3c5755feac850fff025c157f8ac840782427f15a1109b00f4f65ff55c987fb159783f243ffcad02567aace90ca747ff832d80eb0077503e8159087fdc1d540ee407cd03fe21684aa45572a146c8fff2b2f15435164c05a1059f82ce81d4c0edf07cb03e5c1fbc8fe7433b1591513de0f7a66e921b101bac06f0acb7075103b701f2aac6428d91ffe550d459301684167e0b3a075303b7c1f2c0fde47f3a19d80982097f25ff159110964051502692184015bcd83e97fd38f21ffe55c91e9f563b42d0958f0abaa550d43ecd5cd829655d0851b21e140f02077c077d83be81cfe0eb62aac154350cec0b2624db22cdc9c1c8a366b0e226ec09f056174527814a42130ce9c46dba78c50d8806ac66e9019e81adcfc1a0ef489fa2aae95638ac2c4bfe9c870a3644f79583c0ef2d5c96b03a443cf18c1360a5d2d3de2aa501b101bac06f0038055db83bcb57253c6286ac4356a19e819ee06b106bfd5cc851b33b288b8455572ae895758abae55896ae815560a6c2d58c02d094ab80cec4475436021b091b0e86c106c301b101bfc0ddf06db837581cdc10092aed213d813de04f803bd3576c99ee1de609b1576697fd3a721dec8ade9f53086e1df5086e1e0f08ef4241039fd0b43543610dc1e161d2e0ece03f0d59087fb558c856f4cd683244e96a6124f5b85c3a329d1ffe118b2add217500baa0cb6065b83ce81f7e0ffb43c2b557d2329560a170e8fff2ad422e98174e0eae077381e681f7407fc4783a46501f9c85a1084c821b8aa1e55139eb7558042a615620aab655a2478f4f5785c323ffc99c0852c03b301f080fb20fb645c703be9093405a12a86afcfd1b0e86c407370402672354be90b423bee0a54554a20130fff076f154807f7c3ffe95643ffc126e078e03cb03cbd1dde85a10437550d8200355f50815448e08008b8647ff9556c9eae852c0296814b80ecc0f1e03e101f641f6c8efa47d324fc40934556944278ac3454fc28d90c900676274b213d897a28b26054f280790c29356a1f7e11940fd1052929ef10988477a12081d2d54deaaa7548610dc3ada1d6c849a28b844f882d052fa87ff81f951f4e0fce03f201da00fd155021d5d54de1cdcd3dc1cdf0a366a9f83e9c1f9c07e403c801d30135c553ba6970a3644d7815c49395214623160a364991819da860410051ffe040e040f021bc0e7c0e8f0753a1d64aa54d12003a6a1686957c2b78146cd2d403a6b543510dc092f1cff525faa1b1099aa2705a0a6c3078142d0d361a9b0b54343f443ffc0ff80ffb07f7954103f2c3ffc1f2e8f9e03e9545d82b85365826c02b788a2a1ea60ad8536598495504461d81d600eea0f3a03e803efc0ffd308a23161e1611dc8a36465323ffca82854f1428001408140e0e8f076303e59a34e09ae297801920a5a4118b29db0ef787ff953751d5e075903ba01dd80fa20ffa68d383f6d263254734362039b82012056d2a6fb4a9632ac28d90ced4f32146c8fff2a68a1d500eac0771077303fdda34e07ec44d7815c288e44264a8a413190200a23bd1ffe54a84437810f010f40481039f01d081d2c0ea7447f152fd09fd4abe23160e7f424d152e8a2e43a7a194ed491436201bc01c740e3f073704491201205ac27520170519768ade228a8d87c0ce009a71d0f0fff2a2d152881dbe0f2f07db4f57aa47211601d74076628b901da9a92acecd4f18a1ab909fc0cfa08f38eb688c594ad90dacd2da0db106e803848391e7aa5469ca8ba52f02a43b52210a512ffe87574a9208008b866a31a14b414bc0a5f03ea32ffd09fc09fa027b014a01df487ae64cc015c0a8e686c41fb0151c83eb4361ea11c32990c5208be221482bed0d4a86a6433d033dc1a8e0d7606b78b5690cb286690c9b532a43b4b129ca54884f608c5d31283b103c5c0f854d861ffe0e7b074703a99a5e044a72952213fa620c13540a52052a0527010011ffe04b8026c150fca85a8458039f01d881dbe8806020291b9c0ed28570a59f040047ff82038101e086f073d83a381d4c8e86637381d39231605700306039f99394c623298c0e9f87ff950850e840eba078b83cbd0f0cc6e703c8a15c27b141c241c8f4d5608008b8647ff93d5d0a5a052e052f03a580ecc07c207db2201c171d3922080288ef451b23ffc0ad853ee422c0117011740e7b075d03b180ecc0770477301dd80ae4076a44d794ffca5623afa09b0060c043f8462c1d6c84fe023a21b590db086c1036301c880dd24624025f21284873d2fb6146c864804d7023b9194c8fff29eba14000a040a07074783e590ae452d22333a126a9db436dd0db886c403630391c3ac8c6247dff0a3647ff94f1d1d5e075903ba01f441ff48572033b03f6d8caa849a29db213609ec41eaa08008b8647ff94ed51274093b03a001d081d6e0f170797b48b80f0c8a36426c14bb4875884fea749040069b694ea1101e075424e52462c0bf21e314356219e80d00068298fd0fff29ca23ed90ae54d8aa4a09009439aa1cd91cdc87384360836180d880d8f036b0373c0dcc0d870723836ea45ed4a7c08008a3647ff92ff10ec40edf4403010140ae4067603b4b4dbca59e231842380126809fc52506309a1cd50e6c8e6e4737a1ce10d820d86036201b181b1e06d606e781b981b0e0e4711ac036ea99ed4b4d093546a61ffe086f039f03a581d4e875602b9145c474f4183010fe4f62a28552be0fa9534b43f234d30a69e52e6438f238fd0d8206c4036001c880e124624296fa2ab9149c4643453dbfbc82b6015c8a2e23f5a10dd400aa68087c469a2215b00ada07c667614f4688c593b28a2e24f5a0f8d10992995215b25f6d189088ea4f5604bda12f97dfe4c254250878c50d5886ae433d033e80d2406b10348124a40ef4d2a21dfd118b2992a293c093452ef0efd517229910192298cd4c7d10dc45461dfd4f46077f213f897fe84d8261707a4a5ff50c08f18a17d80d58867a0358835ee66bd4c39984ad2a645f352e18653213d809fc463844fd130951dfec99803bd278c50c5206ac4357219e819f40d6e06bd81af00c9ac637377f0fff07c303edd1f4e918b077da126810dc4c1d42b852a38527814a48cc34b8a149e109846dba1b101b0e0e47231246188477a329d168e05a49e050a568b8306c406c381005170e86e803848391e31a41b040d8c0722037481c2a7aa413625ef41d5a88fc8c628b8413608d8292d1989f0a36426c01d790c2a08960306021fc148c0c3748c5835991ace8cfa067f01a041a0c085f08a9040045c3214b40a5c0a5e03ee0201c171d10f2080288ef422e022e808e83ada146c8a469ec5118b1cff109867548db784370782851b23ffc10dd3d561ffe51200fcb45c17ec109ff88390648a53d4bfe90a30a3643060283a0eac1dc688e54941109e5254294a21f00a2400f87451b224bc10dc3bde0800d28c4205144801e3e8a364497821b8777c2e19a50a8b96289003f3d146c886e8d1d0a3645c3349e50b92075403b883eeca24007e644d7919890ad94472146cd268290d949aca4dc527047d3226bc0ae3495aa2404bfea02d04004407944803a641001081251201d9f0a3644d71498d2316086e1df7526048c5821b873f5497923173b2ea4b00a364437119890ae4092f1dfd057028b8a2e19171d13861e3c512003c8221ba31d428d9a48a893703a081d700f180f1e079b03ceca24009afa3030400451b22e19a452840a049d024ec0e800eb7078b01e380f32079c289003c7da4588be62613026bc23160eef68b501e19921ccb910d2b0a36449790b08777d4864a4360a36433b024bca44093f1077d311207d3544800fcc0fcf03bf34496860414b0a2403e9e146c854c28e40462ca414852c03a501d940f820fbb03f003d19983a84d602b845118477228d9194c89af033b147e50a040a0703e001f301f3e0ef76161278c50d5a8cf7034ac6c185c323299a3e0860103aa01dc40f50cbff42b64cac820034785101e0eaf20ff278c517cc05f90356312600cf4074e434001a080ae131fa08008b8668ea214b40a5c0a5e040382e381df4c2c245f3112f50ae110f2a3a0877403d531c0e8e4c12e097fe856c27b2114440ef2d14185854fac97ff51c343e08462c1deed125858551bf43b281dc4a34c8c62a37687e008c59467477dc2e19a36c85c808c594674783546988caa4c41051b2462c1df4067604d7946a497fe856c285c12ffa616d18500bf330b60ab33d32146c8b86423810b09a31e8be602e3019d80bf3331a146c8b8668c7a17240b940f3607dd81ff80c9042c2433b144800bf24f630fcd08a728c521d600eea0f3aa2430a3668bea24dc0e82075c078f026bca2fc854c2441a15b0a2e31a1aa23a1e42146cd16e429601d280eca078e04d7945d0a23a3e9e0a984c1d42b812ffa42853d6126924e2a0c9042c245f314495080088ef451b22e19194e840a024e024e81276049e04d7944801e3ec498230ca1e450d8806ce06db837580de00700038c838fc1cdc5138689c811f835d8097f28a00183010fe0cbb44c3a19780a1c0692452ba19e8edd532d051b5448851b423bd194e8518052bacd2d122e0670a0034c05985946194362036580d9c0db703708376c0de00df6038001c641c7e072c0737039e89362cc116602930a21a0428d90971448aa2403c7e0ced337e1f7f308a0a994466146c89af95b9511a146d0a364523451284d7cf598200228d9170c8fff0324019d80bf050e9449b812701274093b024f01d000e840eb7075d03c581e2e078e03cb03cbd0f32079a03ce03ce8a1fa849a87530a36687b83bbd09f4059804d74e43851b211c0135e057127f81365914764ff2426c01e1925108c1720d90731cc2cc2e19194c8fff2869a30ec0c3c0c3e065783abc0eb2077403bb03cec0fc007fa07fd2462c0f08849a051b226bc0ae33f86a1a08a3644d7cfc988c59430ca18c0a36686521d4685cc3ffca1800ea6285c8a3687ff81f28a1803e5a1ffe076e076fa28d9a02cd0b4424d039f80eb40ef704d7cc30851b213e03e58d0130ef508ef451b2329da10485000282014141d1c074803b103b1c0f1a0f8603e901df1a13a8b26059f016701f1e87c944d7815c683b5426d09ab359e146cd08407c7a26bc0ae2119425f8295e90f4284f604f7813e00c200f6f43d6a12c809a48ddf4378236180d8806c20e6e9020851b226be61e44c64a0fa0e7e03ad03bde618541e0a0ea8458073d83b1a618421bc0e7d30ce28ff406ea03c4d79283821d940f8330c2a092876103c601f340ae250682468b2e3d69c428d9164c0b3e02ce03e390f9097950b2e051fc2cc6861c4a41013d809f0061007b721eb1a0945053426c107903d0534950d880dd60378107900f408515025913f088c8c14aa80fc100111dc8a3666182116408b408b703ae01dc80ae24fca2468a2cf80b380ed643b63408c8c1089ef027c01d811d7ed031280fcfee85c3213600ebc94a924d924e1c0d6286b2433d033dc1a9e06a61fab04b58c09c13d809f809fb0c0795a3a1c2cd2583ac01dd40fa130c22f2a165c12bd25fd1300a30ea146c8f8704d7ccfa8477a329d9ffe8b4702d201d440edc079603ec81fe00ff45006256787e4a6e921b101c7e500108c58781824d016845bfd3ef821324fc30493810019f924fee420501e701e3e85f827f92166271c43bbd9b668b2625c6ad3ca7f483b3c1f9e0fa625ff4cfa85c3232990bf04fe045cb01878187c077427e43c15a7eca1d909f880efa66d9a2c9898770b0a146ccfcd4238013e80b304fd126a0080424504100111dc8459022d4665a428a1d699b668b2698814be10fcd0b2602cc0b4e9971e1e120b31111a971c1d320a141f37452bb1a88e6ec28d99ba486c406db837580de007000737042609f62879903ce019da7d4c28d921324c7427d4a24be7d5415c89ec43f6e9ec61e1211de8ca767c0a291c0a140a16050b825fc120e8cbb42468333c9f26cf73420022e190938093b03a003adc30b2187227cd040045c333e190938093b03a003adc0f0c84b202692184030b21872186f118b27b181d681df40e7e97db08ef451b2295d9c6e8515028b01978120e848427ba01e18125e4f630ef34f7027b42462c9ec63bea080088ee45c3224e812760740075b862c8858c462c9ec2c9ca666f8e7e83ad3337e67e41832656514b02166875a67658168499bf111e9e6c3f6a0ae53d1a0ae32b720ae1214297fd338209b1185a125e1e0a170ec62405572155912f68a768c4b0fff08c5c9b7a7a393ced1d1c076203e14f46878bcf3ba79da23bd120c050003e701f44146c867625ff4ee9851b219da785d3ce50a5315ea9e6e452a8ad7052a8af50a3645c3a329d1ffe0bff0302018180cb80cba03aa81dc80f3407cd07dd03ff80ff89319278a22958149e0529024d042618b828f07436d21b100d82070d0f1581fc109f44f1145f34585a7878462c783c47a4f18c28d90ced3a9608e04f0c056f45aa85f34a868477a329d9e008b4702d203b781e5c07da229002df914ac16fa146c8b866778214b00b980766078f01f000f8407dc07df13ba99d5e0efa44d7813ea74b53ba5126e0eba078b81e389d584ea68ad74ed6428001d181d8c078c03e093b6d89168a5622e0a1b101b0e07090723c6f4a76c03bdd093515ae146c84fa9d4f040145c3b3b350a600531076703e182668849a90cf0a364290cec98437075a8437077ca763a3abe4aa53afd1d1c076203e704c6674f428d910dc092f0ef91319275d21d040eb80f3699c14eb5275b211601dcd3a82985f3a9e9d668ee69d594ead422c0462c0eb4849a22453f3fa7501122d14ac45c143620361e23ad30b50a5315ba165f175e194e8e3f0737126a0892439ec1d7410b3456f45568593016849882118b0f1c3383e705c1001170c8fff0296014b40a5c0a5e03a483a580ec80766078f01f080fb20fb647dd03efc100e0b8e27362293c0a52049a084c23be90db48db7436081b101c1e0d870723939b99ce08b3b059b83ebd9ba5374215bc48929ca90fa642cc4e1da72f83e9927e24e1d42cc02c981df4ce60027f127b8855084d897b14c3b936b4e4d45931394c1df4ce5942944e24a72b02b788c8b39520ad8057220d787d48238016581f5ece3a0efa111d64cc538ed0a54137342d09391815bc46e788ad084f22360519a270d30bc23164e3f26f34ddd820022e19126f37968c73181a231738d60ad8057288ad4db31e3f0ca752674dd2a716224dc0e820ebb078f01de19bcc48d142d08790a6179386c9c38852c03b303be99c3a85a19c4141ae4804a39b9243cfcfe09fc086e20d74cfc89f8bd20a70a4e08820022e190938093a049d812781d7537869bcc4e092468b26d99c1c946d8c0d4e0b42d0816707e3c1df9166e1e0209fc3ada080288ef45c3b377d0820045c045d022ec1d740eb666f301da10b4208e7436b236b90d820d86038a81c880e280ade231c915f4193c8c9f476ba31bc469c062402c2a14f00edaa93c0bad05718e37049c049d024ec093c078e26cb0eefa6d99373c91a2cdd703bf21670257ccdd31f8f05a1059b878e10f008ade8ab30d87223ac947a23b87b8820022e191ffe0937024e024e81276049e03a003adc0f1c07960797a1e681e3ec3a9451b211c00b424d96427b013e01e1e886e267e3172d0a480cee9b17040045c3232991ffe054c26b32333c0ca84d83449b812701274093b024f01d001d6e078e03cb03cbd0f340a3642b8906c80f0ccd980777a13e8ee8411c09b2a04fe3abd0a36427b027bc09f007894787a14549b161cdd0e1dc3878653a1b011b0e86c10362037f81cdc100932c74d7f42b713405184e807a1ffe4d7b075303b7e6b3d35a49af0857193950a3642b892fb02166876e08c5923450eb48b3e02ce03b590ed8c559431c814720e341d540ee4057197db0b8766ae22e980eaa077203cd03ee89a4e857123b14d08a6aca15b899ff3406194ccd3e032ca35d90d788d7a433d033e819fc06b1033e01a289a948740075b90b384773351111ee076502b89342061d415c49a4ec9ca0872a0b4851b213ea2ebc28d9182e0509269c334d90edd349e1ffe0edf9a4f040045c3334c10938093b02b7128884773349d11ee07652468a462c0eb4859c2692076c82b892728f90512b267b432990ae249ca267f9340491a2c762059f1342098860c3a4358a1ac91acc867a067b833e81aec06a6035c019652fc68400447721164116e0ed64313181386532305c0c140659505a2213c473e439608009e86170d0ca6469da4c1834f421b80b430b0a1d9e074c07d34ce0856f451185c3a361c1b5e06e8037c0391c25a0cce864a4211b409680bd708ce248dc47342e1d1b0e06e8072384b41929085d6425a1021856f485185f3017e00bec4cce42d0912a41d9e074c9993490d97f50a36465321854186e8c17032ca18e4144f2ff6998c886e076781d301f4c0fcf03f303e1e5ff532750ad84cc143e003e7e648428d9194cccaa465703abc0ee80fcf624c026b81fb6887f0306132b0147c10b3468721a250cf40cfb034901a44f16c18542fc630de08008a3645c3332410a5a052e052f01d240fb8080707d331260135d115a0802c65f647a81b101b5e0dce03740391c8c324565423b225ed92912f8a98e40a3644d7931d83c6286ac4357219e819f40680034101a480d620688263f131f51f0ec498989f4c5b08014c7b076790b3a24c131e00ed324be9662075e21670ca6432c01d500ee3144a146c8ca644cb1312589304c68432c01d500ee209af8a250400451b278c50d5886ae433d033e80d000682034901a40135e4c5842010101010be4462146c89af2627825f898948a364306021fc147c131211dc8ca642808281c27fc1f160ed24d1e146c8ecf03a601f981f0e09ae97db06ac503786ae88c58e7e8767a15c4971e0b2e1dad0571971f0b86474b01d980f8007dc05c704fc4964b27ba1d1e075603a6a15c6428c2b7a4e542b7a28ad2696468d30a008ecc34025fcc338836b3305436c424da3105269a468c3f390ae43f6a146c89ae051b219d815bd2fb608028b874298014c40fb407de03eab21847d3c1b040d8c07220374cbf18477a329d120ec9b1451790cb06aaa966505bfa199872ca49b3143d06c046c721b041b1e0dcf03924bf1a253466289a49e3185b3066c851b219da5f6c491061bcb11897e28dcf4374a1b040d8c06c0036c242fa5f78b878597471b96ba8782c25f442cd1a1c86884345219e819f40cfe035881ab81af41e318a1510488c1b0a36433b017e0c0c52f611876077507df81ff826ce3d5a08008b8665dfa14b814bc076425c987a2a5e4afb71936a0b2e215421f590a4a441a96d50ca6454f234ed0d3ca01e433d033e80c280d7606b3137fa5d4b2ed99764876e03b881dd0971e05f80a3ac8d187a712e700bf02f7391a30b8649a492eb50b9005f826d113ff65d201fe85a752ba21ffe0ff707fd03b7c26ce3d3e1ffe4ba049ffb2e5a5cec3ffc973210c165c78ffa87ff83d3d1e9d2e3e0ff007fa08608f4e83fc04d240ff44d7a882886a4467b8343c859d2e350bf1272a970e850003b103c5c0f9c07d195b94ae42594123f40bf04b69027f01001146c8b86620d10b090a4a4b6d25b512b7896de4b70424e024e812760f1603c8a19da1f4d2be2468c2e19172f2bce170c85ca25792136a5adc27fc8834432221dd910550d880700038c839b8965c3d23256f10d0109b52cc209b02ef61623126e5475406d646d7236bd0d820d86036201b240d9806da036f0381c0e28072e039d0387c7ec0caeb4200a23bd170e8ca742d502dfd16dc05b60483a1148197688c617b824cdc830c0b1702c5010450bac84b6109d061583a343bb25764415836b21b650d820d8f039101cd21724213c960acb2465601009827f12c7c39ba843525760d8782d5073750d808d87436081b100e3c0b7f45b7016d811de8ca746db836f81cdc444d4483a32ed118c49c142b0073750d8086c1036b0389e002d2bdd0f32079c03ca228d90cec05f802ca917980f22cade4677033be56dd272e57552bd593972ba295e44af15eba4ae89eb94ae8a576a339c19dc0cef95ab4ade95d506c4030c4320a57392b103f5417e2468c17e08736c9cc95bf0bff03b901e680f9a0ffe95b9136690a1055902d54abf89b348518653b2b5c95aa8f1795850ca743e14ac2a567123f50a00076203e701f440bf12146109e4ac5428001d880f9c07d103e4a17e00b2b0c1a9582329e0bf0059591a348fd465db062073752a1517cc4abb42fc4a598200a23bd955c886f043b821ec0e7c0742074783a580eac075909b34a76a552a2ffc0eaa077203cd01f341f740ffe09b34a348200a2e1d9526852c0298014c40e94076503c701f041f0c07da07dd81f80952a13661f4f057209998aa782fc12a24951ec52a0fc94a6c03a603b3c1f9e07e607c3ca8683c831a1810dd127e2693133a93944a7d43b701e580f9407d903fc01fea428d29cd0e7c0742074783a580eac075990a3074d429d015c8899d29890a000762078b81f080f9c07d190a3057202e121c791c7e86c1036201b000e4407091f9fc4848200a2e1d945c4a34252c929490a60053124338fa785c3a329d0c420c4603f4312350ae526e294944a4e479b03cee5245292c9490ca3c0fcd4a3c1f9f093725208f1fa521a1d700f180f1e23434878a51ea3e990ae4446c089221b122ef528ee51c511b2373c3e1d0ae4446c92ff04fe251a83b3e428c15ca311c2e1d194e8604030303f390ae517860a984a2645ff81dc80f3407cd07dd03ffa428c1001170cca0d4205024dc0938093a049d812781d6e0f1603c701e640f380f3a03ca213f89426059594214a1124e98786844b45ed851b219d80a42757a08008a3645c3327b50a58052e052f01d901e3c07c003ee03ef81f7e0b8e07d7b27e909ec067602cabd20a4f71272109b007a2430a910511a8e86a4433d033dc0d620d774031084f89c349d445c3a329d18760622062381dd40fa007fe07f7228d90cec0595086087be08e368f5647bfa13d809f007b64232917953de6c66a1bdd49d091a304d82191073764e45272c7ae83d722428a16543b6416543e441d501d5f0b0211deb471216130bd0877604755b9d89078477a329d0cb40b562221a2db8120e850e8c2323aa7a4745df0e2904fe0f0512be3c7148fe247eb2898232847689c3c1e48477a36dc1bac06f0038001c641c7e072c1abe090782e0a16b0988c1530146c864804d7012e092e60ade24c1215646c4638e524cc213f89219255e11dec98e4362036dc1c7e0e6e08048fd800b82c49a7e23040145c3a361c0e120e472312116d80aac8aae5f88a14f014f511e292fe497e62d50fdba2d507c5a2d501fb00ed2497708c5916308b743bfa149c452d026c114443d2415b00ae4493e24af2d88c92d407ec03b483f6e428c100192c038e5242222018080a490b2105903c12316217e194c8658302b0ca664ab1256192a4865803b8c95783f649408c0a48448653232bc0ee8146d5abd49406421917890d62867a06871250c2166918b20f3075aa0e984be83740391c3ac8c62483a70a36427f08c5e428c1da40f8b21460a50052a0804a1cd51cdc86c103620373c1b0e0e47248d0d88c925c492803b4c851a28a87a496af21ae18c480cfa230b4706a45c84768200223b99088c23d022d022d83ac8c624230b025ed0ebc89571f82062cc3b042e19194c8c070952a1ac58c48067a230b025ed0d2807a844ab8225a41dd16e051b523d6479c2e190d008681433d033e80d580d7606b30187118748c16030490624839c14a20e6c14a020128735473721ce10d8206c406c7c3a086c3b0e163a1423bd91c248e7436b236bd212486c1036201cd420124623224d319c823b211d5480a319c6311b0e161a0c1b691b6c8dba4360836181b1e06d6070781b500e0c0738023b211d52012462322d5b19ca448a339c0a501009439aa39b90e7086c103620363c0dac0d8706dd02b78170c8ca6645c21878187c0caf783f4624023b3185812f690488c21040044773229d08b2045a045b022dc08f8075c03b281dc4100c0405023c105c523161cdd0eb50a364653322890cb009af8e790a3644d7489e851b213ea305428d990a2878c03e091bb539ba0476577b1120886824795022f37fe82b94481851b31bf908e0470e056f121d490c0875c03c603cd8135e487e4427921164414791232fd21fc8d0c45158ac7467621cb4850243d31a19213321e6863521e28d1b1f1e0f20c515043745638200a28d9170e8530029881d940f820fbb04d78819c8cec486507d3b21400faa886e90c30a36487291a8d092b139a0ae514da146c8b86465331f1990ac86010301019600ee209af8ca50a3644d7120e090744843084cc680851b22918194c90b3468721a298394067a067f01ac41af47ae6148c17e38bc508ee465321404140e0f8742b901f152132d2920c2a13361d9e886e9003054c020031ff9109e042a021692004102c8679467b219f10cfc867a067b833e819fc0d2e035881a540d3206bc06af013f811dc88ef451b22e19194cc802428081408140c0a072360a13608584aaf21a388a5ac838a41920483b120808ec847547b721eb108bc08cf0236027b882ec04ec5f9387c8898ec50a8477211f009fd1d62080088ee45c3317988fba8459022d022d8116e047c04030101408f004fe20890819c0aa285504543017350d5886ae433d033e81a6c06a5035881af00a72931d061d2187145bcfdde11dc8a36465330c690a020a06032b02918170cc68d23e6219e80d5846a3434f233e81acd1f2a146c85218bfb0c3a430e218489c5d1ee8859c467c8f58c7b1051b214848f769cdd4437112281d9ec39b0ed347b48e370d0e4344219e819f40d3b035746a38e6ea21b8891519b2170c8ca64300818080cb11ce209fc474223c5a1d840f9847a542acb623851b21f158a8086c406d7811d908ea845e23cc11e540cec479022d90f8782d51066d3bf0170a146c89ef027c03db920401eb21f1ca8004b318118876161f22146c8b86465331d588ecc8601030103018180e077102e282e3c0fcc8c3660f39188c83cc86b14359235991fbe867a067b833e80cec0d26035081ae08eda45aa0fd90559026c01ea16ae2c61d2215a2bd864fd1d60146c9806052345b9833ca19f10cfca071433d033e819fc06b1035e0357a284c10018e6823ba080088ee639e11cdd8e684730216124650863c474a436211502396428d91b5e0476423aa13603e1484f804638f3e8477a1b0128a8926943608124177942e19194c8601030101dc63294100111dcc71b422c81168116c08b78dad431e086091cac867684d80f493f3722a021b101b5e06e403740399808ecc719624121b691b7486c106c781c780e70791e146c86763e6b040145c3b074909b2108b226fa19450b9c05f004bd220d84ab428d9170c8ca6430f030f8195e07740290c70486b30424c3d5451b4327415b00ae0057107edb19147e7c32998dcc84f6237ba32bc146c86768b9f0a3644d782b7a378c1e301f0ec4810f8b0a365f89028d98dd8892f1def0a3648c5819d813f4420f0ef505728ad704004477319a50ad846a5442791b4d08b2045a045b022dc08f8075c03b281dc40ee808060202811e20b8c28d98d5c46be47cf83bdd135e11a7442f019e50cfc8f87433d033f80ae406b106af01f150ced1abe0f409358044b04ce851b226bc8caa0a366353119d821ca0a460859a1df91a1c8572033d03bf90d62f87a3c762e1a146c8b864653218040c040f0644d7917a08d3d19d88d3c28d9135d1a868c182e1a204637fa080088ee6348a116408b4047c03b881dd00eb490991fc783b3d7f1885720342b08ac3b4c28d97e26468444978784833ca19f90cf40cfe069d81ac41abca3de0f2085720f250a3648c583bdc148c10b3468721a210d14867a067d033f80d6206ae06bd1eca833ca19f10cfca05d433d033e819fc06b1035e03578f64c3e1d88241f160d82389e8c74466648c58ef7918c466482b8c370851b2148632b5197d0d880d878ca30700071f844910b8288ef4653b107522a0867238c7465448c58784851b2fc4a32845f8c61b511d621f428d923160efb04d7842648c8c0efe632281df90ae27cd60ae116e67e6e462489c5040146c381ba00e120e47210a810458c4845e312f5118b0ef10ade3e5309f71ded0a36460b0283d3af42ab90aacc62f420e02f1e23c410058c5604bc4213041185c3b1890155c8556425e229ec0be2175a4fa22e1e7ec086c406c3c17f82ba01368086d1102146c851c051d917689d34361c0dd00e4704bdb0d0c25f413e451b41dc80eea4026118c1232080284755343810904b7c154185ee815e8ba046014269075a459f45e786532327d193cbf1d43133c0685c321710150c43930aa104004697034ec0d6206b406b7015450aa0c5dc030e2327d247e12360567815a085fc205a0c2a04cd498821a5523d84c76874230da8ba43b5a0ab317760964051513cd04260aad056d7c3d1e2b43872436c2e141c262d842b7e207415b8150e1542080084c4420a8986893ba1898189e1e24090711eba2e8015ba2bec15b8f94c3abc0ee82d5e4907878484fd9079920128735439c21b041b1e06d606dd448284370e7f8477a329d1b6e0e3f084c22d1c0b4816fa09fd151e88e442ce0c4c05093c27040145c3a2ab97e86155a8b0c85008b5505aa02e121c790d820722890938b60803131922cda14a40a540a4e026c114a88a5a87a943aa81dc80f3407cd07dd03ff89b4515e90f9a0ffe22c6214a40a540a4e026c114a88a5a87a943aa81dc80f340fba26d1457a45ff81d540ee4079a07dd4508a2ab10b38200a361c0dd0070904bda1559155c8426508b0c9f43130313d3e3c23bd194ec56e45a3816908ae2452a45bf214a22a2c2958149e45450b7d456b4527914bc84c42e1d8a5ac53f429402fdc17f6fce2093404fe08eb078d079703cdc0f3c079243bc23c398a8084fe026c1e449c47016508a9a30ea1a1c86884345219e819f40cfe035881ab81af5142a469c0c9e46b7219e80d580d768a1344a683cd05728a89443f1c7f448a22a021b100e1313e61cdd14c28930c48a0804a1cd51cdc86c103620383c1c8f11fa0aa88e0f4384a1b040d8807350804c44d836d312886dbd122a28d41a218a1843f211de8ca745a3816901e5c07f907fb03f5916fe8572038f238fd0d8206c4036001c8a28b51298889abf37036201c26240c28d98a2286760bf1937e851b224b8216693654344233e80d5c78c61874c4fa194d0a3646532291821668d0e434421a290cf40cfa067f01ac40d5c0d7a061d313a890cc391e240c100511de881f020801170117408ff077383bb80ed48eb642b9027fc2812239e170c861c461d218449c5c23b90d5c8cfa0344448ea245c4988200312485c341005170e8daf06e701ba01c8e0e6620e928c5908ea85d6432921360178c097a4212013c44b7c3ffc897e8937078b83cbd0f340f3a03c8a3bbd0bf00f1f42b90168410dc04fe896144af0f18a3ffc1e3c07c207db23ee81f7e07d4477d217e009fc0fa642b9021b8894d12621ffe1e3162548fb686c3838b839ba2d1a1df485f8884705280295040250e6a8e6e436081b101c1f10f60b54053a02e122ab9262438fe0b6c0b6e83c305721f9b91135891406c40384c47e8296814b814bc080788e9109411f705aa029d0b06a23aa361d24d286c406db839b87f0244920a74146a45f509fb83610b87623a89f4408028b8745572155914ec0a771fb285d683eb211a1c0451088200d1154231711be1a1c9dcf433d1dc6851b23be90ced11a27e7e857206c3a1b12226c28d9125c10b3468721a290cf40cfe069d81ac41af40a9f07d32fcfd1b0e86c4221001f510ae5113688781f52887807d46224a10050ae4444d43620361e211436dc1c7e0e6e20f2912482fc0fa682fc1079a154428d909f405f87a410ca7471f839b8c2f440e90d880709210a9d64851b212e0885686a04351235190cf40cfa067f0347c1a8e0d1706939105012fc060c043fc2978306021fc55dc2d380c4c4425496a0af7860b02d3855d416847d3410c808681046194c8c3a60e0a137a0e71150824d04f15fabc1c791c7e86c1036201b681b5f0d06112c06150ad50fff078b01f0087363e5a08008a3645c330ffd0a5a052e03e0015451a76867a06bb04c74135c0ca661d4129f820022e191ffe43a7449b812701274093b024f01d081d6e0eba078b03c5c0f1c07960797a1e681e7443e8426a8426409b10eaa146c89af21d590ec90cf0109902908329923160eef424d0168883ba86c406db81c000e320e3f073710c4d0d808d8e619101b041b1e0f26439881c9014cc108b02a8a492d0ca28652469da8079182c0c6f1f8c819e80f12869806bb0275d19ae19660db48db746dd21b040d880d8f03988391c0e710b92146c86760493828d9300c1d5e04978eef827f43a98ed8878688c58eef916da01e87ff90e6c1dbe0f96051b226ba18cc4840358c1b581b750d06146c8a3f0974131d8477228d9194cc38442808281c135e0a4669490b86469da1a791a7c867a067d033ec0d580d66035c81735240e187285509020499510098200223b9863c8458022c81168116c08b7039f01d700ec4076503b701dc80eea08060202811e086dc8470051b226be042428d90eb4849a027f0229c135e43574427873750d808d87436081b101c3c0e6e0804819d80c3042e202a8a29981dac8b3e863f0a3645c3305c5167c059c076b21db114cc067621a302a790a88434802e6a8a152034182456d44a86146cc2e2429043148200b07405c3c2cfa0f44100511de8475423b28fea0ef5077555e441c5863108ef46db837580de00700038c838e81c7e072c219430cac120e8a2f3dff08ef423f01431e37c329d83988b7f432d0146083a816c61b0e932a86190e1f02bb3f60851b226bc85d810e5084cc3069033c2f2953781b100e320e3f862742d5170d04014477a737485e83471023aa8fe9fb3c1b011b1c86c106c781cc40e490b9221668d0e4344219e819f40d3b035881ab947bc2e1919ec867e467b833f80d480d5e85e7040042a8a810c2a8416894b5d08002e6c1001170c855142a82299c0a690b0e40e28c160653219f156f4a05d467d0184509ac167821170782170c8ca6469da1a79403c867a067d01ab01aec0d66061d21824182c7ce61a76869e469f219e819f40cfb0356035d81acc06b9064f30b11170c8ca642f3018e0426e186682dc1736150f0b0668e2fbf2150c4132080088ee451b23ffc080c080e0407821bc08700439021d023e81cf60741074701d280ea20ea643aa81d6008040404023c826ba153cd1c5f7d428d909700927210702918146cc274214a22c9842fe074c42d082cdc1cfc8750427d3bea82622261d141c1292846c854c2147213f81cfc859884230a3648c5839f984ec9009439aa39b90e70aef6036081b101b1e075042ca81b581b74047653439066c0e8a8e9f44f78603c30005f8a68e2426c7df504d80743307f43c24c198033d0c0790d6241aa080288ef451b2329d55e441c515379077552d634710362011d908ea890760c9037581bb606f006fb01c641c7e0e6e08a830670123e08d6024801d150e888a574208a2dfd13dc0666050f28fe9106c0418065da916d0ac204c94337031bc0980c23d051d15a8834c21a650cf40cf7035881ab41aee7b2a0e98c20c6114a19e013fc118b073f2217d8366068143a7233e81accf87a8434118b073f2217d09fc06804340b07f90cf40cfa026c01ab01aec0d6608750e86851b27ca40a42092f20fc8e7e85c3afef117f60bc7155d04f60efcaa1290ab4213c840811184341234190cf40cfe0356035d81ace7b2a263a8d76433d01a0888c41848150c15aa83cc39fa146c85091f942305cddf414a020128735473721ce15dec06c103620363c0dac0d8706dd011d98338268720cd8c805f865066c23b427fdfaa4d1c5d224fe042e0c30e90c38860a219541ce120f065160ed865284633f6786c38737553e42e1d194e8c5f03170175918fc32ee27cc79420a18295e7e0825ee0dd106760c1830de12cc09677e011cc1194f2ef62013417d45179ddd8687306410cf4060939910c27560306da46dba1b040d89067e080088ee45c3214b814bc07640613818710d62867a06870351c11f685b40ad305727ea9106d49204196a0ce0476843fa8868804a1cd51cdc8738577b01b040d880d8f036b0361c1b74047660ce1066c08bce0d61b9e07310723a962932c88ef8477a7b08118c241e20da92403c25040045c3224e8127676ca52d6417408eb0b86468721a210cf40cfa035881ab8f68418442e6c1b101b0e737611de8b5605bfa2db8120e88c61a362dd486d781c25fb2423bd194e8db7071f839b8120e92d516ff0b8660b784de8477a235c22f88b6a146c89ae82cf0bb6137f0b86465323279193e8baf0eff219a030cc8c610970415d4673840251cdcaef6036201db146b0efaa146cc1120290904f1146c8ca6433b08d3d4f8ea39f432a077193b8a04d8033d01d791aec0c26060b843457e8e06b246b3233dc19f40d16069b81ae00a728c9f443f8a12809484a2e146c8b864653219d8469ea7c751cfa19503b8c9dc5026c019e80ebc8d7606130305c21a2a01e1fa381ac91acc8ed6467b833e81a2c06b8064fa3279509405e8063b83afd09480a9e03b024a351d9e9020443f81b100ed285727ec10b8642e202eb809700ade2001a4264804e40d00767a15c80ed293ca0304830e90d6286b246b3219e819ee0cfa034601a600d4c0681206908c6108e0085f0c03103c068e23efc42ff40ec826c01d79112c087f08a90a365a388a5ac08ec8475606c83afd81b40ed65fb92119018de2b79423681d81467c84ec428804b0862b8afb8200ae135271e06c115bca373c084825ee146c8521247f0a3645c32329d1ffe054c2043228ec81488532029a82edc0bb005da053383b59187487694358a1ac90b54067a067b835d81a5e0d56035f01384169e0cc608c583afd20e6875a42328333c08ec86d646d721b041b0c0735038a032ed18cc161a146cc089027d027bc09f0075a43b023afd4456a358426d01b100c140c3a43592359919ee0cfa035301a7825420a9e476b302280ed285aa8083055980cd408742384084a037875aa04181d6910bcfe3e170c8470091f901bc426c9f9a0ee1087ed3e5204d8064fa32790ebc8baf088a21ac50cf4068c034a022588f2d01810ab20609061d23599114e0cfa034f02a790c30054202bb21db11c3eb05d3f110769602883b5980ae86b2467b81a98245a862a15f70b864653241c00c388c3a4613bf7685c3a16a8808286c406c3836bc1c8e0e660890a7b087a4605d64845818b80ca28c7e4ee708ef46db838fc16fe85b2201b841c023a81ea12015075e8477a1ac51acc867a067d034fc1a8e069e0557841a4153c875e42a1013600ed8b471253108ef44278fdfd1acc8cfa034281a787f18075a4437073751d9e86c046c3a15450aa086c10362014c80a6a0a67036b0389c0e3c0db7076b21da50b540b7f42a101db116dc0907446302c1d162e239e146cbfae1fe5a1b101b0e0daf03740391c1ccc3fbc0767a19d87fce3fce1fe7a13600ebc860a061d21ac51acc867a067d034fc1a8e06b80557822590a5c182414ce124b461d21ac91acc8cf7067d01a840d3c0a9e442f01d6910fe0476423aa2af90b4c05c242a101c790ed886c1036d240594b121fb851b28d6009f41d6a1b6e0e3f07370fd80224885c1476b216987f0207694304829bc0af886a5499786a68200a2e1d1b0e06e803848391c0bac946345fb815590a9205f10208a10704bd41005146c884f1fce83b3d10dc0434021901d6908228d8743620fd800cec04fa091f8fcf076b4fe3d39ba8d874934a1b101b6e0e6e1fb0044911dacbf81029a81da53e7449360eb4bf8c484cbf8a851b21484238c1a110d0a8686433d033e819f606ac06b3034f947bc23bd7e58329e0c388c3a4838018240ed285720767a82d0184e41ce175e0659457daab586bb4100511dea3ff11ea28f740d880475423b236dc118c04640483a2358208c1524208cfcfc08ec84754463388b8477a329d1b6e0e3f0737044910b828b5605abbf2a9f9fbf54863b015102c4c23bd281213fb1f9d211d908ea86c406db838fc224885c1424481240483c32990ca80c170bd5861a8547815200bac8a7b0823040142188219c208c313c7e52327e1c8e0e667e4d05d64477a329d0e448e47436081b100e3c0db70737044910b8285ad02d604494483c4620950c305c262431ec2e6c2e1d7e3c23d4432921559155c8bdf02f105d689c88b8785c323279193e8c7625ad0b874653a19080c8005d643168cbb851b224bc7834fc381dfe85960fdd059405978780874fa1d410e8887454314818f0326c46283c5c1dea08028b87425a812d04976175a170e894e04a7b49f9d2202b78146c86761e0f215e87db23ef1478b03e1d7db41f2208008a3645c32fb810938093a049d812780e800eb703cc81e701e3e879442ca875790a407526146cbd225f6e026b9f5fc3e990b2a3ebe0b2af48a080288ef4653ab1185dec23aa1e91a1b591b5e86c1036201b681b7e0715073b8387c1c7e11504483a11b016dc186905bfa249916ac3e3b197704014477af6647cb00907436d236d91b6e86dc46dd21b041b0c06c403630363c1b3c06d606e7837f81c3c071e036a0377c1bf4071c06c38375c0e700476423aaf48c08ca04641eb90f5d02064041153ab010887d14bbe902d502dfd0b84b61f052ba7c607d18859503a801db1f38c3b3c0e98ea0a7cf207e247e3a3d790f72863c1f318295d194c8ca75ba227ca40a1a064c465da3138199ed3b20b2a075003b601ec50fd4be631f380dd3052bc50383d34329d0c303e63052baf9680a1a0456065da15d80b82940e0338013503d3428d96f78051a5b0f8333c16feb4ed42d30283df0fc295d131c25de08028ca7424687b090d8806e106fb0387c1c7e0e6e073d045417b6c355542830291c7c5cac4611d5011b016dc3d23449322dfd0dac8b560360832ed0e2a3e350f812113408aa041142323e3185c3a321819cc85ee0b250b8742eb229fcfa84f5c87ae83e124eeea14280a1a0ccf13e5a16987c4407e25f0f8f5e82ca81fa90f62be1b061d21871182c9f6e194c86b14359219e819ee0d76035f01965182cbffe11dc8a3646532f7850b2a075003b601fa90c180c3a4358a1ac91acc867a067b833e81a1c0d1f06bb034581a4c06a1047da1104098884c544bf218547bd80a1e43d8a197816ac0946032ca2dfd144e05b250d1040045c3226ec7866bd5542d302ed8157c882f02a7046642524100111dc8b86476781d300fc48fc74306030e90d6286b2433d033dc1a1c0d1f06bb034981a6e06a1047da1104098884c544bf2f70d786685a6055f220bc176e14e2146c8ca6450f23d790cbc0b5604a30196516fe92440513818e40b649d5208028b874653a16a87866373b13ce29f2d16fe847542868199016dc06d646d721b610d820d86036301c440e440dc7038a01ba40af20b065a74a20dc0a7c7b7a11de8a36451d813e013de0c961eb80241d3d8486c40370837d81c3e0e3f0737039e822a0bd8142d50f0cc16fe8f5e45b7016543d8cd555148e3d774eeea14281ebc8f5742ca8235c6b501ec67a903d721eb3a3f3d0b2a1fda0fcc85950fe906da46dba1b040d8806d6023b2119408c810321eaf0ca64653a7b096aaa86c4052381b841bec0e1f071f839b81cf411505ea40f5550b2a0f5e5ea887e286532329d0f6287ea5e19a285c0c1805a6065da30e9199e06b1494386b28653a8ea808d80b6e1e91a2dfd124c86d646d722d580d820d86065da28790de40dee038281c540d9006f5023287c0908028b874226811540822bd274643813d50b248ce645ef0a9684dd048e9129c058109d3106708033c250c033d0d820022e19194c852d029701f000fb80fa6454f280791a76869e469f219e819f40cfb06bb035980d72710a08008b8646532f13179ea852d029701f000fb80a9e469da1a791a7c867a067d033ec1aec0d66035c8327d193c9319100f270fc61d423b9146c8ca65e37214040a040a0703a301f30135c3c9c5e65a15640b543c530200a23bd120e86da46db236dd0d820d86036201b580e3c0ddf038e0361c08ec847545bfa1190119e04114819011b80f90b7c85b0f8ca890c206376080288ef43e2af2e0120e86da46dba1b040d8806d606c3811d908ea84640208a40c808dc0f6e5a3f87c8830c07b096aaa86c40523814280dc20e1f073d045413bba9e4205b783279693c0c6f1954a339908d810e743080d6a0111e0f6e42bb231dc113c11e30f41362342ac816a879189ec253ce21b10148e0dd60378038fc0e580b7f45b707bfc65441f22080288ef4483a1b691b6c8db7436e21b041b0c06c4036301b580e3c0ddf038e0361c1bae0476423aa2dfd12fe04640208a11b80844042403e42d87c09a2ca8a6c3e295e11de8a364653af15108ca0476436b236bd0d8206c4036d01cd4120ebc3345ab032ed199e3c5a43b8826b90bfc28d9135c0b8650bfa84d90b888e7e2632f13e3d84a79c4362014353e5c100142fe880665cd0a3647c381f981f4c0ecf1e2203d79135ccf4211de8a364232811d90dac8daf436081b100db40735070f84541120ebc3342d5026b87862acb24f968a174f390b864653aefa46aaa87e2450b8790819768c9e466789d390b8884da170c8ca6430f030f8195e0eaf03ba3c1585c32329974be3c14430f030f8195e0eaf169d051b464bc1001170cbafb1e04212701274093b024f01d001e2c0799169e1d5e851b226b9e02c18e4920c1001170c8ca65d8d0ef9065123bec4296814b80fb80fa643eb23ebd153c9800069da34f91874867a067d835d80d720c9f464f232f8eafccaa53030234e46b30ae708a827e2525d4918148bb040145c3a329d588c2ef61dd4045413bae1df40362036bc0dd00476423aa237808dc24054208a1b69082408c7041b01b040e3c05c242e0a16980b6c0cbb432f019980b580a575ab88287c56563bac1ddb83d790f728fc64314846485ae88bae0bad0400508d22cb80fd2a9d70306021fc102c90e509ab8112022a41001170c8a5e1ab587d482002100511de8b865d8da1b040dac0dcf06ff01c341c5e071e023b211d508bc08cf02360237808dc090746db236dd0db88d86036201b180dcc0706038b0361c0e24070c0208a15e0082408c7020c020dc106c3b7a42968297c1f4c87d643d722cb941ac1001170c8ca65d8f2b448767a8b2e074f83dd90f60bb5c03f4ae1590cbc1f2913ed8a75c0c3888164358a2a1c0cf406ac0358035d8711a065942e6a18e80c5019323e523b2c052ba1001170e8ca64653a464812ee85d6454b0255c68d0135142dd01998163c8cbb46378333c0c988c4e14eb81965102c90e506bba1120150e0cf7067f842185c3a3d790f728fc6431487ca40c988c6f031d031dc7644919202eb22a5868d0135142dd0b1e852382e1d23241ece44bba175912de8bba05dd814609144329970ac87e2432f1f3e90bf83d790fcccf42761c23be11de874603e001f301f0ead3807c72ebf176160475436b21b040db40dbf1d3f09078200a23bd08d8046e0483a1b691b6e86c1036201b581b0e04764208a1178118ea0022cc6caa6080288ef451b2329d0a4004f804f78eb0c7584874603e001f301f0ead3803d623db9204086c406db81b841bac06f0038001c641cdc11504483ae9f811ae05161954a11d514ae86d646d72285c0d820d86065da9f2d0d800dee036402dbc6a5aba810493215640ac40abf0447848e82620b2a24208a1840d8246d5daecc100111de8b865d55a14b40a5c07dc07d321f590f5c87b845970408120320a9e4362080791b6e06100483a1458716a14650f4504014477a329d74d686c406db81b840e000719073704541120eba7e19448932d42fe08d7028b03d790e980475452ba1b591b5c8a170360836181976a7cb4360037b80d900b6f1a96a24990ac40abf1d40848e80822889f09b40f478200a4c21118e403208028b87423602db808eaa73f436b21b040e0a0711038a8397c0af00b1f45ef8e9b5108e2a5a124c90e76b03040146c3836bc08ec84755d302ca2508dc08de0208a231c7abc85fd3e84100111dc8a3642040102408b208b7047b811f00ee2077404030101408f0047a0767a3b59165c3a464290028ec13de32c95163288ac3b0428d9135c87ee080088ee451b2153072488408020481168116c047c03b881dd00cec1806056f0e7181dac8a364453826bc3e523a285c60215c80ed2ba0603b024065d12c1db16338234e193d08ef56230bbd811bc0475436b236b91b5e86d84360836180d8806c6036001b300db40dbf037501bc80e220715072f839dc0d940dda037a81be80e3007250380038fdcf2c23bd7390ac46177b0e78c08ea86d646d7236bd0db086c106c301b100d8c06c0036601b681b7e06ea037901c440e2a0e5f073b81b281bb406f5037d01c600e4a0700071f81ba40e1435c0120f04014477a329908d8046e0483a1b691b6e86c1036201b581c5e071e06c3811d970ac8411432f0231c4fb60ebf430e218a40d62864c433d018e8ed3c1db16338520a080288ef451b23299194e857a1c6e8e3910ae409af03b4a79086736398e43620361c1b5e1ec2023b211d5120e8465023201b691b6c8dba475fa40c8082286c106c30363c0ec0846e0212010881bfc071e06ef81c700e70394f03b621d790c7837bc1bdda13510c988a57428681840189c0cbb430e2333d3ee423bd194c8ca746cb01b381b6e06e106eb0376c0de00df6038001c641c7e072c0737039e8120eb55542830291c727c07605ca781d793dfe166505bfa199819768ccf1cb2811d908ea8465023603afd0ed8863c032623139a7641b591b5c86d84360836180d8c06c0037901c140e22071503910397c0d9006f5038a01c940e5c06e903850d7000af2d4e6146c8b8647ff81854112c0510030e21ac50cf40694034c08f4509d885e9031e018e80b3284da194e9019046b811d50dac8dae436c21b041b0c06c6036001bc81bdc0711038a81c881cbe06f5038a01c940e1435c002bc8d39469d235c3197708ef451b2e26d0cec0ade1c6e2e374135e38e442b903f6d71ca84f804f781ed51efc8465080c8408108ec86c4036b236b90db08d960367036dc0dc20dd606ed837d80e000719071f839b81cf406c106c301b18120e86c00379037b80e0a0711038a81c881cbe06c8037a81c500e4a072e03850235c6aaa85161ae00285c0af23539425a04c4c4bbc9f496af445410d880d8706d781c2408ecb88b08eb0574402f38d9051b226bdc64423bd146c84f804f781ed51efc90204362036dc0e00071908a82241d0ae40516052ba285db3b4b5790d708cfa06b301871187486151c5607aa8200a45413be806c4036a836bc1c1c0709023b211d570e28cee09640977481c21b101bac06f00380013492342295e0c180fdb42b9045413b6e86c406c3836980daa0daf070701c243ac88476423aae1c409ca233a70ce115043620361c1b4c06d506d781c101c1c0709023b211d57116e2020b28600218ee095e0bd504014477a11903d8404114483a10940db48554436081608f14c100511deb8765c3881045119c88d60483a45b909ca759270e2040145c3a1045084ac7c208028817041b8518c0aa88a97423602378480a9df8289104014477a15b00ae405741b06811d908ea88cf1c2a211b008dc090746dba1b101b0e24b808230ca742d89bb89bb0adeed6ff2382c0f598e0e03b44e1324ea223be080288ef4653ae055123e08d613c729e7114ae866506ff237fd0d820d86036001b280da404114f5b820d8265423bd11ae05152461040045c3214b414be0faf43eb21eb90c52059450690a4702850100511deb8191c0aa124011ac380a436081b000db40411441b075910d880700038c838fd1fd423bd11ae04b20ebb89078200a23bd120e86da46db21b041b0c06d1036a02339102e237e1c5e071e6af3040045c3214b814be0faf43dc216500c781482494d8589851b21f211f1c867602ca28008200a11906fc888d61b9da10450b0406c04361236390d820d8606c78373c1c1e0706039202e1d5aea05d6454bad4a8200a23bd120e86da46db236dd0db88dba4360836180d8806c606c78373c1bfc071e036a0377c0e380d8708190375c0e70041153ab010886f7811a314af08ee451b232990a040a0603e423db90cec063c030e213b1230a1ac66f54329e11de8ca75bd42dd306aaa0907436d236d91b7486c106c30363c1bfc071e038e01ce014ae85181b0f985e8477a2e1d194e86181bc221240123e091e1bc6add4016fe871e471f21b041b0c06c00375037781cac06fa0c3b825fc09a28a1e44d3a2f780cb430ba170e8ca7430c0295d4f1c8dfe432d01b040dd4792e080288ef430c0241d0db48db6436e21b041b0c06c606e7837f81c5e071e036681b501bbe0dfa038e0395c1bae097f1bb30295d0a2a0518046fa10884f8aad75185d0ca745238d4b46696931716ff0a3645c323299233e35511aec8d99d0a0c0a471b9c0d88c6e983619033b0da8d180e34a40fd9366d5a96a61dd204638be194e84651ba227b096e7686c40333037d850f423bd120e86da46db21b041b0c06f9038f01c71b46c23bd092022c83d8508ef4285014346dc484641b8c8dcb8120e9ec2436227cb8200a2e1d0db48db7436e21b040d8806c607078389c0e5a0d8703890391c0822857902128d28c0aaa8b0645dd86358200a23bd194e85ba02c10dbf0120e86da46db236dd1b7486c106c301b101b1e0e0f072b81cc00e780d87081901ce008228cbb42128db9c0aaa8ce648b88c8e8200a2e1d11ae08d60f61210450d8806c0436121cb01cf41ddd4360836181c1e07301b7383399191c8bdf08b8855585c3a1860185e917102f705558200a23bd170e86181b62ad4b51c5e8718438ca1c690d820d86036201b180db406ea038281c201b4c0d97037701ca8120e84c0046727adc11ac0836041bb6ac8200a23bd170e86181b542124011ac27cb45bfa1b100e3c8e3e46c3838380e1206c106c3010450dd40dda039481060106c0837026001325183c85ce05dd35168477a241d0db486c10368a7d38477a28d96d100907436d236d90d820d86037c838bc0e3c071c1b468c65d6334352d05bfa16e5199e0521109b25eacf914329d08ca0a1e432d02d589a1423bd092008d61b3f27b0908ca06c406fb038fc30ba287a6cea9877450b81b011b0e86c10362038bc6a5a9f2e0802b66d05bfa1c791c7e86c1036201b01b2dc329d0ccc352d450f238d91b1e37de080288ef5b2d0295d1bfc8700436081b100d8006da0483a23584936104611de8a364653a287c123e0907436d236d91b6e8dba4360836180d880d8f0368838bc0e3c0dfa038e01ce06c3e0b7f42d30d5c46c46361e45ab011941976929706678d768146c867619f12d8cd23cc34ed05070f5f9a732d3b5182c0c3a4358a1ac90cf40cf7034b01a600d7c0cc6464b031380c921dff1eaf08ee451b232990a02d29e4804329e194e85b1432d0146920409f4e11dc8a36447d01d501d3e8e8643a82c8040cec06150c030600030e423bd146c86d646d7236bd0db086c106c301b100d8c06c0036601b681b7e06ea06ef01bc81bdc0705038881c540e440e56072f81cd41cee06c80365037680dea06fa038a01c600e4a072e0380038fc0dd2070a0483a12346b800579098c8d76014aea79c4517816986bb23580433b2b2b9ae58a36851b21418148e35ce1a9682dfd0b641eff19f08d72dac0428d96a8835c9478b019d9957c100111dc8a365ac0210e8694a1d3a4f968ccf02d335148200a2e1d194e846c05b702dfd6b14b55545ab061a41976a3ae5acfa599408228464053d0d69c0bac9f5048cf022396b4a8bbb097d0c874e3511710547855585c3a17593ea084a904c782fec2f241005170e84c00228a205c48f68548022303218190e0b1f42eb226e815fe0580057f01555177c0bba02748132450f4329d0af0273f5a96816c5163e8a57432d02a3c0a2c191a0af213191aad0d5e1145e1eff052bad4b45bfc28d96aa2356a13ce216986ae205216a7b0a3645c323299180c07ec433b021fd49fc2e19194c8a471a9682dfd4f9685b205b78285c09b8157019f3028d96a7a84f804f78f579aa20d5446aaa85061a55355393c722d593ce41418148ed53e146c867660371704051b2d4f50a440ca75a728d3a41976a7cb466781699a8ac329d145e1eff0b328295d16fe86666a73349b42830291c6954d4da0802841142323520851b219d86a58352d05bfa9f2d3dfe065e050bb47e91f78ca78200a329d69ca34e9065da9f2d199e0b6f02d30d4192cca0411453d016156a320635428501398111c20ea170e85ce05dd82a5c2aacd399170eb4ed460b030e90d6286b2433d033dc0d7c0cc64312077f90b0a85e55b5108ee451b2329969ccb4fd032ca35e919fc068a218108ee460b030e90d6286b2433d033dc1a1c06a1035f023ed198c86240242816150a642afa194c865946bb28a6cf8fc329d0cc806660b0913680f49040145c3a329d08ca0464026e0104511ac34b9050f219680cbc06640333055c016fe8b0642d907bfc0a7805d642f28d330697c34c20fd50a3646532d3153e3e065942890289c79fc28d90f7485100f4934be03dd21e910c78bdd6194c9f1f032ca78a04fb69d52080286180286877753ab2a7cb45b78227c108e084602c10155509e41171064725468477228d9194c8a0703e2a19d810fea50a170e8a7a0553014f05574175a193c8c9f463b1e788477a28d9194ea78e452ba9e710cbc05160249061a4145e0cc704dd0d21d1f1c87c843e2a3db90cec059468ff0a365a3c8c66809d0067613e3aa00928daa1223c84520a633427c7491f8a0090c14498a146c8b8758cd019d84f8e8bae02eb24120820c23bd146c847e024202919a2ec23bd091009170245346585c3a2ee80bc212fa08ec8dae46d7a36180d8806de071f86ef0246423bd146c8ca7594ea1418148e0488048b828580a1c048a13ed011d90dac8dae46d7a1b610db286c106c301b100d8c0d8f036001b300db40dde0379037b81c2c0711038a81c880e6a06c8036f0381c0e1c071403970367c1c3e0e3f037481c280e6804dc065da333c66ca854c04d702b78194e8fff1a068cfe91f2cb42045bfa33791ffc28d91ffe0f1603e003e590f9807ac53d926ef00ae404f802bc81f210f8ab3940f2103e390c520594193f0a364653a3ffc1ff487b553d926ef016fe857202bc81fd919bc0fdb51ff81830672807f1427c01650f31c2e19194c8ca759e7a9ec937780b7f42b9015d00af205b2066f019c0669623ff180d8cf84672832af19f1a1804180c10630f51319f19edb3d48200223b910ec0e8643a721830831c28d90ed8875e475fa7ca4270e04f83c6d33d209b40f3e851b213e03e52a1221ffe0ff7075303b7c1e5e0fb607b321005146c8b874653a3ffc0ab01f2919bb813e05090b39107a7ace65161c339b02cca15e80c5205780326231bc674a0fd759d30cd2d0c2c067002eb22c7914ec05480567210450bc220ea15cc22be194c860c061d21ac50d64867a067b835d80d7c275e0cb306a84f9386a987ff815e41fce859407ef22c1d0b08853c0c6b04004477228d9170c8ca64878843f00c2a08fb430e22898089806b1433d01a501a8e0d7604cf21965189c048e032622b5d0bd20b0f02100a8e8200a2e1d0c3023ff463f0175921ea05fc032921788178c0ace041d01555155c841145772211c22b428d91ffe333d4dde03fdc1ff40ea6076f83cbc1f2c0fb607b321f95135c0571199623ffc0c900b2e07ef2156059c0b34a0c630cd2d0c2095ea3dec100608028b87430c02bbd0aea845642270104514fc05864567220e90bc218d6146c8fff02bc8cc941fee0ffa075303b7c1e5e0f9607db03f9d1ecc87e544d7015c40b2a0a3645c3213e0426c85c410c42305d3e3c28d9194ea7b245bfa15b019bc067019518ca90651209ae0200223b96622330242030203811f40eaf10bf874c8200228d9170c852d02e601f000fb80fbe07d7a3e990f5c97030f50a13e0182e7a766552b2f7451b21d841e2c07cc07cf83e390f588f87427c16638200228d965bc8ae719728cbbc65dc880665d91e591e3f0a365973084680fcc07e247af2790809f0a1220ee2cb26146c8b8645cb81fc51f9e87b5427c1e728200a7bd8170cb2d845cb81dd0a6d41005146cb2af0c0c0cb0513ce846d0208a10486592211a07a3a3f191ebc84f8301f04004477228d908b208b70767a3afd09f087ee080088ee451b2cad908b208b7040303b3d0ec08ebf44f721fb851b2846849968f4747e323d7913dc603e08008b86424e024e8127607993181079407e3a1f200fec076c42ff1ebc170f29625ee107cc09ac01e811f0e889626212b63563e8c430632cb2851944a231816ae04764a2521b591b5c86c106c301c440dbc0e07038a01cb80af27b72650c0fc7459707ee82ca9456990d8c670633c3201192981e501f5e07c803fb04c6415bc08ef59382122408ec86d646d7a1b040d880735038032238653ac96464440a5746ff21c010e0486c103620363c1b4e06da06ef038dc1b5e07211343811d516fe88df42dca19c031bac66a194e873553b8a1b041bfc071e48030594079303e380fac07f1098c82b7811deb22a19202122408ec86d646d7a1b040d88073503800c6bc52bc1005146ca44c43620361c1b5e0476423aa118408c40411481901ec1084a0f7644f7018f06456b221462707ca43264c6fd8ffc329d0cb4065e02d709dc4644227b9052ba287d908c32990ae407e957b8a31d80c727cfa118c0b57023b21b591b5e86c10362038dc1c7e24ca489904014477ac6bc08ec8475423081188091208c618ce0c678636c2ad9441d8109463fc8e9f42ca075098fa0b878653ac6690a300cbb432f0c7b50b280f76431e0c6fd7b8c44910d8807040384815590aa885de0a830a3645c322e1d0fdc8f7743d8a18a413de2d7442e202eb8639207ea42b904ef02248916e02e121b100e3c8e3e436a81c241c8e0e5e0360836180aac85d6431b01ba81bbc073a05eb0460812fe9d7608008a6f03048ade81874881643592251c19ee0d5f40e50b8742b9044910d8807090723815590aa885de25350ca74819228b80d880cbb471d038fd2654329d0dac8daf53e0a1b040d880572071b838fc49940cbb5226214600b4c0b5715958c6718cd41fd10b283f7e1dac85940ed9319742ca04da03d344da03d2c100511dc88ef451b22e1d194e8fff07fb83fe81d4c0edf079783e581f6c0fe742ca816500fca8fde4463011d90dac8dae46d7a1b041b0c06c4036001bc80e220722039a81b200e28072e039d01c000af20a57450f8c4381fae856d18a80104508240a7a098c82c1d0b0a891605af8189010748cbb45e301460145c063547a7a3de9137610fc093a227bc0c7808fb425688ec5230e1932146c883b04d7023b9170e8ca64653a3ffc62628a2e02368145419768f4f432f02d7c5ba810fc02c22175911f68c6602f2825b809b81f1f12b7a196518de061405b3af748477228d9194c8fff07bd227bc0c7831114667814601e9e90fc093a223ed08d4060c0220030e90d6286b2433d033dc0d2c069806bb0349809dc84ec432ca403d095c1e05136d0ca7465da19793f9c14e816bc2c1e08028a3647ff82c38588c2ef617f3a11b811bc305d18470295d143e30db07fb83fe81d4c0edf079783e581f6c0f7a44f78c3c40822b06211d52c9985c3a3ffc08c2047646d721b611b0c06c6036401c28263230ba42b6015b40ae20fd743f2a29dc08881463055725eb041d4329d617e8461023b236b91b5e8d86036201b780e280e3f1861ac3290b5c0b57065da337d82ac100509188b7f420d01638162e0b0760ab0ca7580d2bfa419be32ee194ead001745a32ed0b5cbabe194e8fff0230811d90dac8dae436c21b041b0c06c6037e0397c0dbc0714039d01ba40e14309d07a7a1469199e0cdf180d21530613e059942bd308983542a56c354c329d1ffe0518065dac2485ffc87e5578082cb809188b5f1fbd0fff18478c2247ef4bbf17abc1c0159f486c40230836bc23b4329d1ffe0a1f18312118408ec86d646d721b041b0c06fc038881c540dbc0578183903d3d0a300cbb53ce83f5d0b60044409190b874653a26580a348ccf066f819c8163c8a8f02eb22eb83e52301e51eaa189818ee1932194ead00175e032ed5de2ba2e1c3c8e1f436081b100d8006da06d78901423b4691d0ae430330653a18601976ae8b42d70118408ec86d646d7236bd0db086c106c301b100d8c06f2036f01ca40e5c073a071f81c281374048c45bfa221c25be058d16a88307c0c6c333a194e865a028c0b40108c20476436b236bd0db086c1036201b180dca0711038a891310dd2133a45478154812de25ee194c865949221da5893907a2851b2329d5ffc865a028c0b40108c2047646d7a1b1059c0a7c15226215b00b4c0b5702d68b4e05a242d3a17b9a135856562d3c16a0851d41d9e4d96189c331a194e8fff065daba2d08c2047646d7236bd0db08d86036201b180dbc0714039d0387c0dd22fe903f2abd5c165c3f7a4f8285ae26890ca7430c011d50dac8dae46d7a1b610d820d86036201b180d9806ea06ef01bc80df80711038a838dc1cbe06de070381c500e5c073a03800387c1c7e06e903850295d143e2f6f53e0a15b05f322fba065daba2d0b5c046102462111008842fb40aed0ca7432d019c84898859045ab85788200a2e1d194e8cbb5745a16b8102e046102280123108340887020c825fc5f34059156a8815550af085d642c322f6817ac0c6604d3013715084154825f41005170e8ca7430c031bc19be0cbb432f016b816fe85b2058b016305f0684610246211100884041a02bb215555aa2768e5d6a0b8757b80b4e05a242d3a1747228d9170e85ce0323214545ee684d6030a89f7865341e95165c3d1e4fe61fa6118c7b72170e8ca747ff83fdc1ff40ea6076f83cbc1f2c0fb617a701f95165c0fde44630bd7119be0cbb45afae8f851b23ffc5eae8518166a8f4f8200a2e1d194e8cbb5745a2d7c0918add4020c92a082a60bc605e942d005d170ca74209011845e880592433905b88200228d9170e8ca64653a3ffc151e05d645d70bc79199e05180517019c81e9e8f7a42c82135813de057842bd016650d5086aa433d033f80cf20d0e06bb04e990d740816484e2196518ee04ae0326231391d8c329d197685b802c8215e116beb752146c8ca747ff831bc19be0cbb432f0bbc508c22efc02bc0bc04091885b007ebabc09151e064642b689fcd0a2a04d61e9f05b8163f0401420c8467012ee84f00c8d0b8745af8b75014f405d64547ae9a839aa8f3d0d82046e036b04758200a2e1d0c302ec9023aa1b591b5c8daf436c21b041b0c06c4036301b000d9206fc038881c541c6e0714070f81c280822854802dc02c7d0af088c605af8b7500bac864405eb817c00a34855542ab22139089c053a15dd0401423702378082286c0436121b041b0c0dcf06fd01cc00a34ad750c8d0401439ca1ce90d820d860360036b881e416b85d322eaf023aa36b93c58bab20802846e02c72aff8200a2e1d0dac8dae436c29f050d820d860363015c80d800e070385010450a902d5102eb2150417ae1556170e88c6023b236b90db08d86036301c500e7406e916ea0175917ae05f012f704014653a3ffc5b460475436b236b91b5e86d84360836180d8806c6036001b240d9806ea06ef01bc80df80e16038a838dc1cac0735036f0371c0dea0e07038701c500e740d9f070f838fc0dd2070a0208a32ed0cbc2e471729216b85bfc8b7f42a6015200b642c5142bd016650d5086a9433d033e81a8e0d765c9f0fff07fd03ed971b432994f82856c16ad0b8d9195e0eaf03ba134785c3232991ffe0601030103fdd4f82adfe42b6015300a9006195628a35990af40cfa035485998200228d9170c8fff1711224e81276049e078b03cbd5bfc854c02a40b1450af409af02ccaa4ec0d50867a3bd10a3645c322e1d1ffe2e0b47cb216b84f82adfe42b6015300a902d5102b90b1450bac87c542bd01794135e059943542455c354c2e1d1ffe2dcf16ff01f95165c0fde446302d7c5ba805d642a5016e02c941005170e861802d709f055bde048c44630b1450a94084702eb2115823522d010aed04014477a2e1d0c30090f16e9025fc5bb42c5142a50211c084c05d64617026980a34a56f426e218c8199c85e109d52dd40f6fa31980b0c8cce4563854088d4818c42c341860088a08860aed0fff02a60152058a2859242bd0231816be05b202cca12310d5086a9433d033e81aec0d660653219655b528a3647ff814545b6a0f4f426b2dae85c3a7aa15aa2057402eb2114812dc213a1ffe0f4f430a018690c14a1a25b4e146a0a78175a170e85b856a88b5d42eb4100511de8b874653a3ffc08dc08de0208a8f3c0d8086c246c3a8ea8197686c106c301b100cbc0d9e036b037181b9e0e06070781c340e3c0728039681ce41bf40e17023b2146908c4048904878b5941fbc8b2e03f2ab5d40bac8bfb025f21784178c333a12ce4106194cad680326235b90d70867a067d035d85a108d66032ca335830e432990c7423e50cb30b7f4892216c80b1a056c16a2a15c96a642e19194c861e061f064c820022e19194c852e052f01f000fb80fbe0f12856985c3a46a40aaa8bbb05dd1e2696a4a46a417f61556170e85d642a082fdc2aacb4485a702d3a169fa1f59165c3e9a146cad3c04d72d36879322cb878fc1fc5165c3f3e1f1c8b2e1f0f0b8746532b4600bac86360f132303c187486b14359219e819ee0d7616842357c0cb2ad2448c11edd830c0add9183ea7f942508b46d165c2072453787e283f4a3dd90c749fa2175c11a916808b44156ec84d008ad07e645970fdf85c3ab4210cf406b1061d2303c3c4c8bc612ef0b86465321ab01aec05cd432ca1845434418349a8c2e1d194eacab066f81759175cb3de08028dfe482007008200a329d59a80475436b236bd0d8206c4036001c440e2a0700071f8104514ae85180339016410b24857842a40b38116ae2dfe146c8fff07fb83fe81d4c0edf079783e581f6c0f4f43f2a13588ca4100511de8a3645c323ffc08dc08de0208a1b01475406c1164ba1b581bfc071e02c6811d914ae846202448146016fe0f4f47fb83fe81e5e0f9607db03f791ecc8f7a426b013e00c520615056f07ca40c38864c4358a31dc8c84100511de8fff06430b230592e854a0547810450d8086c1036b01c7808ec847542448163416fe0fde459707e58200a329d58a286c1036b037f808ea8a574237019c858c2104608028ca7446308ea808ec8411436b236bd08dc054a036081b100e2a0700089a05928200a2e1d194e8fff15a983a981dbe0f2f07cb0ad8456f82c3d56230b16058b4865a063f819450ca08bbb02eb29cc40bd80a5743390b1840822846e45a106c24362a8ea81b0c06c6038b0389899c4ada55894907e08028731439a21b041b1e06c0036c903c8200a1b000e2207150208a15e008dc1646170e864114db0afd02eb41c891c8e8724436081b101b1e06d606db8363921843ffc1fceabd615b4ab0350bca2c2b4733a1cd10d8c0d8f036c811d9118c0fde459381f950bf4aaea146c8fff15802ac3c18bc0fde47b322c9c0fca85fa0328a31bc0c840f7a44f70b06956b81b6208ea88cf156ca20ec09702aba436301bf80e020a57450f81469132ca86608028b8747ff8afc857e805d64391239190e4886c106c30363c0dac073006c7011d908ea84114463011b41fbc8c8f0593819450bfc1f960c5a2a9a0ca1040145c3a3ffc0e6287324733aa6d80d820d8603630906848260722039d01c2808ec84754208a1759235208c60212818b41fbc8cce459382ee80aaa1f9608028b874653a3ffc0cb42bb44398a39991cce8734436081b100d8c0d8f036001c880e0006e9036c8104514ae8476423aa1090084a0cdf0338823181fbc8b2703f2aa6440bac85fc12f72b8b0200a2e1d194e8fff15c8011d908ea8462046303f79164e07e555cd217f00ca28652466f819000bc40a57556ca1c01084a06c40384855585c3a329d0bac87224360837f80e5a0a5746370337c3284329d1b5ea41a43620337c8a1c2e1d1ffe05ce063f09cc40ca28a5742fd01f95164e0fde4463011d90daca31052ff08ef4244a96c89ea0b868200a1045477ea9a60802861802bb238790e2086c1036301b001c6e07200208a7b0c5bfc461061d4329d1976aaec47372ab990d8840ca52aaab5354f50461023b21b651b1e073456b706c655750461023b21b590db086c1036301c880dd2a58a0802ab19440b8118408ec86d646d7236bd0db286c106c301b101b1e06cc071b81c880e6a06de039d0367c0e000e1f071f81cd014aea7c15593223bd194e865a1545a31f80a30244c51ff824580b5a2b2c44530456830c05768200223b908700876149f874e85c3a329d197685ae024624b94563c2b1c0bad062d087a8cce92652190447fe4cde194eaaa21588a196855168c7e13d7a11894b64aad55618ab560c5c063055d9146c1a770ca75582240c911bc06c4071d038fc1cdc4d1a55cc2aec42d72afc85b32754888e8b878208a2dfd22101b0255e8846e088382fd855748b7f4363038ec2dcc1005082286c046c721b041b1e0dcf0398aa648653aa631197688c6039aa8b3423b4329d08c40476436b236b90d820d86037901cd40dea09ba065da3178274410050822923911bf067a0d4b04014653a11d50dac8daf436ca1b040d880d8f036001c440e2a0e37039a838fc0e680411465da16b816fe85b943208aaf10ca0862e0af1064102a505918200a1b140dd20411425b097b85c3a175952f8872247232391d0e4885ae0360836180d880d8f036b01c780e380db706c7011d94ec011d6170e85ce15458a5f10c5a05ae154d09dbc3284a6d821ea0cce49a081ce50e748e764360836180d8806da072f836b84d0e29b808ed08ef4653a19684ef68cdf066f0295d0e00870243620363c1b5e0721023b212245bfc1ba01c8ea7561ffe0ff707fd03a981dbe0f2f07cb03ed826322a6a052ba37f90e0086c1036201c894eb4287d531c1b011b1c86c106c78373c0e48a58a080288ef451b23ffc52d88461023101224118c0f6647ef2a8610e448e464723a1c910d820d8603620363c0dac072d0398837e80e600db706c7011d5082288cf1202820ec08da0fe747bd227b815bc0b874653aa8d50b9c2a38466fa31294c62323c0c5aa6aa194eaa2b46378337c191ea98c428d217940cbc099653c10ca64653a3ffc0ca086514637219680cbc051a44cb012e00bfc07e552bd25e6c0cb28c7a030884d214ecc329d15bc2992432d01978539485e514fe2a0f92b7851a8845810050ca287314733a1cd10d8206c606c781b001b4e06da037481b64082284754236890144eac25ee08028a3647ff831bc0c84064107bd227b853d80411436021b090d820d86036b01b513e3420ec53ac86c406fd81469132c29e0023aa1b610db286c606c7a96484678329953a829d9467d035980d7864160d1a069a3e4329d1194d06e80733296286532a73d281a867c5013205d820024f8c102c84a209f810b385c3a17590c5a29aa54db043d4199c9341039ca1ce91cec86c106c301b100db40e5f06d7040c808eaa405191f04014398a1cd10d820d8f03600397c0db20411423aa11b808da323e08028b8747ff88c5948342413032821b1008ea84114733a39d808dc04250363046a4199c8fe743850303c17740555061d25e543f2ca6094c6417e80ca285f24398a1b0439342e1d194e8cbb54be21cd51cdc85ce036081b100e5a51da1ffe051808608f4f836caa5711b1e1cd208028ca7465da1cd50e6c8e6e4360836180d8806d603980361c20642316423aa8cec647c11d90dac86d8436ca1b040d8c0d8f039101ba40e680b87484588b300ca2897b42f805d694ab0ca7833d033e80d580d7606b310d7866fa41f9422011d90dac8dae46d7a1b041b0c06c4039101cd40dbc06f5038a01ce80e000e3f052ba287c300ca4ce0c180c3a494484c48306030e95106157a151e164608008b86424e024e812760f1603cc86bb0c6041001170c8fff1492a12701274093b024f01d001d6e0f160797a1e640f38757a1ffe290c07fb83fe81d4c0edf07cb03ed826320ade0653aa188522a0cbb432f0773c859c3ffc199e0a2e028c084d91ef48f4f463b812b8a15428d94f82856c04d701001170ca8ff4296814b814bc07c003ee03ef944942e19194ca8f8430f032bc1d5e077428dd28f6518520ad187508ee465321404140e074603b081f30519a048c5226210f851a807c542b902b181f0e8cce43120327d1adc8d6f435c21ae50cf40cf7067d033ec0cf206ac0693035981a7c10e5105684c48f210327d0c48287703d6213a90942769a194e85ae02d6832ed0f8a8a2e0f2103db9193e8c9e463b9e788c0b02e19194ea8b942d7032ed199e213642e2280785c32123116fea44c421f016c80cbc1dcf13e3a1710247e21364ef3219e81a7e0d47144e8a2940e9c0aaf51450ac60667218910ab423b90ed208fb46138112856b43ffc0c120c3a4359233dc3e5206a106ab0327d157c8c4f0b510ca7544101f51511085ae05ab832ed0fac8ccf03061e5c8246210f80c180c3a455da4924359415c80b5a0fa6424629131153c8ac6032f07899403c86243ee10b8645c3a18900c520628066723e39181e0586461d246a40d6285d6433d017948c9c2e19194c86ac06bb035f8241a1736146c8fff07fb83fe81dbe0f9607db026b850908d6e435c219e819f406ac06b3030e90c38860a0653a3ffc4f8e90ca032f044d47a7c31380c509f1e193e8c9e4314274e853b8411822f01188118c0400451b22e1950242815427c0a0645064280d42968297c0fac8629064fa462057dc28d9170c8ca647ff81878187e0620032a81fc5193e8d6f435c233dc19f40d2f0353035581acc09bf457da2be90a3c05a9455b8157061d428d91fbe86290ef70c9f83da83d9c0f5ca03608008b86424e0127835aa3c9a15bc0a364c030a000500a131911cf89d391acc26bc5004862842ad07b04627a1568477232990a020a0607c721eb10c52782a1b3e0ddb0380011590990899f14af08ee465329f6c0c3886b1433d034381aec0d7e047da9dd432cc32990e000e3f12262295d16fe865e050f816c84fb6061c53aa04980358c7d94653423bd0910050c023b225fd0dac86c10dd524b8119d060c24770bfb25350a3644f7813e0499690201ebd0ca7471f839b8224a2dfe3fa08d3e11be11d60802846d02120269828d4329d0dac8daf484921b040d880672039a9cc08477a1c010e0486c406c7836bc0e427aa611de8488048b944a8477a9e890d88244c424482d5c08ec8dae436ca36181b1e072e039a1e4586d7839781ccc0476538e065083061f208477a9e4d0d880daf023aa247c09200a574a390b7f8477a1c001c7e0a5742490b7f8477a44c04efc86c406d787b0808ea891f052ba37fd0e048d8606c781c600e4205b116ff0ca74380039b8eecc23bd462ca41a0362011d909129132146c85144ebf0ca7465da1cd54e6a1cda11de8731473321cd10d8206c406c781b000db40e37071f81b6408ec84754244890149a1416d033643158f09c100508ec84755202890b14eac0422134d0401421208df830e219b126341ac60d8006da0c3b890785c3a329d1ffe0c6f027f08f944d1685d205d3819700eaa07fc520609c6c49901efa11de8475436b21b040db40711038a8241d0af00b6e0b2106c106c301c780e384d0a080288ef46ff237fd0e0086c106c301b100d8006da0397036bc1ccc0476423aa1941485c0411446b0241d08c408c618dd26904e2b0475436b21b040de40dee24d50b86465329b504de28a47126a223bd170c8fff02f3017a018ec0638030e21fd50d6288de033d011d51a8e0d57036b21b040db40dbf0379037b813ce84dc450b0241d091a0b6e02da82499111e2b5e11de8b8652d3a17980bd20c76030e21fd50d6288de033d011d51a1c0694036b236bd0d8206c4036d01c0014ae8a1f028b01454120e87a94242026790892427a080084014477228d9170c8ca64292014984b4e85e602f4831d80c70061c43faa19650d6286b246b3223780cf40cf7067d011d51a1c0694068b034980d7c06b8036b236b90d820d86036001bc81bdc06f5027aa279d09b889bb02848305c4d32851c0325013e4096404b403d4a1045133c8412040b21290112e04c5488d88fb8200a7970193e87f043120119409d484b404a704118653216840b380fce52fc07f592f8214900a4c26064d0b0476532a04758477a329d4818267642d2016944b3e24c803de2969d18ec0fe6446f011d5459c164208028b8747ff899a5127e04a003cc240250e6ca4c806c301e291bde279a4c4e26534804a1cd51cdc8738436081b101b1e06d606c3836e808ec847552028995132bc61dc08c4241e499025a7463b0f77931408ef85c3232991ffe24c807bd2935108028b8746532329d1ffe05e5063b018e01fce8659446f0197808ea86d646d721b041b0c06c00379037b80e220715039101cd40dea09e7427aa1759197684dc4336816410b24857842130319c08ca4cc6480e40ca170c8ca652d3a17980bd00c76031c01871403c06594358a1ac91acc867a067b833e81a7e06ac06af81ae04c1a85a102ce03f1d0ea00c1741110fff075303f9d16740b3603f2a96a47ef42e1d194c8ca747ff8311c0eb00ffb526403dfd4bec85a102ce01fa11fdca088431c921992d3a31d81fdc88de023aa4adc4f3c2e19170e8ca64653a3ffc4b8a8c47065b81d601ff6a5c7126a223b911de8b8642f3017a40c3886b1433d034380d2824c8063b03dfd1fdc88de023aa1b590d8206da06f70279d143e0516028a8241d1eac848404cf2113047dc168442fe1fa24b2c8fff1206096941d4c0b8647ff8969d0bcc05e8063b01871403c0fe74358a1ac91acc8b3a059b019e819ee0cfa03f2a3f791a7e06ac06af81ae00aa0a0e7410f0b86526a0ca685c3232990b42059c10bf896647e3c2e19194c8fff07f7a16701fcc8639063b090c832cc23bd194e8fff12c0a2d1c0b480f2e07f7a2dfd1c7e86c406d7811d5499007bc446f040801fcc87b2451b213e11a741005170ea56d449f812804af224c80f1517e30c39256f446f01e55146ca34e427c01e2126a09019450b1328823aa4adc27a42e19170e8ca647ff8935c1d4c240c126403de94a680475436b236bd0db086c1036201b180d8006da06f701c880e6a07000374894d94a8a85e502f3018e00bac861c432ca1ac50d64867a067b81a581a5e09b748f30c2f3bef08ef451b22e1d1ffe234f528b013e0120e8f66428b0279d09ea8a5744e3012d4eb0c3ffc4a481f9611de8a3647ff8235c11bc0fe7463b08d3909f00f66481021b101b6e0700073709458483c23bd08ea86d646d7a1b040d8806da0379037b80e6a070012808241d4a0a0a3645c323299194e8fff02e6a8d3d0d5884f8033d03d990d620a16030e2295d0cd00a2e48010b8642f3017a0403c907a08008b8646532329d0a2c09e7427aa295d09b8895702830285c19768ccf032ca305c187486b14359235990cf40cf7067d034fc1a8e06ac0358034dc1abe06be034f01ae00b9a85e602f408621488c0a9e42a822059083c20873eb70b864653293180b9a86ac433d01ac41874a2780c3906c40380039b896c485fc3dcc329d0cb44d16146c89ef47570b8642f2817980c3886b14359219e819ee06960697831dd25d412a0208c26dc42fe92da0802a4a411df0b874653231d80c700659432f091bd490aa4ac124184758200a23bd493424a107bba11b411ae0411441b0118422f875920802a4054237036dd082286c4041b1d648477a329d0d808d87436081b101bfc071e06db839b81976a48a07bba16d808d813b316ff08ef446b828b8120e848814af0b87423b21b590db086c1036301b000e4406e9123c85d682db015202c94100517f604be44bda12840950094f0c5c8104509683d5e08028ca743dca3f1d11bc0475436b21b041bdc0705038a81cd4197685b605170164909ea8426152d06c406c398be921fa9160484a11d6080288ef421202358120e84890244091310d8806e807238422c4bdc329d0e000e3f07370295d22622dfe08008b8642f3017a0403c0a9e420a05508200a2e1d477e0651432822eec17ec108b520981c89082286c10396a42e82e6a7328356411d9480a11d608c808c718dd04014477a241d11be8461036a27920208c1b590db286c106c781c880e68108b0ca30fff075301f9521ca1542170e86d6436ca1b041b1e0722039a231385c3a1b011b1c86c106c781cc40e488c4e170c867e502ea33f80bcc4e2211ae8f0225a41ab2080288ef423723c2833905b9889a0b7f88808659836ca8fb91b1e05fa039a06518477a329d08ec8475423201184120e891f02480295d16fe86660b630b87436b21b650d820d8f039101cd00bac85fc0ca30b8646bb21af10cf40cfa035881ab82fd81872170e86c046c721b041b1e0731039204e44328c4d285c343998462c85fa0ca30a364288099e8200a23bd0e6a8e6e439c21b040d880d8f036b0361c1b740476423aa104508d80461120f04014398a399d0e6886c103630363c0d800722037481b6408229eb8441b0476851b211a40a224ea611de86da094c110d863ba34f8477a1b011b0e86c1036201b581b6e0476423aa231808d8241e080088ee47ff8116408b408b6045b823dc0eb8076e076fa1dc80eea08060202811e845be0ecf51ba88d9509ec0b8651bba8d3d0bcc05e9030e21ac51acc867a067d01a600d7022c704eb01d8113ec0ebf4fe82313864fc89d42476327a146c8b37059d816840ed88ed643ad213e8469e9fd051a706000193c8c3a46b7a460d16f48d3120128735473721b040d8806d6118c211d546b0234f51a987ca464f428d913de04f803b02408075fc31dc18ec0760446f076c91390ca6863b018e509b42e19461e061c4358a35990cf40cfa06a38355c0d580d76035c0173546748cf645a428da146c8521193d046e08230b864653217a046308638032ca197818ec0fff03b6216d415ae888f044b01d79464a86c406d7811d511bc0c770ec108ef4653a36dc0dc20700071f839b81976851802db0439c14ae9bbc120f0a364497875a85c3a391c1ccc05d64328a2eec32841b0439142e19194ca2f142f3019a00b9a86ac4357219e819f406a5035881af01874865946078305845bc0769476b215c80b54053a02e121c791c7c86c106c3038580e1c48a645c60c3a517582e19277ca027194d0b864653232f80c2405cd4356219e81adc325e170c86b1433d01ab09df41531163432990cc20cbe15f50c27426f0b8743740391c1ccc22cc0845817590c84194613bc851c09db0592423aa1c550d821b5a170e9eb8484582f18329444a05bfc28e851b42e19194ca2675142a8b0043827f42146c8ca644f7813e409f022b346b721ae10cf40cfa06bb0359841d01872194ca299465f08a700cb28611030e21ac50d64867a067b81a301a7e0d4706ab81ab00d6006a6035a818b1150c205b0557a23d86bb219e80d627c8a170c8ca6464ba17980bd00638100f01871153c86b14359219e819ee0d76069b81a980cb28c16033082be829cc2e19194c85cd435621ab90cf40cfa0358835b80d78061c513b8325d0cd04866194c8cbe3c4b0ca6427b089c0426c865443130ca64fe827714197c0c9f46b7a33dc1a5e09bf3bf50b86461d21ac50d648d66433d033dc19f4068c069f8351c1aae06ac0358035d81a2c0d26069b81a980d3c06b802e6a892909ec0c9e464fa7f4118ee0c4e3c050a3650e4228ec13de04f9027c0129044820a86153d222d453302abc150c0ca6511a218980c9406594308817a912be88960ad50b8647ff8325d302605e6031c016d42b4c14e510fe1316170c8ca647ff81710175c08a70305030e90d6286b2433d033dc1aec06a606ab0357c0d7c221142ed014d414ce0ed645a788801198c0ccf0cb30b87495083b59167c04651100211d9199e06d6436c277f80d8206c602ee21c880dd204a125410ca7459f011942040a1dd08ed0b86465328720426c8ccf032a08625247e1f29064f2327d0c72063a05d78313c0c50076c43b02492d1dac8ebf42cd0329d114e085e03ad2237808ca1020423aa1b100dac8dae436c236dc1b7c0700070f838fc1cdc06c106c301b181976871103910371c1c0e0714039701ba4fc8c2e19194c85c40fe8219500cbc21af460b032f80cc20c9f46b7a1ae10d728cf7067d033ec1a6e06a606b3034f815f4061c429c82f3854f42e19194e8618061d279700d648d66476b233dc19f40d37034f01ae0193c8c9f42f4031dc18ec0c4e054f24a7d0ec0876c475fa14e50b3405590453821780eb488de081021b101c3e0e6e065da16d80aec4abe3f922e1a170c8c3a4f2e0359919f406b8064f217a040204a7e080088ee451b22e1942348438021c810e810ec07540201019d842aa85c410ad830e90d648d66467b833e81a4c0d37035081a780d702164451d84c485c3232993fa08c9e464fa32fc0bd0062602af121b851b21484194c9fd0465f07ca464fc28d9428c0c3a4358a35990cf40cfa06a381ae00a420ca6509b232790cd0066915ad0a3645c3284f40b9a86ac433d01ac40c38852142710b8645d7828d93e520521193f1dc63c490c160cb31f9a3f4906bc0cb321274613884b4170c929f42a8280e0fc0c150840ac8a364fbfa82d013de7e9208008b86500f081740c38855142a821ac5150e067a040b21ab014dc173608008b864653284090c0206020603830d90d6286b246b3219e819ee0cfa033c834980d3c10e502a8a1541150e0816420b020bc4c3c28d9170c8ca6433b0822141b0a0e946bb21af10cf40cfa0358835b80d5c061c5073817353f3485d8030402ebc13de0c97433406438fba4839d06e4184490cc1001150c0612100f01871153c86b1420a019e83ec68d3f21c70b86502f8187127ca1ac6170ca038105a082b0419005cd4356219e81a7606b1035a035b80aa0861c501921509046c2e19194ca0bf100f018710aa086b246b3217a101242e19194c8bce02f3018440aa08659469f232f819f606b9192f0d76435e219e819f40d3b035881ab83e7a1872170c8ca65050015411a768d3e500f219e819f606ac035c881f42e6c1001170ca09842a302f38403c205d09b48551820022e190b9a86ac46af219e819fc0d3b033f015450a6c4c62146c8ca6432a0771913de7dfe40d8815a170c8ca6503c82a7914cc0536029a82abc0b9a9f634308817980cb28626192f040045c321534107c081644138815d189e17720cf2867c433d033e80d6281a221ca867c4bf1833e827ce30ea1a76869e500f219e819f406ac06bb03598f64c3299182e78960cf2a02b0cf90c16053302a793f0e807a150c173608008a3645c3219d81874929f4925a1ac50d648d66433d033dc19f406790356034980d70204202e6a29b898c41001146c8b8642a3017a0102c8c9e420b020bc14761316170c860802ec02ebc0aa29f70403d0a364653219653c488668027c018b064bc19e819f406b1035e20188357233e80d78789619ee0cfa035a81ae0192e9e083ecd0d3b434f219e819f40d7606b304c7430e440b525d486c404630361c1b5e1df23d450400451b22e190cec1fcf42e20486028581fd04ee2877190cf40d0e068f81a503fe08bce02f3032791ade86b8435ca33dc19f40cfb069b835981a7c0c3a454f23058082814e6080088ee451b22e19194c861c43592359919ee0cfa068b034981a6e069e035c03279193e85e802f4832f8189c0a9e420a014e5102c84a4020f07f45201e9e504220927884cf1e5089011e6a85c3232993f341fa4432a07f180b9a9e240ed206ac891f8182808008a3645c323299187491f90358a1ac91acc942c033d033dc19f4068c068f81a501a4c069e035c02a79193c8c9f441f019a0176c0816441304a2d3f4a92560284124f84bf1e0085c3232990cb29dc6433d01ab03bfc05cd464fa463883842e191aec86bc433d033e80d620d6e03570476461d423bd16ac0a1705bfa512914ae85160f7789078816a45e823ac2e19194c8bce030882a79269619660b9a918f1a770b86465327dd00b9a86ad4357233dc19f406b6035e018f8fb3c2e190c100baf092f8c978653234ed1a7c867a067d835d80d72065943340c9788db0c97865f062c83090309cf9f410010c3886b1433d019e41a8e0816420f056a85c3232990b9a853942f5219280c700659460b033190ab415aa08028b87423b21b591b5c8daf4360836180d8806c0039101b200df407000208a175914ae919e10751f1f0cb30b8642a8a4dac2a8419d851b417350c2219660a1404a53b110b864653251b42fc60c9f461d21871197c0baf3c490a36427d027bc77b435b90d70867a067d01ab01aec0d663d9506120c3904b009dd17e318750b8646bb21af10cf40cfa035881ab88a9c1005170e8ca7430c0104531ba842402110181409a2897f4286832ed0ce07c0208028a364787019d820640411479fa11b8f80c1860f8047be03d347bdc5bfc23bd170e861805b7812443bba097f3b7b1560290505aa0aed09a742692211822842e1d194e8621062305848653a18603db8857942db06ef0266e0cbb4246215d9088a056002c3218c418cc135005c3a175912ac467208028b8742c222c1d0bc41ed30246210680ac01502194e8664050b063582e6a184430e410050da20dcf082188ce830e22e19194c8c2703090196520e0173608dc16e608028d8706d7811d508ec88d620c906504328a2eec63747a7c32cc422c25f41005083008ce42d504468477a1bb11bb486c106c301b681b5c0dff0483a51c023ac410823b423bd121e0916023b21709225036be317c11d60a841e9e321d0c161875134c153d0400451b22e190cec0c3a4358a1ac91acc867a067b833e80cf20d1f0356034581a4c069e035c07941193e8c9e45db07a110a5a052e153d040045c3217350bd00c76094fa1db00ea0142c041384809189c1292170c860c0944230e9176c11900d631e6903ea03f6c0fd81e5c4bd58305c0c141e240c390a6603060798c3cb88c3a497707f4851b22e19194c861e061f019390cec48ee146c86760bd58c3a8200228d9170c849c049d81e450adc067602fc1da68200223b9098a8986421c097e84bf837781cac76f61b0c1b0a0b84940a0b830c6e0ca106c40374135085c3235b90d70867a067d01ab01acc0c3a430e218249df41df916763bfe170c9e31064fa32790c504636170c85f605f385cd8314864d84bf04c486c3073a829d016a82b241c782e1418e40c743dde0a1c77a6184e1966170c8ca64f0c819651aec86bc433d033e81adc06ae0bf60c9e85c3232990c22066802e6a781864f42d38663428d9194c869406bb019650c280a27099d04a60bad0c9f4c6f89bf851b213e064f4461c35642e190d5809460b9b076044fb0ebf8305098784db04ec85c3232990d580d763bd509fa1d7f09fa0e8911080db50ca7439a839dceb0450d916dc49a60da09141436302d588bec1ae119f40d6604d792a588d785cd82d70cce8edd076c83c3432990d620d6e064fa32790c48066806672303c30d4329d0e000e6e0ea70a57865da146452bc23bd1bfc870243608363c0db40721253311c64653234390d14867a067f01ac41adc0d7a08f8061c8e7f0ca68653219880cc048f2194c866a066b83279231c1872134e84d145ef0c2e850f8145437861e2611de916e0483a28bc22c451d23b52329a146c8ca64ed3218300a120c3a4358a19e80d280d7631570d760cb3060c25110d764920061c85eb85d68477a2e1d194e850a025287621145e0518028a8241d0db48db746dd21b040d880d8f06e781bd01bcc0e47039c0467013740cbb42eb218c84e7c2e1d14ae928106ff21c010d8206c4037901c880dd0097748ce012f9096405d644dd02eec4e7c2e1d0db48db646dba1b041b0c06c406e78377c1bde0de60723825dd09b804a60263027990bac8bdb09a50b8743740391c94f44a7025f4339865dc18e432cc73a83a7a19bc098c82b78ea6c329d0dac8daf436081b101b7e073503800249914ae8b6f02868cbb8ea4a13603a8c9cc70f0d18c04ce7a6d0cddbc23b9146c84d803c32740811f685080c258747461d423bd233e1cf8021a821b839ba86c043612361d0d8a86c106c301b100d8c0dfe070f01c781bde073006db839b81bce090748048123430e21d1c42ce02cf80f288f264c00198e883698598653a186039f411504e82228bc14ae85764e8582dfd16dc0b6f03ca232ed0cbc0a17026e1b978653a19980b540cbb47932333c2f566d620f0c90b34653234393164867a0358835b818748cbe193f0a3644971cd18200a23bd0ad81c620e3b810451b0e86c406db839b8120e90090c5a845e4e69c23bd08fc04840e6aa14a820128735473721b040d8806d606c3873690802886602180411851b26b1d16f609ae0d6818c08e62a1354e69415b43c8c2b7811dc84d803c32731c11f68d0e4c59219e8182e06b118750a36451318a6851b272fc0f0c84d631810e6e096a9124851b271d4394e1cb90e1a826b8dfb428d90b380b3e03ca23c9935e41ad50473236bd0d880700052ba28581e1e991704d7064c50ad86b42233e1c9542ce016840f288f1f4d79015b8080288660218010450d8086c106ff06bbc14ae8a161e1f04014e3f8219808600411436021b091b0e86c54360836180d8806c6036b037f80e3c073906f7839b81bce08e742311be38200a15b038c41c770208a50d838ec9af20f29043138c31c6911df04014477a233c356a1c3e42390467c38b6856c0e3007188082286c046c3a1b040d880dfe08922245c52bc219c0ae23c7e08029af203ca250d810cc104608028ca74433010450d8086c246c3a1b041b0c06c406ff01c780da80ddf06eb039b83890851808809c118477a329d14ae8917028701430e0ec30e9193e8c9e433411b68e1ba70e826321b4335a10a3642b6026b8d684705c3868856c359b0a3644d7023bd194e9c030787a645c38220a5742440245c0a1c050c023b21b591b5e86c103620369c0dd40dde039a838fc12fe0cbb4dde02dfd0ce0163011bf0dfe438021b040d8806c006d79ac786532287c0a2a07894de1a27590cf406994358835b819ee061c464f235dc8f7c329d08c40a16023b21b591b5c8daf4360836180d880735039d01c00df34329d08ea86d646d7236bd0d820d86036201bc81bdc0735039d01c001c7e1be3450b0295d37a68518220308ef4653a3c3d09b819170de9a291c122e050e0dde02dfd19768794466f06e3c13ce1e26194e8a57450f814600a2a0cbb43c4a16b83786867a0358835b818748c9f460781890667432990d300d7604eba18e832cc3499209a30ea11de8ca7448b8143826222dfe11de9b570dbc03c3d322e1b86023aa1b591b5c8daf4360836180d8806da0379037b81cbe06fa0380038fc120e84dc0246828bc29928a574dcb81e5116dc0b7f45ab0130450f43299161c1b8f03c4a279d2ae08c6f06679206851b232990c78148246b7219e80d300d7609fe09d78200a23bd119e1ab50c380241d0db48db7436081b100dac0d87023b264d0208c100511de9b6a446786ad430e00907436d236dd0d8206c4036b0361c203411da11de8ca7423aa1b591b5e86c1036201b680e6a07000483a1234145e0a57450b832ed199e18720c2c8c3a8477a28d909f009ef0787a1e2509641038428a840640d880db706eb01bc00e000907452ba235c2346889f256b08ef451b216700b420b3e05bd82dd80b780794479326bf4365084f804f783c3d0f1284b2028a86cb0306286c1036d06108483c23bd356a08d708be12d08c00018710c201af20d91068b4787c23bd194e9afe0483a1b691b6c8db7436e236e90d820d86036201b181b1e0dfe036a0377c0e780dd7039c0295d3608050a050b8673912fe0cbb446fa134909e2339a08028a574285025fc134e884609a50a2f30851ad50d7606bb811cc8daf436201c0035de0f0f450b0295d143e05150c2e07898c8b9931846786ad4d74428d909f00f0f450b19d98200a600018749a2d0787a285835bc0a5746ff26b6c86cc287c0a2a19190f130dff46c301b780c18048c42220791851b2117808c40f0f427c18e28d54a6acc316a1acb0cde1ac28477a11f827781aac0200a11d508ec9ab5023084118200a28d922a086c406c3836bc08ea84764d5a81045118e0f0f427c19c9851b211b4ccac2c98356019bc32b108ef423f04ef035328daf4362062a8892423bd194e99cf423f06a45164c13bc0d4ca1b591b5e86c1036201cd40e00112448049a498200a11d508ec88c6023083c990822859433b50401451b269d120128735473721b040d8806d606c3869f134fe047642308118808228f0f427c199f82ce01684167c69de11cc84754463016700b420f2643ca2640c78fc23bd146c8ca74d1283c3d09f019170d312667c34be0475436b236bd0d8206c4039a81c0034924492348e1a3a0d2ba2cf832628f264380218a40d8818e146d7904e8200a23bd194e93bc023aa10450dac8daf423081b040d88144a439a81c00122e05ae228504014653a1670286c04114230811d9289486d64849216b80d8205b6265304014477a68b4277804114230811d9289486d6448b81b0428800da711bf0a36459f03c990c520c9f46b7a33dc1a5e498e08c40a160cec867b033fe88cf0d028295d1bfc8dff438021b041b0c06c4036001ba81bbc0e16036f01c381b5e047642ce02cf80f288f264c00030e9181e060c03c8a16b4c6d4287c0a2a07894a12227590b386452194e99ce447321b100dac8dae46df01c001cdc06c106c30295d0de40518028a832ed137405ae096f848c8653a667c11cc86d646d7a1b040d880e37039a81c001c7e0a57428c032ed0b5c05c042e1216702dcc11b83ca428d913de0789428a8295d0e0086c406d7840810b42633a337866b208028d8706d781045118e239a0802915043620361c1b5e0475423b2117831c28629079321190333e1046080288ef4804a1cd51cdc8738436081b101b1e06d606c3836e8120e848d0c43a2c98c4ec28d9212a19580cc4a66781e1e94c9427c02cf822a086c406d7811d508dc664a33368b3e0cc88f26851b245410d880daf0810011d50f12846e04f78662c3ca416700f289911030e230e9184e6166119e046d30db04014cb0a16700b420b3e03ca23c99299299700208a231c32e886c4036a836bc11cc9977096808df8477a28bc0920610a11de8ca746db81c00cb4423bd194e86c046c3a1b040d880dfe06db839b8120e8a2f0c2122dbc14ae8a171977040148a821b101b0e0daf0208a11d9118e04642993040145c3a2c9822a086c406c3836bc0e120e47023aa11d9328804114232020dc1e4c8b2e078fa2ab928c64a72080288ef446b0109408dc090743ca21b690b280595036083c991e3e871e02aa216082e14117808c818e21e4d0ca642ce02cf80f288f26431486000193e861c46b7235bd0cf40cf7034c035d81a5e065944df2335c0cd0050604eb8295d0a2a1e262904918613ad0c4e0c5ca637c64fc1e510d30918729050a364c00228ecc25c32990a840a9e469da1a790cf40cfa06bb035980cb28c270c3908ef42920149820128b7a039aa1cd91cdc8e6f439c21b041b0c06c403630363c0dac0dbb03868377c1b0e0dd70386036e80ae218e80483a1234c3d4633830000c3a4607863680c181e460c520c9f4270235bd19ee34be08028424021104d48200a6340091888e64222011140822897f021201088268c23bd121e51de146c84f804f783c3d0f1284620968211b44734100511de88ae4457a1138113c4b860f0c8ade312b04014457222bd0844041808230a36427c03138141e26fa0b42056e1e3f10e2146d0ca64687a1a2919ee0cfe034a835e8315019660b5a05700f230a36430a10f2865321124132e8694434aa19e819ee06b106bb9276823aa11d911ac046c0208a1e5108c805941e4d0a364653218540c3886b14359219e819ee069406bb03498248a8a37051393e98200a40250e6a8e6e436081b100dac0d870c3d011d508ec9877046b187382ce01684167c5e3e08028475423b2235880d44190a64c1418c25c233c08d808d703ca21e252904863c08c304ed8477a329d123e0519023aa1b591b5e86c1036201cd41c7e0cbb45ab0b7f8a41218f0276435ba11dc8a3646532305c0cb28d7646bd219e819fc06920345023ed10fc0508098508ee4358a1ac90cf40cf706870349811f6887e20170a3645c3a329d3056980044f78606d0f1284b2046b860c50d820dee072f813d50cdc0bdb0c8b06d606e7837f811cc897742728a57830e230e90c20181b0c1285208c0cc32991adc867a034c035d830020789431e0275d19ae4866146c89ef0c0087898653219600ea807710bf192a585c322bed192e8535231b1800030e230e920da17eb46b7219e80d580d7621af0521146d0b86431c8184423b0325e09645ff21acc97ab467d018e4977c5e8825a086c406eb01bc00e0004d24bd18a5785c3232992cb8179b032ca189820e00c9742f305cd85c323299193c8c9f43340179825780baf2f5d146c0d630a3645c3232991ffe061c461d25ee10ca80611066b819a0193c8d6e46b7a1ae50cf40cf7067d81a300d2c069803560341c1a5e06a606ab034f8096005cd429a82ebc0bb20609051f02a790b52057e457ba11810b1009be427709b785c323299251e867a06b703279193e8c7603130313c0cb2910f0b9b0bbe0bad0ca64358a35990cf40cfa06bb01ae0231819660a1425fe11ac0966044f8249909a886e2436306f186bb21af10cf40cfa069d819f0b2b41ac51acc867a067d019e40d3c595a08028ca74673833bc0a4805260294014a819dc0b770b2a8467c2eca0fce07d383f3c0e980ecf07c383c7c0fd00fa603c8032ed0e6a8736473721b041b0c06c406e781b801b0e0411446b02499113e084607a3a2b7826d08be612f704004200a2e19194e856e0ba8a14b00a5a052e078f03ee81f7e0cbb42fc01cd91cdc946506c301b102cd01e8a0bf004004200a2e19194e9734449b824e81276078e03cd03ce8197687364737236180d8806e006c38104511ac092644478227c0f0c91d4430a81ac523ae133608008ca74b8121008100c042d0b8e05ca11e7607e007ff05c5865dc5c912d5c8f3607dd9716851b2329d19768bff03faa5aad2d1e89ef2d530a36461d81ff81fdc968f44f7969e8200a1cd91cdc8d86036201b801b0e0411446b02499113e170743f8a1ea90a6c4922194c96ae432c04da03d441508a32c1001080288ee4653a15c42dcc8439043b01d040e94075503ac01d41197687364737236180d8806e006c38104511ac0926444f83a190a8411d4430a926b820021005170c8ca64653a5b582d808c3b030f030f81e7607e007ff0325d197696b51add04014653a1d700eca077103b901dd40ed88ed6465da1cd91cdc8d86036201b801b0e0411446b02499111e089f0980075e820021005194e96ae45ff83cd81f7607fe0952a32ed0d628e6e433d01b100cf20d87040b220ec208c28d92cec85212d1f07cd0a0707a985c3a329d0c300605060702e780ba007be4259013492d20377a170e8ca7430c01888188e0b9f02e883dfd218e08d707ab2279d09640dee436093168200a329d2cc607f207d701fc01e4e0f8e065da55800e6c8e6e4a41032791b0c06c407bb231bc0dc00def06c38235c09ea8411442309268200a329d1fdc07f503ec01f200f2a0cbb4a0701cd91cdc87a646c301b100dc00d870208a2358113e249a170c947f064f2327d18ec0c4f02e6a1ab11abc867a067f034ec0cfc10e526e30401451b22e1d194e88170206010340824162d45ff81814181c075503b901e680f9a0fba07ff01fd50fe08fce42fc015c4135e147f0a41050380f7c87a9446b858bc0f6888c7047321b590d820dde025904d2851b213e0aaa4329d2a6e89960b0c22f980bf00be703f4032ed25020735473721b040d8806d606e781cb41bcc097b4a50812c8a8a458542c0a13192bf1040045c32329d0a5a052e07df83e991976928102b881cd51cdc9460036081b102bf61eba194e8740079d0532519769281039aa39b90d8206c4036b01cb41bcc528608008b8646532578d0c3c0c3e075781dd01f9e87f6464ba15c41adc86b9433d033ec0cf20d3e040b243940a8a1542194e954e065da4a040e6a8736473721b041b0c06c4036b01cb41bbe0def039803798294204dc0ab805729254a87f447bda3599232a520a146c8b864ad1855ed0e88875043a623a7d0e8a84f80314815c40c78148246b7235bd0d70867a067b833e80d3006ac0697835980c388c3a451d028f80c2015a804732117809c485d9277d08ef44678247809dc895709a904004477228d9170c8459022d022d808f80405075fa1db11d9e8ed643b0213e00c520571031e052091adc8d6f435c21ae50cf40cf7067d033ec0d1806980356035d81a5e0d66069f013b509c0861c49bd212e4179e12c22aec0f8707e3a1ee528da520a0ae2156b03d821ec51eae947f29050b87446b8279d09e485f00c8b0a36427c055501f1c07ee4ab005208193c8f7646378235c4f3c35b90d7086b9433d033e819f606790356035d81acc0d3e0872937a83148327d1adc947f033d01f20a35c28d9170e8ca743110311c0eb0077503ff03fb90fd087f242b8851fc29040f7f446b8279d1bdc86c1036b02399118e14840f6d119f0a96230ec0eb00775079d01f401f7e07fe03f4246807ab41005170e8ca7465da4a040e6a8e6e436081b100dac0dcf0396837981c8e14a10a8122f98097c88360254023990bac88d702f2828d9170c85f802fb03f3c0fcc0f1f07d303d791f8e8fc643dca173509f00629031e01ab1230e193608008b864a7d214b40a5c0fa643d7215c4a30423b9146c94e6447d01d111d0c874c474fa13e00c520571064fa35b90d70867a067d01ab01aec0d66083690e08a64853850ee207740a5a075e851b2329929b414ca432c03d9d29443f7e170c8ca6430f030f80b8c07aa47e7a325d0ae20d6e435c219e819f40d0e0356035988444529ca494100111dc8a3645c321270093c0eb7078b03c3d1e4c84f803148327d1adc8d6f433d033dc1a1c0d2f047da22fc270423b9146c94a7423e03afd1d9e8ed6427c018a40ae20c9f46b7246b835c428d929360f8707af23f1909f051be118e08e6446b826e82010940f09d10a3648ca21eb11f1c87c8427c018a40ae2147f193f0a3643c301e950ebc0f4743d3215c428fe1482079fa235c11cc88c7079f213e00c52327e146c89ef031e0c9e86b721ae50cf40cfb033c81ab01a7c10e526c705580acd0c6e22430b2e26b705c1452ba1c851b1e1c0a123e295e0c520c9f46b7219e81a1c42ce170e8aae4a3182ee82eb415c03ea42a7923ac1a7a170e855442f60aae851b22c98167c0a9e43eb234f909f00629067d81ae464fc3f190b283f1e11de86c046c3a1b040d8806d6038f036dc08ec93b30b85047648bd11248200a168408ec847542e0a20dc11be858d0aa90ca74230811d90dac8daf436081b100e6a0700096c91248477a329d1b0e92694362016d81b6e0e6e089224b54483c1001085c4ef6193c8d6e433d01a580d3009b613af04014477a4ef0082288c709d2a11d90dac8dae4360836180db406f2037a81cb8120e89ba027422d5c0b5c09ce4255063482fc10c18200210a40858205a21164c360dac8daf436ca1b040d880d8f039101cd41c7e0734272d135e2183087f030604c4828906598707a1c250e1486c1036201b180e440735071f8399c9cb415c47d3434390d10867a067d01a380d5c138a12ed0659460b8986835e131d830a8c37833d018288c9c2e190cf2867c433f219e819f40cfe034701ac40d780d5e04bb24c740b9a85d918750679433e219f90cf40cfa067f01ac40d780d5e098e915385c321a0926ae867a0304919385c3a363927628d8f02fe017e80e48175a0c24173610ac205a11de86c046c3a1b040d8806d606db8449108ec8489120f118513af06c046c3a49a50d8206c40398839b8261a44920d2c069804db09d689c684008477a44910b8486c4038f238f91bcc06c106c3026e80db406de096f8241d08cc1232170e85a002e121705261a85fa02fe05d682d10231c23b419e4255c205a0c141736170c85f526650d5e0b9b0ca6435621ab90cf40cfa035881af020da121922290b864653218040c0430de170c935e098e815450aa08c3a42ec135f851b224bc77d410010aa2855049b1a14d80a8a412e0bb00bce0b9b0536102d10fc216710c149a4935e8477243f0858c2e190aa28550429a815102e6c2e1917dc05f40b9b0ed6074f843043d2c18543d041a091a0c867a067f035d81ace4cae0ab02b3a08028b87449f024fc4bbc4c75240634ee0b9a86ae467d01a20859c32ed0b5c4d0a09188442266f05b916ff0ca743602361d0d8206c4039c839b893cc2d5c0b740578163d06180246211102bb4462c77dc4c4889242fbc2e6c1045095413aa0cf40cf706bb01ac8263a30ea0d8839ba0e6a32ee0ef08462023b24c8521b436ba0b4405a00efd040145c3a24f80940273a146c8ca6433a10cb833d0d7e84d70a3685438816833805b986e78393817fc25ee138c13ca0d881c260b6c32ee0adc05420979861c8653a19490ca28cc7066f0cbb852ba271c279419e819f40d7606b301965182e30ea0a84061508ea21ac51acc867a067d034fc1a8e069e02b522a7914cc2abe0d62867a069f8351c86ec1ae064f4359919f4069e02a10a9e823b245e881d435d9098a867a0d2504014477a1b000db40411422109078200a1b080dea0411420c810604e7416b814ae8a2e19770c4f0b9b05ae19770d4e467d06a289200c3a88eb86928200a2e1d0c300d8706d781ba00dec0e4f0208a2538118e04be48ce025dd11cc8bfe44ef82eec274c1684167c3f1a194c8cbe0313030e90ae23f1a0dac86c11bdd0401480c811d512ee86d644a710d988490475820022e19194c869403560173521940c07091884ce85c3232990c0206020c350c4f15f7119c0bad115a187504be48ce02fec2eb4413c6b742fdc2eb4170516dc241e11de8ca7428b028b8120e8cbb46dd2363c39c432991aec48660d5810ca0262a1869209a349a250430ea0cf40cf706bb01af8198c196624381aca0de886f54360836180db4073506ff8426090ec333865dc289847dc483c64fc30e920da486608009100102d040045c3214b814bc0615044b0187120be15aa09b8279e0d808d87436081b100e3c0e6e21190a0e137d062804a3125a890186598653219650c7c8d77467b86b6864fa17711ade8cf71abf08ee451b2329911ec0a2602260479432cc23b923a623ee15be060902a8a456461d433dc350c15b823a891590aa3061509990ca6430a04329221e19660cf41ac6170c85da02ec0327d231c30ea129c20ea0d848d860da904e409e904004417020bc0a6c04de0c59083f09990907452ba44a436d43ffc0d4c0d5602d4857c82ac05648653a1b691b7486c106c781ce40e701009065da16b066741b106c3c402452bc33dc90d414e454f434984c34305c32cc32990cf2867c433d033e81adc120b435e11b9833d067988f70d6e88e111c6832ca18e033642e190d620d6e030d2179864f432790cb28d6e433d0d76865321ac51acc867a067d035d80d700659431c0c9e8653219e50cf8867a067d01ac41adc06bc030d232790cd019660cf40d0e238d0cf71aef0b8642e6a1ab919f40688238d0509146d1010431d04b185c3213390d288695433d033dc0d620d6e035681869193e8baf0b9b067a0d290cfa06b3018548e3c2e19194c8d0e434421a290cf40cfa067f01ac41adc06ae06bd11b582b7061c8477228d9092c049411f70ca6468721a290cf40cfe0358835b81af4061a464f2327d0c700cbe0cb30c9f42e6a2ebc0c4a061a430a065983128659833d033e80d580d7606b310ea85c3a17808d24100108500857102d05e2199d09774268a13184bfc17e08ca426bc51b412a80952287a170e84be45ed09778200219f01a3c10dc102d0cfa0d710571218306ac0b9b104812ef097f09a505cd433d06ac88a886b8863b05cd83130c9f84978a36877b218f03c04460c6b7c19e86b7435b90cf41a620d648cf70d4d060e199d06d048a0a1b180b5807200b8506c406db890783620daf8653a1b011b0e86c1036201c781cdc112722490b8745eb82f586734329d0db48dba43608363c1bfc071e039c0295d0b8485c142d611318477a124822608a5742d601c090b848d8f0e43055046b3233e834f419e819f406ac06b3017350c1230ea19f4359a11de8ca746db81c001c7e0e6e08922241d0b82849205b78295d0ccc32ee0e00295e226a295e11de8ca746cf21b410d8206c6036d01cd40e400907465da2dbc2e0c146065dc19c852bc1709222015960ce432ee11de8ca745b78124819768a57439aa1b046ff41b1071fc17050b580b6f19770e3f0737040242e142e1d1c8e0e6602eb2194117ae194a11dc848604870cc68200223b90870043908a90a364653241b4219630ea21b61c3a0d5c8cfa0d7908ef4653a1b681b7e073521d306c10e3d0401438f241750d820430043310d8832f0cbb85c3232990cf290f8217f0b864653234392160867a03008180881142e1d17740bbf0ca50a270999069c469d219e819ee06b10356835dc20da435e120e8cbb4236014644934100108544142156c2abe0a2009ef13ad0400440703abc86bc2abc2b5412b025d4361871f4361837ac1b040d801046170c8ca64868a1808219490700cb30a3645c323299186c861c4300819d432cc2e19194c8602213f0c3b03ac01dd41e7407d003ff042c0859c24b847dc28d9170c8ca6433ca19f10cfc867a067d033f80d6206bc06af10a4847724250212a23ee146c8b864653234390d10868a433d033e819fc06b10357035e820da0659433a841c00c388c260b9b08ee43e688fb847723ffc1f2c23ee148c28da11de8498024c8907824a8a3684970a36830a861c836b236bd0d8206c4039a838fc20121706170e8bfa05fb05d68477228d9170c8ca6483d01254125c0a46061d218710c000c2602e6a32bc47dc28d9170c8754075781735148c0c260c3908ee4653211f032cc28d90cea060818750a36433a0185030e4182861d41854112c2b5a08ea8476423701190208c1854112c0c36456b21ac50cf4351e170e871e471fa1b040d8806c00391036bc0dd005d6423b22fd8209025ee085a205a0cf4353e08bc239a19ee1aca0b9a881646af233f833f41005170e84b605ed01045106c12fa0912170a17ee25ee0d8206c40360036bc0822846e08eb0e6e0804902d8200a36bc0dd01032423b220d84bbc10051b0e0daf0208a11b423ac367c1b6e0e3f0457a22b911de85c142e121244122c241e0d821b020d6230da177c25de08028d8706d7811d508ec846d046384118477a373d0dd286c1036301b680db00907446b8475830a099e851b2305c0a12131609681046146c89ae09851001194f040146c3837980dec041144dd0231c4e7433b819de32ee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18472 22567 == neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18472 22567 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = true) (b22 : f 22 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 33, 45, 79, 90, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b39 b45 b56 b60 b84 b96 b103
