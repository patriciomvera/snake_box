import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198828687) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011296305306026116) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 100615985488007) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554))) (.fork (leaf 122713866717087114120544390) (.fork (leaf 13745439023113) (leaf 18143619768329)))))) (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 84628054252200188107210772)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236565) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 22542605918217) (leaf 31338833174537))) (.fork (leaf 31338833158153) (.fork (leaf 89464347826477860678582308) (leaf 90068884532266470469812234)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403519221927) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 64325524299827) (leaf 64324987412517)) (.fork (leaf 64324987412501) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 65425170161715)) (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))) (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992909299906) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 56630687948871)))) (.fork (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933703852041) (leaf 99135754527527676485877828)) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59929625501773)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 130306960629963)))))) (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61028331806791)) (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 122609439695047)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 122609439662223)))) (.fork (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)) (.fork (leaf 46734814781461) (.fork (leaf 51133264076869) (leaf 64327672045589)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 136904298930377) (leaf 142662397276985583665217688))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345490653))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856913489) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151124878140404171691163828))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672183) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8523833403)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (leaf 16980598971)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361)))) (.fork (.fork (leaf 4292897) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4260199)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424121) (.fork (leaf 4473273) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 14698086424))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 116559910174766) (.fork (leaf 14698266670) (leaf 123156980039726)))))) (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 123157516910646) (leaf 12214689846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 123158993305676)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98310608df264442169293e4c7e2c3cd620c10b2c4cf263b6615ea91e4c22942c4a314896e4c788c3fc625e104264e72618023f210fcd85e6c12820c1104a882b6c13b6159b062d87a9c118e37209664c2e6c2fb534c98f28825441b2225309464c30042ce208a50b0883044621216250b04820ec1476159b0fcd82b6c2f361e511ca4c7a44128129498bcd82502629316710f7887ac462112e498410831626c931f250fe28260c168615eb0bf5876cc14e60bf305e58e12643a20a649424c7f8c3fd20a1b0ed987a2a5f1316230b494de262b360ada93c4c7c4c10761e3b0acd8596c174e1da71e008294c2f5a09d294c4c59c412a20adb0b6d8566c1736083b0543858243f5a1e749144cca842db53c898f798b22616620c709a44c7c942e260b0b0b8d85a4c128a16450ed44bc262ce208a50bec8784412a20adb0b6d8566c1736083b069d8afc42c112909869885bc262130c010b388e0242b360adb04a88794418220d910f488582412820a3b0fcd85e6a70133ff10b384a02678020be49804c76cc4013088b0bf44ffc6107608bb0b0485bb41b2208c895f8c7eb4131133f1864c82d1247e31f250b5282b2443a217f30bd987dcc109608911a804fbc612360a730b4585fa24de30a71052c831643f1208909178c58742e2617e30ff1824f42f460a590fc58212c3b6617b310b885c6c45a13b718b89856cc3f661db304398286c42e21f1b1d684e5c63b6615b294b8c5a4c2f460c3290b8c58742bd60a1b05a1830f42fc53a718b0e85c4c60e20b43061e8320c2fc61693050d8a1c63b660b1a9838c5c4c2bd60beb0ed9821cc16361e1b0b4985e8c2fc523b185a1857ac3b6615b317a8496c62e2615b30fd9876cc10e615eb050d87c6c168617e30ee985a4a65631f250fe28260c51612cb18b0e8d9442e2524b18f118248c3fa128b18b0e859643f16084b0ed985ecc2bd60a1b04b582d0c46631fe31e98c357413392d318b7a829d26a630adb04a8494c62c2216089c98c7c943f8a098305a1859642bd636318ed987e2a4c631fd106384e8c62c3a171305f987fcc10161db30439879cc2bd60a1b06b58226c7ca13fd18b2c8bf4616321fe89be8cf3442d062bd09de8c7e8c2d252bd18b8985bcc13e61df30ed9821cc3ce60b1b05f58346c4da121d1853887c943d920ac90b7849b4616863ad18bf187f8c2f4622d18f2985a4a79a3161d0b798df842c3a1df31928879cc1aba0d1b0ff14bd46100216a10bd08260276a3161d0b89856cc3f6616730ed9821cc3ce615eb050d87c6c2ed63e518ff1826746ca30d5d06118e94616862a5184c185a4a64a3161d0b8985bcc13e61df30ed9821cc3ce61e6b058d82fac1a36099d05a187f8c13063391861185a4a47231e1d1c1085e0c7bc135918ed9821cc3cd60b1b05f58970243231e1d04ea82c842d7a1ff49348c78742bba24909548c79f46523167d055f48a4610021f2104d08260269231e230ff14924617ba09d29c48c22943c3a0be513888210c3fea15bd046c49c46180208a50f0e87c4c3cba3e11052988044158a0b95060c8250412420b589f08c300418861ff50699834843d9a15d49908c288c3ea52211843487ea43d892c11848187ea42b31241184d687c2270230ae90bfc4a04613b21f249808c21cc3c3520118f8985eb42da61e749bf0c26743b661e6a9df0c7f142d252be19bb08786a67c30c6304ce48f8614461fe29ef0c7af41a652de18bc1834ca6bc331e104454978643c2161a9cf0c76cc143529e1850d8c7863b661f4a90f0c5ecc2b553ee18f898590c484136e186818274a4dc309db10308316c2f5a22e184638287279c31e4906284b386143a17ad1cb0493863c3a1f3d0b9e834ca61c30a210f2848386133a0bfd06614bd8615163761843982faa4ec331810b044ed862c12083b0f1d8566c2cb60b470ed38307472c30aed05294a5862ebe1e110f17485863b7e1e1104574b9862ce208a50f89828ec17f61f470ad38fc842c120c1d0fa487bb417ca1ed30529481862ce21f13056d8276c2b360c5b041d87a9c118e1609052987bb4183925a186928294a734327210fcd8fc8263430c010f0e85854122a175f0fd6828746c420a749950c2e6c150d22a18fcd87d1a794334a10b384b2863dda0a529a50c7b6c14761f470b28858242e920c1c9f90c7d1c2b4e37219e00828724e431e1d0f6382a9c3cba09130f9e82c4a5a43159b043d4d4863e4a15c5050287de2524317150eda4c4863e4a17131ec08c304198536219f6082a1a4c431e5d050c876643bba1e989110c35ac784308730f8d4b0863d4e159b05a34908611a617029c10c2bb42f061ff49810c2bb42ca60a529fe0c58742e2615b31da0876cc11fa0cfd198048f063c3a0cdd04ee82c4a6b831fc5062c497067b0236c09ce0c200468020a7098e0c21cc3f6521c185cd87eea7d830b9b0ba34bb06133609409b60c58742e263cc1067e88304570216929e60c7c942c3a17130ba18230c11fa30c18f9985a4a4183161d0b89833f4548137418400876845f013b418f92858742e2615b30fd9859cc3b6608730f39857ac3e36176b1ec085a4c3e662b8104618a9062d06099c9920c28643b3122418b768582278831f6d060e4b1062dda1fad0b04491062ce208a50be4820a42c112041841d858227f033c01060e4be06194209809bc0c29c42e260cf10b494ae063e4a1f330efe8330a7b031f250b998260c118525818ed982eaa730317b30ef54a6061622098098c0c566c1075218184ce826042ed61e730b3949a063b660a1b0bf14aa062cc61f789940c2ff4136922818544828727903168305a14b2062b4e3c011240c7b6c14761f471840c25443ca21671060e828742e9216890b044ac062b36099a9980c57ac2e8523018f9285914100a0a649a80c7c942db208589c80c7c943f8a09830f2c484063e4a080304a285a626c030a3b1300c794474030d910b044a8062c123201854882502440308390b9c4f006114a30010f894d006130216f10fd9821cc3fe53001855987acc14a5) (ReplayFast.packedGroup 6 0xa530b5e834ca59ab176305294d35615421fb304c04e3562e262d9905a1825a42bd61db30fc582c6c7202169295aac30042ce21e1d0f89821b415121fb9043487b7412821e130bcd85d8c3f3615a705294e95658aa159b04bd82d1c45023054962ac2f6c3ef615b104fc4e1563c3a37950f2e4c15618021e1d0594822a43b71379586008787413462a950acd8266c5db209410418821a43f720d7b0bbd82e6c18b60ca705ad82c4c2dba15c0954ac59c43c3a097b05a38229c143a0b13054487b743f7130958f8982b1c3d8e159b0fcd82d1c2b4e3f21198acab94183923158600822943c3a1f130fff85f942c2a1e15048a8785c126e178f048f82c7c3dbe1ddf05ef820fc187e1781042082e7410ba15f71902826cc6eca17d90b308357c2e5a1e3504838341c160e159b05cd87e6c10761ea7046d87b6c3e8e3f21060e8cb9455cb086d1cb04cb962ce21f130b0485d243dda0c51052985eb4122130e58f9285c4c2e6630c097b2c76cc2d35376595028357c50221e7d0f92834145ac93d659e7482d0a5acb1f250b898e9942e661f330b4987c6c10e61fb317a84d9962ce23b610f894e9962ce208a5168288a141a2230a505128ae942c1227990bfd8fee418b615cd04ed8237c5472095095d2c22943e261643041d830ec3c76159b05cd8596c2bf617c7045385f6c11f61da705f28231414a617631452856c43bf21eb90bbe8784a514b0d2d1adc4c2962ce21f25045287c4c2c8609af10228582410760c3b0f1d8566c1736165b0fad82b6c2bb6097b0afd8321c168e08270bed823ec1b0e092705338769c12a21ee11262821142cca17450462878bc12220a530b818574c2ec60aed063a834cc183a0aad0441834b411be15b10bfc829a4458a17c50564829944cd21e589162c5c4c4bf21693040188ec2498b08a50b2182f94138a1e251af48290c3d4615f50b368f1145a8a161915428a5825a8b1e2f048885eb418ea15fd061887ee419521f250bd085a845ea239c10ad98791453b13c458f9282b2416620a490b0585ecc17662f509022c22943e8a3b8504a88584475093b85845287c4c15b616db04ed8566c17360c5b0f5382a1c2ff60be50f128294c10da32f91d42c5d7c550b160d1fe08bd42450b167104528590c3ca20adb04ed8566c18b6083b04c38789c2ff616090fa282f94144a1e25052182fd25a0b16710452858941b221e51056d8566c117609870f538b4e41a921df49502c5cb445f132058f92858fc11661705127c4d0162c1209910f284e01612a22289053a4c0163e4a1fc50fd185f8c14361e1b0ed9821cc17e61dcb1c244f7e62e26169304018abe24bf30a71058d8226c3b661e7306058202c2de221d10f6887c2255f30a2310744cbe62c220a74917ccb2043c6a1f9b05834d3e676e23868927cc7c9413b2167d0b308357c44f2159b041d87a9c78023a790fcd87b6c17f6257906168c5e24af308a505ec89e643ca131798400826bc7cf30ba105508e1a476e209809d3cc590c160e1fc71a3c489e62c8609070be38d1e616fa0934923cc58241076159b056d881e617221e509fdcc57ec2ff61ffb0acd8316c2cb6083b04ed8331c61012db98bfd82f926b7308a50f89820ec3c76159b0b2d857ec168e1da705f283074118a08ed052948ae659c20c1c9e5cc5c4c2bd61deb0ed985ecc16360a9b0b498200c44b12f398f5087e84755127398f8982c4c1a260cd30b198294a7a731ea104c04b4e6114a1f130f288232413b61eed062d8294c2ff608c505f2498e63c3617e29d1cc29b410392a398f9287b84142216110f1785d7c3db20c030b0682c54198615eb0ef582fac3b6617b30439824ac2e56162b0eda830d414aa1f349cecc596c2b8d29d98b4c876cc1b1521d98b9e82fd27db3319904a04bb661802167104cd820ec55b309410ff08582245b30c010ecd835ec12820cc10460876e251b31e910f284c3663dd209d505904fd662b46160304e94dd66114a1f1304c4820742d8a396091acc21a4172a15c096acc78743e261e5d172c827b42f5a0a530671834ca5cb30c01040e85bd414ea3f990b3a4c9663c46099c912cc7c943e26165305118251414a61f53182cc2bb4155a081c9fccc27047dc21fb89bccc21b414a527998b388229413220a250b0487d1417c92d999a74858726b330a710f92827242d9216f098ccc59c41336179b0acd87e6c15b636009d4cc5eb414a52a9984008b9242cb122998b0e85c4c11fa0cfd05a1492663c46164c9c4cc2634169928998686821cc1555209992c08286a7e330c5b04634bc663f5a26e09b8cc30043d4e15a70acd87e6c15b6179b04a88d46618220940928cc287458420a52948cc587443a20bf30ff98202c3b6608730f39857ac14360d6b044d85f8c3fc62819068e8b2c25033161d0b898dfa411fa1e531de84dfa62c3a17131b2482d0c19fa20c11ef4c9aa42d252de98576830726bd31671045287c4c2c4a1e250b048294c3c76165b0ed349ba62b361ea69d74c5c4c3d160b1b0ff48f3a6100616929674ce604171534e9901482674168633c90f354c3a62f8a2a289074c5c4c3fc60a1b0b0d876cc2f660b1b054d87d4c2d253d698452825ec1af6159b05cd820ec3d4e1dfb12208a0225cd32a51062c4d9a613a60a529334cd8c42b953a69853887c941636089b0ed9879cc2b96080b11d44e1a61002161d0b89826042b663b510ed9823f419fa15eb05a14cea66f12095091d4c5bc42f8a0a6496d4c7e8c2fc535a98601834324b53169304c18ff44168531a98f9285c4c2ea61645042687f424d530a230faf4eaa610023fc104c04caa61336179b0acd87e6c168e15a71fc04e2a63eaa1e349454c286c3c361db3043982c6c17d62cb09394c7f8c11ba161b0bd9823aa46531fff044687c34167d35298fff82c5c3d1a09969494c2fd462531e511bc48261a7c532241040e4b8a62dda081c9b14c58741aba17fd14244a8a614e23a310b78488a62f66172a9e14c7d1413112c29842c831641b0608909c14c33cc143624b10ff1480a62e26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9810ad987ecc2ce60aed0ed9821cc3ce60a530af587c6c2ed6165318728f27474a125238f898908c67062623052985eb417ee0c610f1f4988e3c3a17631611834b413da15b11bc14b08e183a344306894908e100208a50f898590c196a08b5053687a4c2ca61ea3056982f642fb23343048982c4c4e4208e30fb182ef412ba3243052182fd41a222b43045f85cfc2e3e0b1704af8213c2e6e1df70497856bc40520c031c6a8c3943e3608731a6a4ad0e2c1a2b1c99a1c78741a5a15b114a18784c2ff20cbd04f44a50e18021e1d0fb18204c3cba08690fdc87b043fb92a438fb18e04264871e1d0aea87d8c117a1e129a21c78742ec608ed0489856c4134617f9065e879726f070d330bfc85af412b209e899c1c2004114a1fff1b81822fc2e7e171f058b8257c109e17370efb82a8417b209810ad7856cc693a1db304ba832ac1a1924838f0e85cb4143a0c1d139c8fc0e12fa0d7d0f2e4dc0e423a351d0400822943c3a1f130b3087a84523a0d6705bb82fdc7a3a098105ec85f64182208350fea856cc18a21db304d58a3f41a5a17f70ad888ff42f5a09ed1f7e8294c19a21763069988d642f061e5c91fec30043e26081d057685bd414a60a751fac87b045cb13efd8f0e87c4c155a17ad04f68793414a608230bb1834cc3c2617f90b9e827a251fb0a1d187ec5eb46cc920fd8600878743e260b290b94822a4177215f90f518b3527afb1e091f768a0442e5a359d1f3e8c5f62eee166106274f9f6114a327d113e8a9f479ba15ae953ec58345fb9327d8486887b244fb08010f92822942e2620bd0b06822fc2e7e171f058b8257c109e17370efb82a8417420d051df68e704130217d9056485f142b661fb30b39824bc3b6608730f398300c2b9615eb0f8d85dac61ca3c9d1c5ec2994168609451528482f610021fff149e8b3742cc20aa105d082c5c12be084f0b9b834341302397106554a4f610021f25050685c7c162e095f042785cdc3bee0aa105d08e70413020ac90be282cc42e22096d05d989a3414912fdd8600822943c3a39dd0b94822a42c9e1f0f1c2682f642c2233a89ceec3004114a3bed0bec82f643b5e1fad0b088d1746eb92add84528363c155e3cdd85ec8efb259bb0c01045285ddc17ee3bed0fd68584468ba17d91baec250410620989049d834ec1676173b0acd82e6c3f360c5b056387a9c18ce16db0ba38356c16f61e870b1383144103a235904fa8b56268bb1f1304cd85e6c2b361f9b056d82d1c174e15a70628820742dea0aed10068fd6414a52d9d8bfe826726b3b08a5158e8313c117e173f0b8f82c5c12be084f0b9b877dc77da0bd91a4e856ba793b161d0fde8ba32693b08010b0e82a84174209811d54859cc3f7a0c7d138ec79cc763b176b04ce4ac76423a351d0b308f4762c1e0b771c8e4d4762cc209f6928ec79cc2ed5391d988e8a4762cc20b56988ec79f47c39211d8b3085bda7c3b08a50b3085ddc1ace3bed05ec8bce411ed221d8b89879ac1ad61db30439857ac3e363d811e748c4827fdb161d0b89823f419fa1f429df6c229417ca15fb0bfd8566c18b62ed904ed8254273db0d050f924a7b610920b4c98f6c298443db08610efb4fbb66b1a2aed0afb87a3475db166106af4abb62ce21f131366881b43f5a1689043682a242bda2c6d12e68ea343f3615a70b338294c1a661e1d1f3687974158e159b0be38229c1a2616430f4685df27cdb1e1d127082af41a2608a70acd82e1c3f0e378d10ea4b1b618021e1d0b94822a460aa244d04bd481b618021e1d0f89886b41652172904548ae343f361f470ad387fb4709a159b04bd8be34177121ad860087c4c5e5a08a7065382a9c2b360b9b0fcd8266c3d4e0d3b06bd87d1c12821fed04188813413112f2d8f8985c34465a0913068987a8c5c59232d8f0e8590c3ec625cd0f2e87a8c158e0b130acd85f1c2ef92e2d9e1687e6c3e8e15a71cb087fb2645b31c10f8d488b667920bf29e16c78743e261fdb067d85e1c188e1ec706c687974197a08bd0bfc856c4139a08ed052987a9c2b360b471dc6497363c3a1f130bb187d8c14a61e5d0ad38db363f361ec69366c78742b3a179d04d1893341226176311468ed32499b0c0104538329c2b360b9b04cd835ec128208311b464ed3618021e1d0f8982c4c47821edd1d268250410621fb904bd82dec2b361f9b0f5387e9c6cd13a4d8f898266c2f36159b0fcd82e9c2b4e36689226c566c709b1f7b162a8238c2bf1204d866087ee45f1b1ea31cb04de362bda0d8d04e64ee363eda1fec95c6c7f6c19f609f90afc8238c2b61358d8600859c43c3a3b0d0b94822a4129a3a549746c31f41339368d843487ee24d1b17b30b054ea363c3a1ec71ada87972451b1e1d0f89821b414a61ea70ad38566c3f36097b045387b1c3cba09a315aa4ec3618021f13118a8c2546f2a38550fb1881d47e420a1d0fcd82d1c2f3627210acd825043d461ea71e068294a441b172d0efb4f03610621fe104c4834ec173617471806c2bb41039200d8600822943e26164315ba87e6c2f360b7b0f638250410621fe104c4824ec1a76173b0f9d8566c17360c5b0b2d87a9c18ce16db0ba387a1c2c4e086705298314412a20a1d040e87a8c13a609f50bec8b5643e052b758600822943e261643059d82fec2d0e0a270ad387e9c7e420be5052985cb42fb21ea304e987c0c2c2232f904c4820c412821f9504cd8c1d62b360806903ac59c43e261fad0b44821b4151234b51ada87e6c7b6b15a7165a8294a6b6b0c010f0e85e6c1ab60cfb050382a9c4e4209410689832f412fa15f90bca826e42b812cb58fa38b7a2696b0c010f8985cb41a5a09ed10ea8566c3cb60807045385e54426a15c104a08766c2f360b9b0fcd8299c2b4e2de10529484d63c3a1f13181a8294c134e15a705cd87e6c2fb608fb1dea856c4137217f9065e8784a606b23d50f09826e477aa1f9b0b338b78277ab1fdb067d856c43bf123d58f0e832f449c216670fcd8e7563fb60cfb0ad885fe243ab1e1d0f8982f6c3ef61ea70633856c42ff2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37fb8f92834c43b8a0b7895fdc200c113133fb85418267247f70c010b388266c107609410b0483504536531fb8f8d8c39243f70bb31f7dc5ecc3e152efb85f28f5a42bf6159b04cd820ec14f609410b04828e4175208310edc4a3ee2b661fb30b39876cc10e61e730af587c6c2ed630e5107048dee180216710b968a5ec12823a7b1af14a5ee3c3a0a5b1ba98596c1afa097d0ae38797274f71fad0b04820ec14761e3b0acd87e6c2cb60b47045387b1c3b4e24829fddc59c4114a3ebb05f28f5a42bf617fb0acd8316c107609db0b048efb42ce230550444825427d771f25045282b6443e60d0505d08598415422b3b051487d9c11ae168f06c787e3c159e15cf05ec85f643e1e2e4b05874acee10021f2504528587451b616290f14824a41a5217670fab87a3c119e1ecf05478213c17b217d90b9685c3c1a1e244b0ae28d54c149e0c031eed876cc1b1639db0b8d85ecc3ee6084b04658976a7bb717730fc587d2c4bb738db16144e76e14e21f250b8983264113209e104a285a4c13060c5904258312c2f6608730bf98332c445538db869882de251b70801053887c94114a2ff31dcd88c6c2ec21f61047082bc4172e0be71b8982c5c17b217d90b9687b9c15ce244b0ae2859a410b235530fc58212c3e2e1db30bd98300c11160d8b0b8d82a642fd230e50b548e4c469113b9b8400829c43e4a08a50b4085d443ea20cf105db85f5c2e6e0bd90bec85cb413ae16d71225857142cd2355305bc822dc3e9608cb0601876cc2f66088b0af5825ac2e363c9d187282d0c50a617e8918dc20043e4a08a512f587fbc3dde09ef0ef78260417b217d90b96856cc3f6616730657820bc48961db30439879cc6aa60d8b0af587c6c2ed60bef18728f27418060b43102988304194a2deb8fcc8d7ae2d52089892f5c20043e4a08a50b0e85c4c79961fe5040a830543c3e09df1a098257c2fb215c50b3485cb42c5e244b1af18d54c155a0b5f06018a9ac3e9608cb0665876cc2f6608730ae582cac2fe6171b062585ed443a230e50532825141a322e689535cd4ac61ca3c2b1ad582fcc2fe61ff30ed985ecc10e60b2b0fb98212c3c9609b50fec8250c181a0b790f2c834c4112135ab8b89887446d9609831255876cc2ee61f8b052587cac68a639010fec834c42ef2089105e98e04a49570a710f928572c16560a650bda879141a3216f1062c834c410960b790bd98592c3fb1352b853882c6c3e36089b0ed9821cc3ce60b2b0f258202c2f6a1fd904f0888ae52120b789e15c7c9461ca33cb05f9876cc111615cb059585fa4136a17b5060685c643c32281299e5c29c43e4a21d11b658260c6c920b430f22857ac2de21db306988d14a6d971f250b8985a4c128a0a651e298572a7997080104c0856cc17661fb30639859cc3b6617b30439829cc3ce60d8b0ae5832ac2bd61f7304258232c3fe6098b0f8d8252c2ed6264b1a254b92e2b8a166912c94992e14e2171304c282e1411e22add0b348b0a268971fd91cc54912e180216710452825041336179b042d8566c3f360c5b065d825ec14761e7b0b04828e42fb225d29cc5c7c9444163c1312a982064793a330b065287a94178a1dc51145c29c42c3a17130fff85a4c2de20803044c8330c16860a990b5482784133a0a8306864cc2e3e4a161d0b89887444b2630e505b482994133a1e4504a285ff47382169305a1834c43ba61f789105c7c942c3a17130ae2859a416f20d311b2985bf44b261fe897f9c20043e4a161d054e8315c18ee0c1f1909826042b8a166905d98fb4c63e717b30465487ce2eee0d6705bb8583c16ae16f70f928b3cc13de0c051c794b3ce3e4a0af706028a3ca71e709f71479c30042ce21f2516d98250471a6215304cd85e6c10b615c50b348566c3f360c5b065d825ec168e08a7051d8569c3cf61609051c8decc195217e90445876cc14961f4b131987f643f421779110682e8c75a537b38b3887c4c3b720bb9054487a8c7b673961040e4b6ce3e4a0d4110d98571442a529b38f048e702636717d10f26486ce114a17d910a9820042c3a16691319876cc1116353311068303c3eee391d0f3e87a842faa30530bf4826042d520bb304ce883042f660d63067582cf26a6716711aa98a0cc2c1230951c2a820f4181e22330fbb498ce100215b31a298c8ce2f8209809119c5874111630531e4e826742d5217e89419c20ec14761e3b0acd87e6c2cb60b47045387b1c3b4e24830efb82fdc2c1a391c92e9c59c47e42379505448934a43a71f3105bc4fb4e2c3a17130f618570c2ef13ad38b38822947e42091305448268c2fb224d38634876e271a70c0105de879f4441a37530bbb825026ea7099b0bcd8caa42b361f9b04538569c4e723f209aa9cb94c6bc52553845282f642fb21fce98a9c5f3410fd2153845282f6411ed2e538fd68c3f26ca7080104c082ecc2f661f7304258b0a278a71db30f988d14e14961f4b0fec82de250a716a910604c14e602608009029c7c942e2615b30fd9876cc10e615cb0af587fcc3e3621d118728e2f24b2708010f92826042b660bb30fd9831cc3b6617b30439829cc2b9608cb0ff987c6c129621d1187287f6414ca0b790f22834c4738137138400829c43e4a08a50440832043ec208e105cb8315c17ce3c9d05ec825ac3dce17b30b3485714109608589509c59cc13013213845282f6414dd3c13845282f6410dd3413845282f643d5d3813860687dd2502723f105324c04e12d60b6b0bb585ecc14e61e7304658252c2ce61fd904c082ac416f135e38b388fc84143a1f9b05a385d1c2cf6159b05cd828e410760d3b116c8582479c7083104c44b38e1802167104528f5f42c12083b061d828ec2c761e3b0acd82e6c3f360c5b0b2d8796c15b6097b0afd8321c3c8e0b470ee38209c114e0ba70bed826ec11f61e0706c38249c14ce179b0f638221c3b4e0be5056c883f412820d4112418948c103a31ed16d18ad0c67052da38400822942e261f13045f85cfc2e3e0b1704af8213c2e6e1df705ec85f642b5e092f19c182a841806) (ReplayFast.packedGroup 6 0xd310b31833e26edf092d049f49dbe3e261ea706338855a66df16f3050d87f8c2fc60b390b3c831c272df171305f987fcc10161db30439879cc14361e4b044d87f8c2fc608391637c588c482d346f9a63833b46551386f85a38a1be2b3638089837cce441339206f8b0e87f8c2fc609230bd182672775f1f2505e28218c4d0222169ed7c248c14c6099c9ad7c20042c3a0a290f14824a41a5217670fab85e3c119e1e010b8e8893c3c12352f0f92822942e2609d90bf48222c2d161db3053982c6c4c9e091b054785f8c3e0a088f1697ca79c77a1352f853887c94114a17130f8988b3c13b217e9044582a2c2d161db30439829cc17e60b1b15678772c17d6091b10e885bc42d261fe30bf18574c104a1dd3041182994168608450afe82f942bf61dfb0acd82e6c3d4e17a7052989b3e10da09d29d67c218c2fc52acf98fb8abdc2e1d22cf8f9285c4c53ce38cf04d28bfda719f0a710f92827642fd2088b064582a2c2d161db30bd9821cc14e60bf305798772c2be6091b10e885bc414ca1fe30bc48288c4c61264f853882fcc3e9637fb0b784893e3e4a09d91a274b13e512e0be49a27c7c947fee338f15c78329460121713058d85a4c562e080d11474ae3e642e358e99c7c229453ce088f0f828f79a6b1f17130b49880243b660bf310e889a3c2fa63ef10bf149a3e3e4a0a650ee5821cc70ed228f8538859c43e4a08a50b89880243b660bf3157b8885c2e1e0a8f0f828223c2fd20a4506228322c1516168b0b7885ecc10e60a7306c485bac17d6091b0b0485f8c10760a3b0ee98566c3f360b43056d85e6c6fee0a029807c294c164a0be49ffbc5c8465ed2ff784a988f9a6fef0c010b068213c172216510f2887d0412c209409afbcc25c2e2525f7860182d1273ef17e315f08230a63ef2ef70452487de44820c1c9f7bc574c14a52ef784e282894442e0a8e9d7bcb3dc18012af7917b85c4a65ef3377158b48bde3f160b1b18b34b3de3ca209510b488d46271ef0b1b147bccf24118530f796b382c6a41ef0cc31674822625eef1db30bd98572c13960c2505324cdde2ce2080d161b85c3c6a6e160906c48c1dc1a1e0a710f928793c56ae16f10f228c01470ee08730bc587c6c3e320b091efc4e1de151617e8943bc97e47bf130778452878742c862ab706c885bb4634e1e510ba282b6c13b6159b062d87c1c130e1e270bfd822d417ca1df50bfa82c94157a0a42955bc22943e261e1104a882b6c2db609db0acd82e6c18b61dbb0f5387eec2ff60a1918d385d1417ca1d9905928340c14a53537841d828ec2b361f9b056d85e6c18021e5104a8834443dc2325706878204472913c378f488d462586f16711af387e6c2f363ed7123c822943e260d8904928264461ae1e51056d8566c3b76087b0f53830643eb231a704628310c14a53ed78b388229469ae0adb0acd820ec2c120d89186b85d14634d34d7860087944638e169104a04c35e114a092504c882f944c4e1e5093abc348c13a224e695abc5c4c17e6080b0ed9879cc1436089b1cabc7f8c2fc60a231de84855e1a660a529f2bc20ec3c76159b0b2d82d1c3b4e3196992bc7c942e261e4f1dcb8859c10b20ca50f8c8362c17161db30bd982c6c2c3625a69dcbc5c4c3f16084b0ed985ecc1b160a1b0b8d8840477a217e298cbc8ae43e2521978f9285c4c6a8e17e904458322c3b6617b30fc582c6c171621670b498251457f5289785628294a612f15eb050d8330c3ca61fe29b8bc569c6f323f209d8bc7a2417c92b178bf48cc5e2e26088b054585a2c3b660873053982c6c17d6091b04618b85e19861fe30bf18774c45a12a17869d82622642f3009058d4885e2e261f4b058d85de4482f08630b494e05e1716398106614c05e3e4a17130b318ac9c14361db30fa582c6c440e177891f3cfbc43fc53de785478b79e7de22b269af3c59c43db60a3b1a024a79e2c463567147387f8a7dcf39e115934bb9e15da0d329b73c7a9c2b4e1da70acd87e6c2cb60adb0bcd878ec4ecd24e78ff1832e451cf161b0bd982d2a41cf0c0104908588411b13767860c87d624ecf0c010b388794412a2169104c88ab625acf1db306a54d59e3e4a09050b11859143e7131678b498859e3e4a09831ae04b99e148a17389b33c784412a1266784ed8fc6414392a678b048c99e1802088d0f28825443d221fe104a04e19e160a1f249433c2fac774e08730fd1898e25f4f0c3d04ce4de9e2d26222104ce4ee9e2e2615eb05f5876cc10e60b1b0f0d8969e47c216929cd3c57ac6c620a5898d3c200414e21f250b0e858a41a521f570f478223c3c9e0905069187f8c1436161b0ed985ecc17e60b4b0b788774419712727850d8d6443c352b278f92858142cc617e29e93c79443eb23527969082b6a4a4f0b9b0b6d4e49e638e08110b6d887043b313e27850d8b89e3b6615b31ea34989e2ff60c5b04ed4a89e3c3a0b351213833743cb92c27850c8c09a684f0d49060e4909e3c3a1e35045e82cd2604f21c706004809e179a093e9fe3c79a412d238689be3c59c43c3a1f130b2187a4c1266081d0b4487eb43d321d990eee82c0a638f081104a84871e118216c10f4c4bb1e2ce2099b0bcd8566c3f360adb051d82544142216089a63c59c43e26179b195487e6c11da0a3b0ad38fc846f3216089da3cf9e410012b478fd087a8469f23d47840087e847a713547845285f641a1d3947845285f6415cd3147845285f642dad3e47845285f643eed3647853887c942e261e850b2f822cc14c93c478400822842b4209809223c20043e4a08a516718feec2bb208610bbb8841c13ee328706b38303c2c1e16f705bb82d5c3eee26070eec823dc114215a104c08eaa42ce62a87928e8f272650f080106b38303c2c1e16f705bb82d5c14c208a10ad0877dc130236070ad987ecc2ce60c030ed9821cc3ce615eb0f8d85dac61ca3c9d06614841e121a1e0d0efb8d81e46f60bf69303c30042ce22efb04524c81e18060a989103c2f142d253c07848382c1c2e0e159b0fcd8316c158e1ea70fa385a9c4905)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db304398286c1ad6099d043e87d743fc555118b38822943e260a530f1282bb41a66276f05338566c17360adb0ecd830ec54cd4e118b3887a9c2b4e1da70acd87e6c2cb60adb0bcd878eca4231e5119338e80284230b91045287c4c9fc21e510fb682b6c13b6159b062d8261c3d4e0c67046387fd478020a53060e833341a4a0d32a7f0c22943e260b910f2882b6c2b3617270f538319c2dc63c010529834945dcd7de1853885c4c3ffe098505b8823c43b923646a2f0c29c42e260d85041c5a78614e21f250fff85db417120c4905325fb862c3a1df315e8879cc187a0d1b0bf159b862c3a1fa30bf18286c12361db3053985c2c3cd6168b04ce8a2a411d226dea670c7ffc3d6a0bacaa70c58742e2616f304f9877cc3b6608730f39879ac17d60d1b18af85f8abec308010f928587469fe43210ff282054142a16170f1b8277c12021701058e87c74e2c215a50fd28874417e617f30ed985ecc14361f0b15938a46411d171618f9290184713e09d93190829c43e4a17130ff18286c2c361db30bd982fcc2e161e8b0fc58292c17560b1b05a5823a410721f3912738d59c194a0a45062285ec42d2616f10ff48260c53da1658a030ca0448d421fe3050d8586c3c360d1b0ed985ecc10e61e7305f987d2c17560b1b0579856ac3b961df30f9285c4ca342169305e28218c14ca6fc10bd887de43c72325ea8d0c7c94dd420a6504bc879e43e996ea1853887c941a8a16f118d48987a8d436321192f95284b9422b26a550cebdc2db626e105cd87eb42c222a16ae50c5c4c14361db3058d8f7a2a9430a710f9285c4c11260bc5043185f8c1436161b0f0d876cc2f66087305f987d2c2b56081b0ee587de415460a65069885ec4189a17090b7858c861a461f5ea190c7c94a1821fe3050d8586c3c360d1b0ed985ecc10e61e730ad982fcc14961f4b0f3587bac16360b8b05a587b2c3b960beb0ef99688413b22298ad10d0084a8425c21041c8a044a482784113ab8325ab8430801053882d442ea20c70aa10c7c94114a15a53810990042fae1f050eeb5c086107221d10f9c9e102804308792a6082da49f816fc18f98831c29f831f250b0e8267413b20801053887c942e260d690b34859842e420ba104c085d8411c21f670f0b835c43dce35290b319f30411260bc5356082994b5820ae705a2858e4150a0afb0b7d8566c3f36099b0f6d8d35ab58317fd064c5ab063e4a15a5043887ec415721fd90fbc5f3062e2616930efe82d0c12ea0b82aa60c200414e21f2505a885d443ea20c710b528aa02a1830801053887c94114a2811232082d442ea21f5105db965043bae1f050beb82da49a820c710b528fb9c3e964a01043187de29a8316f30ef9876cc3ce64a01068d8eb3ab2831f250b898588c6dfe17390ad2831c42de61df30ed9879cc3cd60b1b068d8877a8c83080130c0929043f824200a520d2104f0825241aa20820043f82080105d08ed1c130221fb04745510610023b710bb495002f08308a505f387c142bcd484184008348c2c4609230fe082e84ef023b71064b82602ef030801053887c942c3a171304ce825ac1ad6176b0bd9821cc3ce61f0b0f8d859cc11d2169304c0880a43f8a1f6104708a2c2d3031f250ad2821c42e71518199ef85c4ac3030d6905b490804cd020d230b118248c6dfe7800b340c7c94f90216a51f738292c3e964a010fec8218c3f621f78be40c200414e21f250b0e85c4cd20217610470828041ae247010bf1835e410c609792500876cc2de615cb063882994705209531bd351c063e4a161d0b898286c2c361e1b0ed985ecc10e61e6b250082e2c3d961dcb04ce8224c178a0a6506ae8cfc2d2030801308085f8c98020a1ab080c20043e4a17130431825e494021db30ae5829941742095304c08c8b42d254a018b0e85c4c3cd60b1b18375080610020b97114c857ac98031db30ad99500617420980b200c200473fe0a70bc00c200414e21f250b0e85c4c597e169305e28218c2fc60a1b0ed987d2c2d560bab0f35826741a7a3eff18ff8e7fe16a21f510b9c4c7fe131a1f310fa64fbfe12721f310fbc4dbfe2e260d4b05a5876cc2f661e6b058d8586c43bd34ff8400829c43e4a27bf0b4085d443ea20bb71a3f8276442fe307f136f88dfe2e26088b0b45876cc14e61e6b058d8246c43bd217f94f38d37c2fd2088b0545876cc10e61f4b0f3582fac5cbe08f89a3fc7f8c12360a730b4589b7a60ff34df0bf48eebc111628711bc049efe10021f250b898d8fc19020b971b9f827642fd2088b054585a2c3b6608730539879ac16360beb048d87f8c2fc62e5f120b4b2fe2c3a0b1b0f8d876cc10e60a1b06b587f8c7b5e17e29b9fc7c942e2634df04ec85fa41116168b0ed9829cc14961e6b058d8246c1072206f14f385a4a6c7f1f25111f827642fd22f61114c488fe3e4a1713116f8fb7c13b217e9044585a2c3b660a73052582c6c12360839169785f8a67bf0a4b0f258252c3b66087305398286c3e360b6b10efc81bc2d253edf843c8dc7c53ce3016936fc7c9413b217e8956fc7f8c58de17e2916fc7c9469be09d916f34d37e3e4a161d0b898e27c13b217e9044582a2c2d161db30439829cc3cd60b1b05f58246c3fc617e3172f85a4c62bf1dd30bd18f4c416852e5f8b0e85c4c3ca60c2317d382d0a64bf1f250b0e85c4c3fb20a4b0f258252c3b66087305398572c2bd60a1b0ff987c6c16d61fe30bf1887446d3e169304318774c2f46389f04ce8357413b20b429b4fc7c942c3a171304a98794c1846209f1c4f8267413b221709c4fc229413de1f0505b74827e3e4a0c7904ec829926e3f0a710f928e5bc43a23a1f049c878e4148a1fe30b788286c1a361db30f398292c3be60839130fc34c418e13a1f8f928afbc503e086319b782f143b661f4b1c0fc7cc419f1281f84f7820e41496094b0ed9829cc14360b6b10374afbe2e2621ef041c8292c3c961db304398286c3e362f890ff1487be14e21f250b898cdbc3b661f4b058d85a4c2c461fe30b0d85ecc16960ab90b6885bc43b8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3080bb34c22943e260a250bb18b13af4d3161d050d8786c3b6608730f3582fac198608c305fe8cfead8d3172d053f531a6c8d2161cba34c587440de6469843e85ef413397869ae1082d5ab0d30801053887d8411c21658a834c7c942e261fff2e5897ca4112616530b228588c3fc60a1b0b0d8786c3b6617b30439856cc16961fcb0ad582aac17d6459104ba9f2a4835208f70f738bd441a1a2b8106618354ce1520baea0d4c30043c3a1f1305c88794415b609db0acd8316c10f61f0704c387a9c18ce17fb04638f004c7917ca98ffe82d0c41d20883055685ab411be44a98f899c4249c224a911e008f6cae153080104e882ae43c9a1741054a57ca6a30236ff2d9453ca6168e08c70acd8316c107609db13b356ca614e21f250b89825d4a85208f70f738275c9452169316d48286c3c360d1b0ed9821cc3ce60bf30ee5877cc43a26a292b1482994148a16f105d78274459115629853887c94194a0bc5041294d42d4530d2305d7528a62c3a0b1b0f8d876cc10e60a1b06b587f8c2fc6092319f0550a618021e1d0f8982e443ca20adb0b6d87b6c13b6159b05cd87e6c18b6083b043d87c1c130e1ea7063385e9c2c8e17fb04638f004bb9263c9852997324122a5448aee4c20042ce208a50b0e9f1249e92081d050e834041ace166d0b7687db42c1216c505f282714144a0be70f988ac9c2cc60a1b0ed987d2c10560bab067c823341a7a0d550eea87cb2b9931671045287c4c14a60aed06928310ca892081d13b782f9411b22391388490844116a1ef90f448c4229e9308010538859c4114a7c49040e859b42dda16090f0485b1417ca09c50512965242ea21f510beb8ac9c2cc60a1b18f087de2b293171323f89192412461fe3050d876cc2b660b1b0b4d85a4c3f460c3317a89ce228c9361b12c24876cc2bd60a1b05a187f8c2bfa082322245f1262ce21f13043687b4c61ae1608aa24c2bb4188617f4a224c22942d8a26ceac24c29c43e4a161d0b8987c4c17e61e6b058d85a6c2de2099d0b49820942ba617a306198294c2cda086d040e5ce2618020a710f92878742e26088330d88257412461fe3050d8786c3b6608730ad982fcc14160b1b0ee582aac17d621d10b498574c3fa61e83041982994108a0c45052285bc41b126c890f0a82454135e0b9114945b2263ffe76090686832d410020c010f899c4249c224a911e008294cf6120d1105c887a4414921fcf04988bb1c13020d4104a05ec262ce21e1d0f2882b6c3db6159b0fcd820ec3e0e098705638591c2c1208b50f2e821b417ea0a1d0b6a85d543e5971098600878742e521f290f8782e443ca235270bac5d82618021e1d0661857f417fa6c09059487ca43e1e0b0f04cc82e443f7625270f285b0263e264e111e008294ce0121e5104a882e443d224f110ed75c0262ce20adb0b6d8566c1736083b069385e9c2c12086d0ed18274a8fe316710452878742e261f130fff857dc2eee08f73a38877dc81e2088330d88257412461fe3050d8786c3b660873058d82aac17d616930ae987a0c9c220b911e008294c3ca20adb0b6d8566c1736083b0f838261c158e0d270bd3879743b46175505fa87fd4116a16ed065a85eb42c120d0d0b628330c2bfa09d2a078c7ffce3621db332289cdc43c360873055582fac168608c305fe92dc612ea0d0cb9b8c58742e2615b305f982eac3cd60b1b3228826742d26161b0f0d8c1c474e217a30bd9821cc118615ab0555825d4ece15e718f6d8d79c2c220950bb38c200414e21fff068682ad43d6a17f706918793417a21dd104c085bc412aa0d6d045882332e8e316710452858742e261f132158986c4e3621db30f3582c6c2d36099d0b498c1c42ba617a304618583417ee4e11254882e4478020a530f2885eb415b609db040e8566c18b6166d0b76820ec2ff60c330b04827142d8a0be4b8d8c286cb2621fe2b0d8c58742e265ab10b4982c6c3e361db304398286c1ad62fa70bf156ac62c3a171306418774c133a67110bf150ac612463e270ff1572c66fa2443128c088dfc6dfe7a31349882d5c568e0a710f92858742e2659310ff18286c3c361db3043982fcc16360beb0b498260c3f8a0b433c9882474135249911b148a2c44dbe17111fe3859a42de215d1041c8b99af2635d512c28564c61a4617f6b498ced1c10020a710fa897084d3020aa90af4998c43b661e8b0ff48abdacc630a1b238885f8af46308010538858742e261f6104709fd443b660a1b0ff18248c405222f104ce8cac46f9144318400829c43e4a161d0b898224c2ca616450b1187f8c1436161b0f0d8246c3b6617b30439829cc17e61f8b0525879ac16360b4b054d8772c15560beb06b985a2c6d824591296887d8411c21f670f0b8359c2cc276d106c182d0c14b21dfd2768c25a4133976d18f8987ffc1a1a1ffd270892a443ea63c01182c8294aa5a3475115a38587491a20d8305a1877f475d2099d04b4829642fd20b110f548798291a31fff068685fdc3ffa40d18b5687d4afea31f250b8987e2c1636169304c187f142cb14751853887c9443a20a650ae285f14a6a308390b7885b4411717d518f6e82cd2baa30a710f92858742e260a1b0b0d8786c3b6617b3043982fcc3f161e6b058d85a6c2dd61dcb05f5826742d2608c305a187f142f460c0d06198280c2eea0b6d062289f243cb216f10532824643ed209091100591462e261e6b058d8877ab0a30a710f92858742e261fff050d8786c3b6608730bb987a2c3f161e6b058d85a6c15560beb04ce85a4c11860b430fe285e8c1a1a0c03061987fa44f922a990424822428b230801053882d443ea208b8a4c8c5c4c3ffe09230ff18286c3c361db3043982c6c15560beb0b498f60413060d0d05fe82d0a952308c73e488316c3d22429184ed87942f9230b4704638566c18b609db0f28825441b222ed8bc48c2a244cce0950b448c786c10e6090b0ee59f782c123159b0f2382d1c74715f1185638566c2f8d4f118600830442c223ed8b388ce7843cd547118b0e85c4c18c61fa30b4982c6c3e36) (ReplayFast.packedGroup 6 0x1dcd055b5291614e217130b78836143c3e159f06b7911142e714c45865e82fe2e88b1e6d37425511617561db304d5511161002161d04d487aa443014845862d85c1ae08b16a306be82c4ac08b0cc30eda888a43bd55f858b0e85c4c3cd60b1b0b4d8a5c4133947858f928286c3c361db3043982fcc3b963599053250e163d222ed8bec2c7c942c8a0c451d389338414060ab50f26516163fc625e10b2656616c1f21712b4c2c76cc2b663c46b8c2d1be4a1095185842a878d2c30b1f25041282db418655e858b9190342dd0b08c306198bd942bd556858b788771446014685843685c347e415a858b0e859ccb3f21e73061e8ec72c50b1e1d04cd8296c2b36165b04538571c7e060d12b242c7a345901448585468d99af10b0aa72982825f41a2548858f92857143cb15085a50285c4ac10b0c630fd19afe2fe0b170d270857c162e9a6f058b36917e29e0b1e8d0fcd89202ae0b61050f9259c163caa1f4ca382c318c169a09770b3694c1445420c1ca982c78743d8e0aa70f2e8344c15ba0912a682c787416aa1f6d0f1a834d4183a16dd05a3879742b360ac6a882c7d5412816105857c82a9411f17e0586b187d32bc0b1f6d22fc5b8163e4a0a0505bc5d8163e4a0aa50b529e1a28c0b16550fa65e8162f6617ab0fa65a8161a0a0b56a502dafe411266204a902c574c2d256205bd7c85872840b1e110ecc5f016160a2da935fc5b016180208a50f898257417fa17fd0f8b82b9c3c2209510b6d82e6c3f760c0705438e19cd7f215d3052985eb4158a1e7505cc827043f296bf9aa7c92be297f31f1b0b495cfe695220a1ca9fcc5c4c3ca60d530f265f7e63c4608dcaefcc56cc3f661db30439857ac63f60cc2a2fcc223495220c1cacfcc56cce3f21fb2a4fcd886461c971f98ed9821cc2bd61f1b337c5fbe61456162b0ed9821cc16360beb337ccc394118546f998389aba2f5f3099d30d88a3dc3cd54af98b0e85c4c2d2635f70ed9879ac9402099d0ff18af84570154f98b0e82c6c3e361db30439857ac14360d6b11988330ac1f30a830f4197de2fef30a490b7857de6eaf21692b7bcc7c941a0a1f2505828243acef3099d064185a4af6f30a3d046156de63e4a17050b0282bdae6f30a1b0f0d876cc10e61e6b058d82fac92f208c2babcc587416361f1b0ed9821cc2bd60d6b1070525e62c3a17130f4182a0c2d262b8104ce579e65c4e0a2ab73cc220c1a654e798f0e9c9e43e2556798f0e87c4c162609130f9e82f0c2c661ee2b93cc770c17860912b13cc2294f0721ee50f3285d94141e64790487551e66f123808b23cc59c4114a0885064282bdc3c1e1f770b7b8303c16ae0d670b07857dc2eee1e7d285c87bc43c120a1117638254415b616db04ed8566c17360c5b0edd87c1c130e0ac70f538776c1a761fbb0bd38231c2fee1f1320dc8cc54143941b98f0e8284c182664b90b29821b48892081d1b70826243c06166d05fb822d42c627e590f2e85834162a3027374c8286418aa6358b25cc78743e260a53057689dbc2f060c431310542e6a4720d2d06099bce463325d18b79cc59c415b616db04ed8566c17360c5b05ed820ec11761dbb0f838261c3d4e1fbb04a38231c2c120d91060087c4cec720a530f76823244ede081d05d8829b41a421e110efa8310c3f6a3240bb1cc30042ce2380905d8835241a42081d0bd6822d43be952398b38892043f36179b2e8c9b0e615b609db0acd8316c107608c710fb5e0e6141e1e0f241c5a0e63f360aa6a41cc5fdcb23217770600859c4114a1f13048787ddc2dee0c0f05ab8359c2c1e15f704d99d9643de21e0905088bb1c12a20adb0b6d87b6c13b61e7d0acd82e6c3f360c5b0edd829ec13f61f0704c382b1c3d4e1ddb069d87eec1af60c270bd382a9c2ff608c705f298a643d261653043682624103a166d3f2c90d64144a0af7051c93d64604e16c106ac82e641a060bf7045a85834162a0bf5062a9ba629eb30c010f0e825042c621ea305dc8db842f5208b50f2e94d6613aa6359842182fd286b30c010f0e87c4c143217250f4c87664604e0d030eee8234c128208b50f2e87d8c13aa21d90f095f96618021e9105c88b09c128176598600859c4114a4c5905f2857ec2ff6159b062d8266c107609db0b0487944638e3200a62cc7c4c90b267190f2882544f1321e11364c8294a90b30c010b3887c4c2c861e9334cc8c35c12920b490fa48794415b609db0acd8316c1336175b0edd87c1c130e1e27046382864103a17ad0569822d4724e09410bfa88644148569998b388bb1c2c12083b0acd82b6cba317e998b3882224f1216e99853885c4c186a0a2b0ed982fcc17560b1b0b7885a4c19620963046658a663e266f190529828646f8d6c998b3887c4c169209330b0498244107578998b38822943d4e1da70acd8596c2bf61e3b05f282d242c116f19845287c4c6dce25a1307459c662ce208a50f8982b6c13b6159b062d820ec3d4e17fb180785822ba330c010f288c71c729175198acd82e6c3b761fbb19205e4667532081cac8cc229419ca1665370c8243aa2331f1304ed8818418b61ed311705b866114a1f770afb85ddc158a0cc50f89970642f3236e729b498ba414a562198f8d821cc3f663d46ae0cc30042ce21e1d0f89967a417ee1e1104a882b6c2db61edb0acd82e6c3f36099b041d876ec130e0ac70f538319c3f760aa70b048286414a61eed18848364447221e5d16088240c12821599069087b742fba1ff505198784ab3d30cb534f4c59c43e264e1125488294c15da081d05368791c128e159b05cd820ec2db62600bd74c266c10762a00b574d86c411854ae98f92822cc774e0cc2b174c2294172241a9057687944aed20c1d056d833142e5a159b1c048581c130e0c6711c88f842c1d308a5186b82f9477da17fb0b488316c85215769903c82b6c2b361dbb043d8306417220c430fac54da6168e2b01279450da62ce217ad050e82d1c118e159b062d820ec13b61e5104a8826444a614969856d8c604f89151698f538769c2b36165b056d82d1c3c76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a50b348275ca6d20a1d0556976d45b921dd704bb83214e02941f58fae85932fdeb08010538974d416c217610fb08238415e21e670fb38785c2f2e0a57050082f9c3e625cf4be7ac200c15315cf5845285c4c2e421661043882c5c6a526c750f35825ac1ad60b6b0ed985ecc10e60a7304458352c2f9609ab050d8326c109608cb0bd587c6c12962b2704ab985d410b20b791c0f89b7c3dce1fd904b1826a41a720bd929b485a4c143a0aad21a29c2a2c2eb08a50b34857a43dce0bd929b489204b12a0c1d0fcd832142cda0b070f638579c95ca6981069a829e418aa08ccb63ac22942c3a1e1d3f5a876cc14961f4b058d996d42cd20b690f738267417b2536904ae89204143a1f9b055682c1c3d8e1e5d121383454bb6a15e70fec87de42cc6643504ab576d6e66a1f230ba5879343ce61daab2dac587468a6381f06b19cb94133a0b4b04d485ecc191626debf5ac222c1b160d4b0be5826ac3fd60a1b15938255c896a1f9b32428fc84728e0aad0f8c82a642d520aa906018200c152a64b5865187932896b0c010452858743c3a179b058387b1c154e4ae5380a834d4166a0c850af39ccd44dbe09a904ce820f4d66b1e5d06ca94412e66b161d05b4857a4133a1f23055c574d614e208a50b89910d41b0a0c17051b8363c123e1d9f042f87bbc3e621721055085984e78a08710b8f856cc17661fb30ed985ecc10e60d4b050d8232c3fe62b272de287de42cbe0aaf06b182f64948a6435864296252886b0aa105d08e702b06b1713054982e5c176e2299111688742806b1f25045285c4cbc4a46d50fbe82a4c172e1f970fdb82b3c3bbe1eff0ff787cc42e42166139e285cfc2b660bb30639876cc2f660a730b79857ac1196094b063888a6413a208b3047787f642bfe0c852de28f04cb12a086ea36ad6d548eaa575531e285c8415420ba10b309cf142b660bb30fd9831cc3b6617b30439829cc2de615cb0fb5857ac119617ab04f587c6c129677550feb85f9c862977558f9896c52aeab0c17051b9d2528eab0b610f339d252b6ab0801053887c94114a0aa105d0859848f2a1f312b2a87d8411c20af11ca382f643dce16690ae28216410960c4b0bd9821cc2c960ccb1c3b96f1415521fd8ab2ac29c4114a171339e2856cc17661fb30639859cc3b6617b30439829cc3ce616f30ae587dac2bd608cb0bd5827ac3e36094b0bb5831c43da209d13bca83614b78a0bd905575de563fb230e525928e7028f2b1f2504528587417ce1eef05ec85f64c78a73c50657820bc2b660bb30fd98ed043b6617b304398362c2b960cab0af58212c3fe6098b0f8d8c394d52a17c51029829943c8617fd17e893b4418b16a958f9285c4c73821e45053287f142d26228b040187e64168574958b9099c52a92b0c0114bd9125612c2789586b082502b12b1f130f4699214a2d253690fcd917e415da0a1d0f9382a9cacf2571586698294ace2b0aa105d08598486295b1586388c3943da209d11ce087f6496494315853887c942c3a5f65057887d9c3c2e1797052b82c5c17ce3529324287cc43f3616fb058387b1c154e77e5380a8255c1166286715938598c14360d1b0ed9879cc14961f4b0f3587bac16361df30638827443fb235210fbc95c14178a681585b49f304133970158f0e92b94f10a40158589834d4166a1ebd05ee87972efcb08a5327298f94190a69e50af3879ac13a21db30b79831c2c7cb095705428ac9c2cc65f610b1c8286c2bd21db3052587d2c3fb25704b4f2c2294190a15e704e8831c42de61ef30ed985ecc17560b1b05a59cb9495ca0d35062a9bc1411994ae59f8187872e5cb1f250b0e85c4c1ac6096304ce85a4c13521f230b2282ae2c9cb1f250452822cc61ca0957058d832143b6615e70b798274418e15f658400829c4114a171304c0856cc17661fb30639859cc3b6617b30439829cc3ce616f306058352c2b961f6b0af58286c119617ab04f587fcc3e36094b0bb597194130a0d8506c78247c3b3e085f0b8f87bbc6c8e64850f9887e6c18e21f7904e882e8c1ade0c853c425719614e21f25045287c4cdd4a0b310f9885ec4103e0a1f0b47877bc8bc215ef32428c3942de21e8d0fcd87824a2d21ec7055392a44143a0aad30d28587c490617650642825bc148a1f090b9c87b8419520aa904a8820bc2db6206105cd82b4c3f760b98b0d2c58742fc61fe306318c962dd4b0a71063887b4413a21fd920528c3942de24b25040f8287c2d1e1def0af7992143d1a1f9b28b487b1c154e68a50bf18587c95222482b452c5874174678850b0f8e0a467c140a585388229461ca16f12592825bc190a161f0bf187f8cbec22e5f238852c963e4a161d0b898dfecb78a1dc505b4857a43ef20a6504ce8258c2d26095305a98ae04168608dd05c182dd41aea0b8d05a65789610020a710452858741aa20b510ba887d4411a20967046b824dc176e78690beb85bcc3de61db30bd987d2c17561e6b0ad585c842cc217370f4696f1413ae0bd929b483074143a166d055685d34149a0c4d06b185d7413395bc58f92857142cd26e04b9e2c200415425400b1e2c20042ed61e73055082e8454254dc58f0e87c4c3ec617630f2e85a8c14a559c58bb7877bc13a26fc0b8e2ca784ae0951c585e6830b42fed41c58f468fee2fd8b0861048757b162cfa0a3eb762c20042c3a17130ff2820543c3e09df04af830d4fdf20a2b0b15878ac3b660873053982c6c17d6091b170b5531617a61692b262c5a4c3ffa16231074563167b023ce8b462c2d04130148c58fd18df22e18b60850bf154316179a2866b062c20042c3a1fe5050a87d7c16de0d2305e691612ce8b08010b0e82054142a09ef05e68598c564e20990fa650d163ffa1f52bea2c2edc3bae4591187b8de02ea8b0a8d04a855516f28a0abf0ee6829faf28b1fcd10135651612ae0bcd064b5251616aa09ccb8a2c5c4c2d2620291c7b5051618321758bf22c58742e2616c30f618778aec8b1dcd0bdf559163b9a0c96b322ca3ec2c3946458ee685afaf48b1dcd064f569162e6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1deb0bd987f2c2e565d1d257485a52ffbb1e1d0f4a8240cfaa27e1cbbeec7c94128a7cf504018e05af7bb161d048e825743e4a08a50b0e878743e261f91061490d742b9a735d04ab822cc160a331735fc8574c65621ee705ec9ed742bfa0b5d0bfe8357417fa26df057387f8c3e2e0a690f088286c3c36168d2f38825443b6608731b7387e6c2db6170b05f58294c3d8e0bc70f9382e6c11d208c3360285eb43cba0a87043c8220c125a1e750baa82b8c146a1dbcbdaec330c17d608730f0d98d72e6bb172d214e82c5ac6bb7c050f9250d76f93a4e5d34ae8330c3bd617b305c596574728e7ced392e565762d520c98b4aec7c9416661da518729c974163639470ed98362c15314e5d8b468d4a43e2e29210b8a82cacc08a1db3058d8c392e4bb1f250f0e8b2043f36179b058387b1c3cba539d0459876942f4a30e504ab82c6c3e361db304398352c1ad64f9d2fced0a748e3a0b16a7cec2294190a08850af382f9c1ace09a91c3b8325c13a27334a9cec330c3bd60beb0bd9821cc2e5609730f0d99a743ff2429d060082c5c3cc22427068a876d43e2e099504a08325c15aa0d35257298a7412ad669d8f9290a74162e1e61238e8341412ae0c97314ec58b46921429d8b308359af93b17fd05fe82b9c728e1f170b468784412a20adb04ed8566c18b61ea704638f0045e320a1cbf8ec5ff42d5220f6b78ed5914162d4f1d8b0e942142c7a093d1cfb51c76a92a3c07289689202d63b0c01045283314158a3ca1103087e6cd2395d1d85da981142f1a1694ba8ec30042b4e36e70fcd8358412c22948b48ec5e6c2ca2095106109e252c23b0d6705168325afc3b168d0f0882e642f761fbb0acd82e6c10761ea70ba39a876143a4a1dadb683072e43b1f0704c3822d42fe9421d8f298778af83b0b9105ac57076114a541d0b0f87c142ddd541d845282214190a096ebc0ec59c4111a681d860e82bb42dda47ed0b0458076198608c30ffe96612bfdb1e8d06af5bfb62ce208a50f8985b143d122518a3f6cdc5c3e257bed845287c4c7f7251690529821b42d8a0a1d05f282d1c118e159b062d827ec13b620790b925e7b63c721fd8acf6c2034181a164f0fd6858444cce7544a0f6c7fccfddb08730fd99cf12dddb0a5b1cec87972eddb08010658833e414920821064856bb63d067444b576da6142bd54aed8bb5879cc2ce63c46b176c229485db15e53e76cf004b9db088d27085b3b67b0233c93fa85d3b615521738aa76c58a43c5217e8a276c5f34156d78ed8f9282f143ef168ed8acd8229a91db086d0b045c3b62c3a7f6d0b9c583b63e4a09d92fb65fdb63eba08b8afb6c229416ae7b6d0af28f004523a7f050b9b5edb673da4b6cadb6c59c4f05a1f12a5b6c2234e6db636d055b54db615aa0940b1b6d82b4a15a796cbeb6c5c4c3ffe1f4d05a682f4c2ed9556d863191812cadb46f939bc88f82f2db0b572a5685c84523a08610b9b96eb412ee506d2536820f49a0a0b070fcd87d1c7881466d8b898224c10063ba705a1529b62c3a099d0f35835ac3b66087306858286c3e361fe30bf18348c1446378130d88218c8f1a1da93370541b6fc5a454d0f35835ac3b660873050d87c6c3fc617e3051187e8c6f015bad8600822943c3a7a2d38d682b94110a24810fcd85e6c3d8e4ae5059a834d4fc5a08d5066a9a6b63cba0d9504a05c6b6114a161d309687e6c3e8e15a71f9089204183a0aad18a382f6413ae72ad04ce820f4949972ad8f35888743b6609ab23c6831343c860d151213992b2a95b77cd0f92592b63e2658ad18108b662b15b09690b4191e343b66784ca856c30a4114960ad8b0e8247412ba094d045285c841852161d389685f5cbf9a1e6b06b5876cc10e609ab050d87c6c61ca792d0f8a85d742e6e1fe337169e8b412ed792d84528926412ee088528165c4b610f27e2ca896c7e6cc25b1ec705539c052fc5b0b57043097632dc5b1e1d068a82254484e08b7291687972f45b08a505838f01c3f360ae51240548b62ce21f13056387b1c2b361f9b05a3828ec2b4e3f21060e9e0b63f5a17ad165085822905b16a90bfe82372a05b0c4d0b2682ab4104639a0afe6c7c942fae5bcd3be6c319461ca0b1b0ed985bccf0d15bcd84529ed3415ca7d4d0452858743baa0b5704308c51c17b216a90bfe8275cc19a09771e039c3343f361f470ad38fc84183a0aad0b3693334158e159b045392b343b6609ab052685d7418994acd8f8982eac1836174d05d182d8c122615d32b8a533363c3a1e5d25728909c1a6a0d15062a83134a88a0b4cb866c7b1c154e5a4cb066c7ffc50ce1e2330d289ca416860cc30f0d822541b062898bda6c787449021f9b058387b1c154e1e5d2ea69f536523a1736aea6d6934484e0977068a986944bc22498a2a6c7c942c3a099d041e9293449021f9b058387b1c154e5a4d04bb822cc18c661a5050d876cc17565f04ad26c2294110a7014a526c7c94114a0ae505ec8c51c13ae096910609e1343b6616f323c683194f0d1784d8b0e87ffc2ee61f8b05d5829acef1a08911c8085db42e9a1e3d05a65de363caa670505d191c128f1b17cb04d5821ac2bd60b4304618300c10064ce1054a83132bb1b0801053887c94114a161d201a831942d4a15a50f6482b24b06a7ef506a882d442ea21f5104688259c11ae09370bdb829dc2fae17210b3085cdc3d1a5e0d204687e6c3e8e6485060e82f642cda09d72de28232c159617b30f39825ac3f56099d06b185d32811b161d058387b1c154e6d0d04ce82da416f21f4b0565876cc3ce60a1b0fd58ac9cfc0a0977062a9743695ca0d34b686c22943cd6096b0ed985ecc1a960a1b04658ac9cdc0a09770af49c054d3020c850eeb578363c3a095d2406892049fea1f9b0f35825ac160e1ec70553876cc2f661e5d04d58286c11962427159387de41a2a097705d18593495ca08230b0952036114a0bd918a38275c2d5216692de28d7844dbd4ff58b0e8787449021f9b058387b1c154e1e5d121383454ebea0b790fa5876cc111609ab20fa89b7aebeb) (ReplayFast.packedGroup 6 0xb1b05f59300c11857013b2f193ca475ee65a3288c5ff8e3dea09110560878d29fc70a2304a290342afc71f2506918311415521f38adf1c20042cd217e9244285d04530163e38b38822943c2217d93aa29ac74abc575e3a7d18572aabc769e313705978e75ee4aa13f4c89b82b3c70aa138f15a78e3de27e9917845c78e2c3a7f1d39e282e842ce636530f39825a4763976e38452878742e2617990bec858bce1c6286732218f60410061693058d876cc143617e3159382e8c13de17f9065e8797413d21e951c545c38e180216710f189b58c96c60941060882654544e78c30fd685eb44dc20c510f248d99296c70c010f0e834843c6a1e950f2e87cf48b456d638600878742e26286732218230c7b02080306c185a4c1636171b0ed985ecc2de60a1b0bd5859ac18e21fe33eb68334413a2082306c482dbc2b621fb906c087b7418d17c63850d876cc2b6673c50b075d18e2bd61db30ad99cf14181d7863845285f643eee50630bfb5c18e160a5063a86282f34198608030bfe9c612df470a1b27d1c76cc2b6673c4abd1c7df42f2e17b704ff8229417b20c6f1a4e8283aa7471f2531d1c3414141d43a38f289f68e3c420940aed1c7f8c14461e2338c25d68e3b6615b311485968e3f5a0a1ca2d1c7db4928979a39e2390c8c2b660bb30fd9859cc3b6617b30439879cc15d615eb050d827ac3e36176b18728f27411860cc324bc9d48c121e1f250b8982c14c7fa5a85210e8280aa947432339915928e3e8e15a71e008c65ab14715a725915a28e18021e1d069a82cd43eaa17550f4a9bbb412816f23a9619a30c78021ea70ad38566c3f3609070f639fd0a96473c013aa15cc8e788e167315438ff0286471f250aff822ccd5da3feca691c330cea4765c30b895548e58820c1cb291c57dcfc4545238fcd82c1c2e421e34b491c261c1b0e159b05cd82d1c134e3196bf11c2294f44616e50bab85ddc16ce24412fc1828eaf4470c010f0e85d5cd38617290f9487d9c19ce0d8f0fc782b3c2b9e164f3f61859c42e263c470ad0856cc3f6616730ed9821cc3ce60b730479857ac3fe61f1b0bb58d66461ca3c9d1fe0977e4b3f21f0f04418f95c8b860d110bc8821442c121e090bf09970e8d863ce8a2e1c22942eb20965066c5a70e16ce71c2a4e1d25e4b3f171c385fb948b495ca172129615fb0e10f60c7b0acd82e6c168e0c3b04d39a8728d87161d04618330c19062d9ca561c59f4179d72c38583984b2a5870c8d29169d50cd1861f9b05839fd0a998708a50f8985acc19660a52a261c9ba4780178c3850e8d8843ce968c38bcd8caa43f360a3b0ad396db47e417f43860087874166a0d350f4a82654a6da1e5ca3a1c59c42f3632a90fcd85bb41476484323428582286871f5f0f9899d12ba870a7105848342418997543851d87d1c2b4e4a1d1f905e50e111a73f8aca1cf01ca08569438f9285c1414fa6ec4a8a1c7b443d5a0c4ca0a1d125418017e43845285c4c3e2617730f4582eac16361fe90b498574c3f460a5306a687d34158a0d6d0f988224413de7f510f5782894c1d1644394338330a88871f250b898299474d23be0a421cf6d43e257043a3f68b982a087612d3021c7e6c80870a3b2c815fe0ee78a0b66afc1c7e6c160e172130965de0e2ffe4e79278282a9a8f07167136c182e443ca20adb288c8566c61ae2040a1c1c20043f8268c5399a5b60e3e1e1e6f3ac1c7a348e395583b9e2877dacb070c0304975160e100254ed0b0e5660e2cc20b76b4c1c20042c3a16291ad782f3ac307099b0bcd8566c3f360b47051d9e072ed072811234155a0e2d5a0b230fa951a0e523a0a710b89979e4fe060bfd0b8a8f51c14c21fa13101856cc3f6616730f4282e143b6608730f3982dcc1b160b2b069585dac6bd66d02bf81c5874d6063d470b39879cc2ed6099d0b2a830d4162a0c9eb581d980c7a8d4b038f058572cfbc153038fff87e343b594303b26285c4afa070bfd3c815740e62521df4b681c30d42c3a0a550b2a87cd4fc06099cbc81c788c4e5159038fa39e072d2071671045287c4c2f0a1f8505f25040e3cc60c32bf01c29c417fa3281149082c242bc15603859182372cc075df90ffe85c4c3f6666452cfc821cc19064bf8b101c5874186a3d473322828f4b3f14c03866182ff43ffa6778b201c200414e21f250fff8220419020b610bb087d8411c20ce105788799c3ece08170f0b85a5c132e1797052b828041a021f7104ec9d7f2c7fb161d0b89824741aba0b830ee98778aebfb08a50b909ef7418521f250b899bdf42b9a735d04ab822cc160a71851afb901f4a10a707d04498594c3b661ee705d5829ac111a08a50f898db9c14a60d250b0e87ffc192e3ba732b692ba41186176d0ffe9821411060a3d046687c5c89521e310fd68c422defb1f250452929f4166608b30f52876942f4a30e504ab82c6c2e361f1b0ed985ecc10e6088b06c58352c10960d6b0446985f4728e0bd90f8c87b9c2bd20858b0bec229459021f9b2fce83214110a0d670af382f9c2cc20b17064b8274489694a7d845290bb4111a4ebd214e82c5c88fa09571e03984b43f364bbd3242511f63e4a09e30582976f4b28a407cb83ec25a42d0639a70461501f6114a4f1d38c29df746bee0ae70ed9877643f161e6b0f738830414b14bbd845282f64728e1ee73bee9b3b4e2895dbd8452878741ace0861164087e6c160e1ec7061694214e30a083d3bee8797415ce423d0ba29baf6a0d215e6a75ec22942c3a1ff9057285d94ca7a099d0f35835ac3b6608730595826ac2bd61f1b06618230cf17a09572842830b41acd78bd8452832141ace15e70b3082c5c590251690fcd82c1c3d8e4ae5059a8325c1a2a09d1359e85f34a7f16b3d8b8987c4c2d2620290ae987b9c14a6536921b4828743e2e0aad0ada594f6180208a50f0e820f41ace1661043082c5c59021f9b0bcd82c1c3d8e1e5d211e8255c110a4ae5064b82cd41a6a0d9504a083354c47b17cd2ec6508f6b87a0c2d237c570f62e2608933bee82b9cffba1f170ffe981141986))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1f069f87cfc197e0c4f0f9b8357c157e08b323a596d2c3c7e17212548973b48d9609ed37659972cdc56159b056d94f2c3ca16e2b8b38822943c3a1f130b21820ec3b7616070f838261c158e1e27045a98f2c6ede53cb0f289c8743bea16db044182af4159a0ccd05cd87eecdf9669e90b048e0243d26092505215bf2e2ce21f130b44821b43d120a530ae9878cc774e64b932c182d0aa7970b913aa558f2e2ce24dcb06c885824de963266a6e5c7874e43a54530efa5972e3d221e51056d87b6c2b361f9b0f838261c2c8e08b50efa87b543e596ecb8b388266c6332159b0b448d4c28d97081d0fb69032ab5970c010b388787417221e51056d85b6c2b360b9b04cd820ec3e0e0987056385e9c12821609045a94d643c121e5d04ae919228197754b05c887944de971edb0fcd8591c3e59574b86069e9a4bb45474b845282f64ea955b4b8b909552cf8a64a912e7682b6c2b36083b04c38319cc1a6754b9da3856baaa970a470b238566c3f361edb34a5c794412a20c110b089852e18027ae90b385f92e3c3a7c532f3882b6c3f36159b0f63821ec3cba0ae904218236294970d2d3ea69092c2cc2095ea125c29c43e4a08a50fff85c84db160bd90bec85984125e15af39e282e841542349d0ad987ecc2ce61db30439879cc1b1615cb0655857ac3fe61f1b0bb58874461ca6a950f3885f14527a35a910295b62eeb1616610f8f5d62ecb163aed22c55962e2cc21f36a2c5da9ccffe6680b0b309262e3e7e0cbf0627824fc3c7e1f25045285c4c3e2673c505d082a842b660bb30fd9831cc2ce61db30bd9821cc14e61e732e7685bcc2d9615cb0fb5857ac109608cb0bd5827ac3fe6098b0f8d8252c2ed621d118729dd543bde5d0b068887a4417220d910ad79f02c14ca08451df68789414a6165312d45742e2ce21f25045285c4c3e261e51056d8276c2b360c5b041d85fecf01615af3e0582994108a0be50b12878942c120a530f048594c7382169305988260c18e20b4304e8897daf8171f250b8987f142f8a16931ce08594c3c1269e8bc05c2294144a4272b405c2294190a08850b309002ac017160d3b415002ed7e6093ebff9c2294196a16610f9f832fc189e093f3ef983214110a6bf3b9e2907b42b6621d10ed985bccb3897df3860087c94114a09752548973b4f8a60adb0b6d87b6c13b6159b05cd87e6c18b6099b05ed820ec3d761dbb043d829ec3ef609fb0b038261c158e0c6704ad8776c1a761fbb0f7d8301c150e17a7055385feccae609412788835049f660b913fd982894124a73c50550877bc47f615b305d987ecc18e60ac90ed985ecc10e60a7331e285bcc2b961f6b0af58232c2f5609eb0f8d8252ceea96573860087ffc1b021e913739856bce78a349d0ad9834343b660caaaf39c283493856e73845287c4c2f3263d30bd69bc6414a6166531745a9ce2cc20d3ea539c76ec10f64144a939c9a442c061e74a139c59c4114a1f132548973b43ca260e9056d8566c10761f0704c3822d4a8920a530b6287b4c7c517fb3b799856c42dda3890a7d9c2864180208a50f0e87c4c1b020c113a59906cc17ca6f332b99856c41b2216ed040e85eb414a6176311c887974172a22111608857043d8a16b930d9c27a42bf141b38600859c4114a1e1d0f89858943c4a16090ad88294c3f5a3759041887b041872298904698580c3cba1f6326228784ae9671671045282ec4de661665305985824ce3216ed0bd682072c16716710f7887eb4601a1724b799c229417ca38092b99c59c43f5a0c891bac5ecce2ce272c30fcd8336c3db60a3b0fa38569c143a0c1d3299877c4122266330628594ce180216710f0e8f01c52f632e504a085a2418a21e210f1a834d4e06616dd3b19c2b1c60ea0854b319c30043d22094104cd8296c2b36165b048382d1c2b8e59133819570ce181a660339e2530ce3eaa0b7d069a550ce61ca6433bf7687c6a88670c0d300e5e0ceba060adb045a8566c3e0d70338b9697432a0674ae53fa1580ce2c2231a0a019c2df42c697fd3a0a1973b2bfa70c010f0e8269cea3a0b9b0b9487ca418f67c1cade9c2f6475ed6bd38f0885c0a97a71671050e8f95caa4563d38b38822943c3a1f13040e85bb415da16090529858446eb216c50b1887a8c7eb236e10f2e87e54183240d2af69c59c4143a39c905a38231c2b360c5b041d8276cd5a71e5104a882a444a6152d3860082d1cd9a6159b05108bb02d9a71671045282d1c118e159b062d820ec13b616510b0885824124a3808b069db94c3e5940d38b749ed4afea708a50f89826cc15661eb30be785ffc9c220a52bda9c58443f5a1651056d85b6c13b6159b05cd8316c10f60a87046385d6465f20af5040e5154e155a2e28bca9c58243f5a3c28b4a9d3e8c2de549538fd685eb42c120a53049288e447c223808b729c59c4114a1f1305c887db4103a1fad0bd68582414a6092511e48310c47224210be29c25443ca26c538f4893c4298a70d2d1e205d14e83da21d0aa29c2af42ba9645385069768c141a7378ac29c5c4c597e2adf053887c942e260a1b0b0d8786c1a361db30bd9821cc3ce60bf3052587d2c15361dcb0ef988744f326169305e28218c14ca0a450b78834c418e279ed0fbc5e64e14e21f250b11859143ffa1f530ad695a12832708a50f89941a43dca4c930bbb823dc9c224a9105c8903c414a61e51044196ac415b6095d0acd9ec242dda721ca649d624c100174938f9285c4c112616450b5690c0ab12721d104e897d8418e2174119195824e2d5a5b12a049c58744dbe0b6904ce82ff4112a7df8ab89c7c942e260b1b1df097e12b6271f2505118251441d173138f9283114155257e3136f90e0c10716d138f9285874197208b904d482914fb0a099cac89c7bd418396913b4c28286a92271e3b1f2b8596c3b4e3c00a089d768cd826088d0fff82c343d7d7613b9e28203aac2768c320a15984e2ce21f13051d87d1c488208ad065682fb2a4270b911e935884e18020b35069a82654a2096c138b0e85c4c14361e1b0ed9821cc3cd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75878b3887b6c14765210a2c3d0eec2e2579878f92832d4bf761ff905d285e94154a407b274387c94dd0f0d050bab53a1ede0e1685050b830dc171e0b1f0b9087c94a50e0b050f2f54a1e114a09e304d99d21cd20615fb325d85feae90f1f25045282f642d5e1e05068282a7c7a8e1fa10f5082fa43bd23b41050690c1ade0f1f2531d187c94b60e670786828783a8e0f4e79341c89202b60f08a53983826ccdef173078f929101c1a0a1ff6a183c5c4c7a8e3aa90ad982ecc3f6616730fea876cc2f6608730f39833cc1356086b0fb5857ac3fd61f7304258262c3e36176b25038260c41821e432b0185a4a940f0a710fff82d0c3cb20c59044887fa43ce257eb040182eb42fa264b4a203c7c942c3a17131cf682d5c2dee17770afb82d9c12ea17210bfb87814160a0c051ea387a843bd20cf7048782bdc2b660bb30fd9859cce9f61db30bd9821cc3ce621531f23857ac3ee6084b0f4d87c6c2ed666fb05a187964100617fd044885a4c133a0d6d208159bee7a8e15b30fd9859cc76821db30439879cc3faa1f6b0af587c6c2ed657eb10605d3ee9522635b2629963ea89f70c010b108c382b1f70c010452878743e2670db3e299a2ec15b616db0f6d8276c2b360b9b0fcd8316c1336175b05ed820ec3d761dbb043d829ec3ef609fb0b0387c1c130e0ac706338256c1a760abb0fdd835ec3df60c07054385e9c154e17fb29d5966ac9f660941313d8a324de6630d90f128797414a617ad2c75589ee2ce208a50f8985ac42c1216110fd69656c3e8a081d2c7582f9415da16f9052990d643d46555aa03dc7c94ff770d0506b357eee853a73bb29dd859842ead57bb862882b6c13b6159b062d87a9c118e3196b9ddc598416cd53bb8f92827648b7543bb8ad9859cc3b661e73050d85dac3fc6746917c4516eeb37616610ffb566ee423a08a5209d82ccc2bca09b3055987acc2e4272bb061b9946aed7716710f538769c6e32159b0b2d82b6c3c766ad2b95dda2ecfe7674bb27b5877fcfea55cbb8f898783c141e0a52ba5dc5edc14ee3c00b25dc566c18b6099b04ed984ead1771ea70ed38566c2cb60adb0f1d94d6afe770c010b38878743e2616150f0a82454163e0bdf061f82e7414a61ea704d38769c2b360b9b0b2d8321c104e0d870f1d924ec3f5a1ded0b04836443be9493b8b21829d4d7a60c74b09ddddac1801413b8b909ab6cec7616610f7b538ee8036161cbb1dc30043c3a4adb0f0e99f6c14ba17b70452858743d423d470ad982ecc3f6616730ed985ecc10e61e730fdf8222c3ed615eb0fb98212c3e36176b1872979ccc6b60bd90bec831bce036172eb3edd6b6cb7b616610bbb56f6e97b616610f0752f6ed186097525e998d6c2c3a16610fd087a847a8e7cdb1f23856cc17661fb30b398eaa43b6617b30439879cc3faa088b0fb5857ac3ee6084b0f8d85dac61ca601b0bfb56b6e11ae5f5ab56dd61ac92b54adb8f0a8245417be0c3f2a6d50b6e9cf217febe6dc23dc42a6735b38095336e12a22f192f695536ec066167124899a48c2c120d910b76877d2e1b70b4704638566c18b609db34a557d6e10020a7105a885d4411a217b7053b85804160209710bb89cdb2e6b70b913bd554d6e69921670b1adc59c4f2867c5322fc87eb415b616ed13b05556e18d20bb8b2add900c2c1a1f16bcadc7c6c7ac9595b8fd695ccc1311495b8b908359c2c3a7c9b04f185fdc141e15f70f0787fdc2eee0b570bab87bdc2dee5a6b24fc93e6c42a63e471ea387a842b660bb30fd9859cc7f821db30bd9821cc3ce60a0d0fea8222c3ed615eb0fb98212c3e36176b300d53e6e2c3a627904ba92a44b9da7c53056d85b6c3db6159b05cd87e6c7a8e1fa10f50820ec3b76087b0b038261c158e0c67069d8301c150e17a70553856cc17661fb30b39966ac3b6617b30439879cc11ee088b0fb5857ac3ee6084b0f8d85daca0363aa8be4dc7c94b8d6549b0459825dc93f1549bbc4d90c6c9ed61dfebc4dc200414e2161d05a885d4411a2177104bb82adcc8a6591b050d8586c3b6617b305d5829ac3cd615ab2ab69f5b4133a0bd5124c50c6eba364f6b0be75746e9a364f6b0bff5346eaa364f6b0b1f5546e8a36651ba7b58797a8a37611b27b5835dab23717130ff185f8cc34a0a2324625846e9ed6177f053f9386cc0161dbea70dc22942c3a3d470f50856cc17661fb30b39876cc2f6608730f398222c3ed615eb0fb98212c3e36176b2f399afac17b217d90f37822bce0373b41280dc7f54c03757eb200dc26744182096905a189bc4123226deabf5c5c4c2ffa482d05a182c8c54a16beb8b89989e495225ced3e298586415b616db0acd82e6c1336083b0b038261c158e0c67069d82a1c2f4e53ab257585ff43e2a16a905a1823742fd208830591829a42d264a7304c1879ba95d7161d0f0e85c4c3e26099d041e87974b1d617ad2dd58294c3cde15d310608f592b1d716710f898207415da16ed0529858242c22573329395bdae96d6476aa7b5dadacced5776b8f288f0dc12a1676b9ea391dae2c3a16731db889c72d6d73d4725b5c58742b6616730ed9879cc2bd60a1b0bb585f8c3fc62e5f06ae896c28ad716710b8987c4c19527df90afe877f42d2615d3052985eb4103a16ed0b0485844889237590adc8768ab4d7600b05fb5a9ae2e261f1330d885a4cbf0a166d0ae99e462b8d71f2525818597c3b6608b3064f879acd12261a4ac35d21ac2cc2171ea435dfeac2cc2084ea835c229417b221970b875feaedf5616610b9f5beaeee561661058b5deae118e52d3062d8304413b61650add5c59c4114a1f1304f69254aa7570c010b38836443d226c530b04825043f5a573304c487b045a62081cacd5c59c4114a1f1305c899aac13da17ad0fd68294c2c120b2511c88f844621166ab8600859c4114a1e1d0f898207415da16ed0529858242d8a161104c4949cc3cba08432c55879d43d821f94ac55c22943c3a1f1304698340c18324a730fac832f4137a1e650f095dcaece561661045f59cae3e4a4a4b0b308257c2e6e) (ReplayFast.packedGroup 6 0x17ceacbbc7c942e4273c505d082a842b661fb30b39876cc10e61e7306c58572c3fe61f1b0bb588744d52a0d890be282994188a244706475f1de114a76570be79b2dc3cca17650442832142d1e0c8f20f6887442e421fff34db916dc3e1e65670b349cf141542349d0ad982ecc3f6616730686876cc2f6608730f398222c1096098b0f8d85dac4dbe59a71e40911128b6f0b9105ac8d49c3ca169b78f92910cc2c9e43d7058783114e78a15b30fd9859cc3b6608730f398362c2b960cab04c587c6c2ed60a653a5b87714178a081911455b2de2e425169229b5d2dee78a0ba10550856cc17661fb30b39876cc2f6608730f398362c2b96084b0ff98262c3e36176b10e8829c43e4a0d831a4e82d0cb3da26e10f28912141a220b0f354a8200c3ce217c51fe89110a8a6f17130f8987ffc12ea403732b39cf14693a0bb30fd9859cc1a1a17b30439879cc196a084b04c587c6c2ed659a705a18220c13064b970b4982c3c2ca60a53057683074168e08c70acd8316ce43a09db06c88254414223664a01bc59c4114a1f0f23c191f5c1a4a1ef105129efb28faf08a520e282f941722521306219bfb4a2321e50a1ebd12143c2216db10e087a629baf0a713f6b833c4126e0bb7063b85cdc3d1a0b570f92834143e4a09d92fad5fb5e18021e1d386396b5c2c2a1e152ff68357c8a464042ad6bc2294acae1ff905729c55c3d1a4ee73e6bd9214a2d21f9b0bcd82c1ca6ae70d6b26bc7c943ffa16452f425635e114a0af70f82833dae1af0c010b3887c4cf28645f90b7682bb414a6086d0b04820ec2b361f5b056d825443ca25d193ff154d5e18024cdb256397b4afaaf2b270b319c712daaf0c010f0e85d54d6695557860087874e0664ae50baa87d54d35a0b34b8abc5c7c2e7e5c570f92827643bee7657340582afaecaf6f6b39e25595e3e4a5cc704ec9a95af4af1fb31e109161ad4af69e70b909315c84ae74170b8f5095ed8ae74172e2bd50cc3bed6c57ba0b85cfa98af08a5320b82f642fb248570b9f88a64a88e74c6a42bd985c101a5617360b9a65cb2861fff0497877dca88e6567068691e5e18067b9785a18260ce78a4b978f92856cc3f6616731029876cc10e61e73065285f143f320d8b0ff987c6c2ed6228ab4cbc30341b065f170497878fcb1461f9b0efb9511ccace0b43040185ff42c3a171339e282a84174215b305d987ecc2ce61db30bd9821cc3ce60d8b0ae587a6c3fe61f1b0bb5887442d26099d354a98614107a0ba3298257c5e2c3a17131e03984b4e98e1f9b2c51834bcf666544732b383504e78a0aa105a1856cc17661fb30b398200c2ffa1db30bd9821cc3ce60d8b0ae587a6c3fe61f1b0bb5887442d26099d354a8798cc3095617aca185c7acc2f0a710b899705c3d0a098505c2823c42e3e0aaf06179678ce98d5c17a60b9b05ee82e15aea60bd505ce82f1e8d2ca15505e693a1df6b20bdd60c2e3e173f0efb9511c2e261f130fff9cf142b661fb30ed9821cc19561f1b32f3856bc7f82080d28b49579c3c7e0d0d3e2397b4c1b06092f0bd682d0c14a6080329025579e196a498ab2f3d491c3c7e660304069262ad3cf1f252f7385c7c2e7e0abf04599bdacab055ee78f469db9c9dcf618320a15db9e14e21f25045285c4c8ace1e8504c282e142b3e08f106498597c116668e7055782f64a48e0b913c05978149c4e5d8d064f5a39e2dee097539e2856cc17660c730b39876cc2f660a730f398572c14361f730425830ac2f56166b0f5585dac6c8e69e1055087ec45852096906aa9869471316567a7d1832aa8acf1f2538b3822cc2bfe4967aa198243ae2cf08a53393857fc121e54472333879bc17b2794323c1821b483514667b7539010c3f360a07058387b1ce78a1e1d0b8987ffc2b660bb30fd9859cc7f821db30bd9821cc3ce60b730595832ac3ed60c9b04258262c1a561f1b0bb5834343e6a0cb52cd382d0c130620c10b49825743cba2427068a829fc3e4a56830b5695fac10aa0d450bda835042bc159a78b0e85c4c18061ffd05fe87fa42d26099d04b48859add4f1f250b0e85c4c1b065c3305a1876fcc7c608af040185ff4e78a0aa105d0856cc17661fb30b39876cc2f6608730f398362c2b960cab042587fcc3e36176b10e885a4c133a6a950fe2825a42e221e58b393dec9c8e4f7463114c5ec9e3ffe6f6b3f13825d4e78a4e2705fb98d6c2fee78630686832ac15561db304398786c3fc617e30f118288c40521713058d95314ae257e27b6139689ce78a4e27847b8854c172241a93ca1925a43ca15a279da3825d4b84e7c2730d896144b23617f6be13c788c2fed5c27851185fdad84f08a50ff18286c2c361e1b3609876cc2f6608730f3582c6c2d360b8b047582face78a5dc705ec823dc7c8e1f250b898300c16860983106085a4c905a16a904a285ad42d315dc78b38822942e261f1320e2945a48bf279430b3682bb42dda5cbb0b2987b4c10da169305f2858243f4609c5041d830cc2b360983056d881e411ed4ac78fd6821d4182226e121d1878d2f98f3a7116cc5731e3e4a0d0505829931ae98f1e8d2a4a9231ac98f090f04469631af18f3ef70b495631e918e54950efb5231eb2861df6b863c58742e2616c30f618270c107e08bf0f469e51c114a0ae5045285c8459021f9b058387b1c2c1e654704429c0cc183e0c5539e282ecc3e627a04b2a3d791c3e494547aa2283532f28f69470b075651ef8c615e2b4a3c7c94c3064143202187e6c160e612d2f23c2ffc11666fa30af15d91e3baa6c473a235991e2d1a58a2a323c5c84b9d97a478f9285a9443a21f7918f985fcaa48f168d34619c04a848f3efb04745f11e2d1a1e11266d5b11e2cc2160ea623c5a34bce17447b2239111aa88f4fa30af55911e2cc20c0ea223d4e1c3ffe166104075a11e114a1ea70ed38566c2cb615fb0f1d93e1c17c96f8786828203a9f0f1671045287f2417921608a3c3c594c2d257b878b3885e6c5d8e1f9b0f788d79aa70f08a5061482234f30e655b26c35b61e3c123808a6c3c5984b4d5))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e350bed85b342b61515f84cd82f6c3ef61f873d2f9d97c9cbf45a30ad85d97e180209210afc9168c3b617a5f8400829c42ce20d890f78879241a921e510b6d87b6c13b60b9b0fcd8316c128e1fc7046385fb4b73e1dc10b588287c185a2b272bfb8286c3b6615b305f98260443a216f10568831c2b73f0c010b218250416fa782f059a58e7e114a0bbd26cf826cc2cfa17fea6cfc30042ce2769f0f7895a7c1a6a0d2128cf8566c114e742ea8cfc2f6c2b6216cd060e87d1c3f360aa73a175da7ef53e569f8b838316c2d4e742ebd4fc30042ce20b35069a83484c93e159b05a3830741a9216cd0b04856c459920c3ab24fc30042ce2099b041d825042c12412f05608f382c13f1f25045296fbc15b215e504b282b9417b2166f06829f47ce63e631f3a1752c7e10ea0910b98fd0c7c85b6631f94378229a863f541f0f925f47e8a3e1707062d85a9c85b6742f328fd887c18fd451fae0f87f8418fe4e1f05de9d0bc1a6a0aa70fcd87b6c3e8e591306285387ec43e42db0bff8229c154e159b0fcd87dec3e8e1df92629988f2c43f1f250459858b4768d5c1f8f929bfbc883e42db2a0fc22cc185a3b46a20fc3004114e0ca705538566c17361f9b04cd8301c3e8e692f04a05bfbe18020bbd3a17834d4114e159b04cd94412b7df16710f9282294d9de099b0ecd85e6c2b360b9b0fcd82b6c12f608070483823ec49020951059982d9419ca1ee504d9877e42ffe0a1f2dbc8c6643fc20a110b08822243e5e15bf0bdc87b6418fe08550577858b4166a0bbd2c295b3be18021f250452946bc16660b65067287b94136617ff0b82979bc86de6f6f04a0951e451b16f6f9884951e418021e5104a882b043c6a3809254887bd42b3617ed0f23829b286df167104838341c160e159b05cd87e6c107609470f6d87d1c2c121e5104a89852c2e920c11053685fb2bcdf766f058387e6ceb0d766f86009c9bc128232670f6d87e6c3f8e164326195c9be1a821fe104a882b6c2db609db0acd82e6c18b61f7b0fdd835ec184e08c70efc8287cdf5e0c7f0b16859f4afee47af063f5bebe3f5a09951c0285fb419ea1e34a3d7c20043e4a16430adf82c0cab5e17b905779e95c13a2585304c087e942e620c70aad7c30043e4a16c1041882e6415de1f2f0f6c9614aa35f08010538859c43e4a08a512408fee43f360b7b050382c1c188e1fc70553938bcef064707045985c14e85e0c2d289787824fd320c7f3e97835043fc2095104ed8316c118e0c1d050e859b43d120be50bdc8271415de7a570691826043fc60a1b0ed985f0417820bf3050588744fef17d2f8600825048a5e1e5104a8878842c225184a297c276c18b608c73497c28743f5a08551c54544be2c867e2f2097db0e42ce17e2f8f288254416fa582ea717c7fe4e85e462f0be6831fa8c5f1f25045282764a8660c7f22d197634110a1f050bff82bbcf4ae73c4a617da54c18e1742f85de859f42c2617fea217c78d4f05f09950536560be18020b35069a82b04fb45502fa572973dac05f1e1d04cd8296cc50a159b0b2d8241c2b8e4ae5059a834d43d2a1ebd0f2e52f3e2b360c5b056385c1ca06543cf8fe69f73e14c27646aee7c2f34dfed6dcf85c888ca43ca175cf8fd196bb2ab9f1ffd3aa75973e105a59cea2e7dc73c3bee59cf8ee685fdad39f2fd105325273e2bc217b4b8e7c20b42f9a093eb0e7d4714dd9d41cf8b2f9fb3e13665ecf8b869233add9f08a53367857943d1a7f52b367c5c34114a44cf2fa793fdc17ee4ccf0572992143f36179b058394d5cc99d4ccfb96187e6cb14664cf8be685afa899f08a5065a9fd3c15ca4f4ea467d6bdc8e861f9b3067c2c1c3d8e5556bfa7d87dcbe9f090f37a7c5f3414fd4f4fb24287e6c2f36694eb3a7c7e6ce585474fae769921478021f9b23a182c1ce1ad534f840085874133a16a9136f87f0411d14d4fa7f187c92ea9f16ad19085553e3b660a730ad987e2c2d165be2b4a7c2c1ca2d270d6b8a7c200414e21f250452933dc16660b650af28f00413661ea70ad38566c3f3609070be385e6cdd1e080d27c785764b09e0b510ba8833c4176e0c7704bb9e23c16ad584fbf6291c9c70ce604f34899f912c09f1f2537fb85bdc2b9275e335fb53e3eaf1e76473a0755e3ef71e08d73447973b2f71f28110f929363c1b1e0acf0ae785f3cec8e0c4f2fe99343c3e1d4d8fae769263cb31e764720a19463c157d598fbb239050c117d498fbb239050c2e7d518f8f929d91c8286171f2a87877dadd1f161d0b8996a3c2d861ec3063b9651c17fd5a8f8400829c4e11e0b510ba88234419e208d7049b82edc2c020b0104b885dc42e4260ecbc47c7c942b9263f6b447dd91c82861736b847c58742e266f0f047e833f4e8c60d42b787ca044d21e650f3d879d91cbfda740ebd87c7c948c8e17cf3b238313c3d1a5fd30f8789c9c160a5da304a75343e160a3b470bbb5543e2e0a7656b287c363c123e76473fe985c7ad21f1f252f078597c2dee15c90b8297fdcd7ed5e0fb10782184a41d4e0f8ad987ecc2ce65df90ed9821cc3ce615eb0f8d85dacea45520faa519e68ac41f66031e235083e3e4a0d4512085703e3e4a082506b682922e81f0c010f0e8590c2c2a1e1505ce8217480660d5eb807c7c941b0617c50b2c5003e3b660bab0fa657fdeeb4615cab7fbdbdac788d4ff7a961948b495c957f78ef9879cc1a3617e33f7b87f8ad7ef0a710b89826146c8d53f7baf182992c7ef1f250b8297bdc18e15df785fd87d1c7e420c1d0b38822943e2670431730824cc762d49f78f92822ccd8265da2b0fbdcb0c3f365af6bf7bc298c9a815ef78b79877ccfdc21db30f398346c3fc654e1250056bde2ce20a3b0fa39a072e5ef0c010f0e858543c2a1e3506af573de166a6d57069a533de18021f250f0e87e44ec8e4dd70f2082ca42e521f29046b8363c159e15cf0fc08313c3d1a67772bbbc34142eed67778f928276496ee1776adbbc2aac6022591aa5bbc2294a86654473e3b825943eca0ae505ec85f643e1e0b0f32b3965dc768e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea305f28294c2fb215d31e7482cbb95830c010efc857e4124209e8e960d6f4c114992c18b388229412ca162512989d513f98308a725e785a9bb9830d7d3822834d4908a16a6e660c22943bca16e55a60dcb0c3f360a3b27c3793062ce216490ad871306114a80c15460ac3041366b4417460c5b94f77da8c1840b830dc1a3e28117ba06c3063e4a09d96da0825dc147e09577ba060306131e0d4f4fa0b6d04179d9f418452826cd688275bf0b7299d3bee83cb410f7bac104114afb410b72ad105b682c040fda0e6d04121edb41fa2087c9336831ff7396187e6ceb7dcb418b388229473dadc41050485a14173e0c5f7ea0826cd8481fd41e120942b5bd02aa414aa092b94158e1ec70acd87e6c15b68540caa0d884c160e1f9b0f6da1506e8a6543304309cf1415420ba10ad982ecc3f6616730ed985ecc10e61e7306c58572c195615eb042587fcc3e36176b309d87c94114a1fff0bec82f64145e6dbf26919aa541a1a17c50b889c03c14ca0b1910296a90613360a5b0acd8596c120e15c7257282cd4132a68a2e120c7c943cbe08b30b3ea3403b88308a55820830a43e4ab4415420bd1061166bf80da20c59c43e264ff7045682874168e1f470acd87e6c133698418563ba106160e5032d420c5dfcde460bbd37a79c53b608308a50599877941366bf816020c5dfcde460bbd35df6fe062cface80efc0c22943e261fff0fbe8214c18a617970bdb8333c3b3e15df04ff823fc50220c290f928283dbd02918106829d14c10c263c52a199d78ca88e635b045285c4c3ffe57a30bec82f642e5e0c6f32b39cf1415420ba10686856cc17661fb306c1876cc2f66087305a18362c2c161ff30f8d8200cd52a169358c0c5c4416625c0ec8c0c7c94114a0b3304d9877fc2e0aac010fdf77a06c78a3c9ccf40c59f43bfdee81850d9553c1235ce818f92aca042d2e1eb706a785a7c19be1e7f06bf82efc13b20b05560087fdb350308a50bf68779417d9ca8185a38566c13364142d940c20042c3adb010bf282054142a16170f1b834dc3f1e1e1f068f8277c2fbecc010f92942b4d18658a3379187e6c3fb616bb0add82dec19f60b070bc38311c3d8e09d90582836343ebe08a50b8987ffc13ee162d0fc8a48042bca09650fb282b946826097515ab88744edc60d0d065582aac3b660873058d8786c72addb018400858751a0216290f1487a3c119e1ecf6980c7c9413b20b050bf48222c2d161db3053982c6c12361e4f05e6b340672ae1712c680c29c42e2689010b4287a14130a1fe7041b828dc2dee1f250b829e1fc1992281129fb72407580208dec480ce19de203e101062b831dcf8c67e44f080f5804102e0c3705cf8a045bc01be0186169d95bbc030a9f560087bdbdc031e1d0b218909c166a1e5d2f8882df3ac032811630065806129e50ad05e69c53b8c03ea0106a88799c3f6e16b7560085d5bd40308a54500830a4f0fd8a0185cb9dafc3f2251c55e0064806ed763c0129ab688068cda7f510ed98286cb235bc018fff825d41a1a5b77064b6b0062c5a7656e600c229418525612fa00c20343c1a647eea00cc65c196d94018f069883bc80315cd37b58f11c10c20d66fc00c59c43e4a0a65222185f143c1225f922a985823e00308a50ba29dffc2c5d90018b898224c775da0018f989e3b3800308a5042285d14f9ea0ae6b7ffc7cc48bc14fff84069044aefff1671045287c4c108a1f4504628582414a60d890f7682074155a2876beffc2dbc13a260c4b6ffd0d0c13dd4dff8fff87754fdfe0a290bc78353c2e9e0ccf30ff85834b6fe0a4eb0ffce19c662e4582bf7fc7c943ffe4aff0bf28585c3f1e0cdf0b6f8577ca1fe090d275f52bfe3ffe7cff04cb856dc91fe7646be7fd53fced7e655b040682434f30d54ffbb2387c94121a4e0f1ba09c18c156d48ff84869383c6e8150ff8f92827dc2e0a694304068583416be17213b5d9c36cc5da672b18cb56dfe2d1a17210f929daec78020b770b829a60afaff1f2505bb85c146b5e17213176555fe114a1f130fa38569c2cce3cb9052982d0c15da1e25373c505fe3e4a17130fff85a4c10064d4f04a2919b4b6260d0d0b41826b461d24784b93fc5c4c1b06466d0b499f1fe3e4a1fa3363fc7f14b37d4c7f8f3e85c7ae8ff08a50bec82e62c8ff64a3065b511fe2cfa787fa8e29c53ab0ff1f250ad98bddc1765707f856387b1c2b8e159b0fcd8596c15b60a3b052d89d9aaf7f08a506148d1bc82857bbfb96187e6ccc256bbfb0e79c53a977f15b30b39876cc3ce60a1b0bb598692bb7f21e104265b6fe2d5e17af3adfd984cb14555bf987287c6c10e61fb31148566fe3cda0c32b4dfd2bb4793949bf8fff9d912e37f1fff067f8ff043f5d41bf8b0e85c4c15fa1734b75fd5514e29d4ebf85829bb12ed7f0b97062b9900acd7f1f912aa29d91af57f1e1d0f8982b0c3b860bc30be187f0c17260a57053b8273c10be1fdf0f7f876743f3a0993305f832fc3cfa764704168783ac17f167104528783cc13e1e3131cf9c4fc120e0b070acd87e6c17b6083b0fc387b6c3e8e6d3f21b7858242bca3426b69fc30042ce208a50f789397c2c4244fb0628857942d120a1cb89fc59c43e4a08a5226f91f7c3de2443f361f82b6412ca0ae505ec859bc1a0a623f0acd8229cca3e42dab11fc2f6c3d761f7b30d9826c2d87f24810fcd87f6c188e4e5eb21fc58b493ed443f860083604883e403f124087e6c2f360a073e97500fe3e4a08a5056c82b9417b242db0b3785c14ca3d47df8b38822942c867a9f2cef879241a920c1d0fa38231c3f360c5b0fe382a9c13b61e5105728244c16f959df8600859c4114a1609041d830ec1476159b05cd87e6c3eb60adb0f2382d1c2fb6179b060e8287499be0d8106908588489f61e35062885f64963d4cdf8600856c4128216cd22175137e2ce21f25045282ccc16ca1ee50af2826cc2ffe170528af8566c15b6080705a38794412a244fb0f249f57c2c120c3b05cd85f6c108e4e5ebeafc30042ce216890ff0858442fda09410ecd821541736) (ReplayFast.packedGroup 6 0xb1b0b8d876cc2f6609ab050d9450c3fc616f104118f22419a21fb90f6ebb80413820c68c648c7c942e2615a510e88d92417e6080b0ed9879cc1936089b0b499353c3ebde8918400829c43ffe0a810b4082d4411a20967061b856dc88fe097739618f01c16ae1f9b1f909aefc155a0ab705de8f2742f9a0b350f35834543b6609ab06267ec4616361f1b0ed9821cc2bd60d6b2634910cb1623ca2161888c3943e3608730fd9a8c463ffe7612e188c7ffc101ede8143b06f44615b61edb0acd87e6c3d4efb60e688c7c94114a8611069fa98442e1adee105a387d1c118e159b0fcd8316c13360ac705838276dec220c295f0885dfc160a1ff70452830a57c228e610bbf6f846114a09b3396192b9415ca09512c1787943ec2330e50f8d821cc3f6673c50ffb698463d1aca816f70618462ce21f137808877c41b261f1f7c08820356422dfe1044f6c8463e4a08a5065a830a43dee0d050b9087c94153eac110f2f822cd2821ac118452826cdc822159b04cdb1044c19d94118b3eab003c8231e4705a3a204388231f9b540861046f066afa0fc08c7bdc3d1ae8115bb09cf13d023172167706a0461a8e1f474408c29b41439f011dff0a8044114a0c2970b0780462bfa4204d008c22942e420c2967f0822937fc350ad4ff077f862e42f740cff0c22943bee8fe167f0d11fd03c18fe1a0a185e6c3f3615a71e0093b9bcfc30c010f0e87ffc2c2a1e15058f82b7c3dbe0d5f7f70857dc3e4a08a5068287e44bfda0c2974f0bf7842cfac900fef0c22951dc209b366f0826bc17b299e0e6f0c229573c2fd610bec878bc1806af6105de858d4c0860b06fcf0c2515d341b9e1845282b9533c3172115027a786114a175f332387e6c160e1fc70b1a9d03c177a09b36eb0933db03c37ecf47707fb863e4a08b3617077b862ce21f130456832b53501cee1e5a08227b1dc317ff0effa2b836dc31e1d0f8987bf413fa5213063771b862ffe1dff055f9b1a565c1dae18f988598c6a41eae1855f829843cfa7446c570c22941852b2e18487829fc2f9a714f6f408243b85c30b33187287c6c10e61fb35670bb386e78a090ed670e3384e78a0a0ec670ed384e78a1e0eda70dcf147a8e50ad0afbab984ab05c4e18fff8339c15ae0b8f05a787d3c2d9e1dcf0f92a7d8501c257770f92b03842f9e08b37b30703862e5a317cc070c59f43cfa17cf0b968313b3ec308a50614b15835ec365672a239ee5b1ec3086150309948b6ec3167315439980b2ec368ed04cd79d86114a1e8d0614952530ec3232970d07ed86998672c2ddb0c7ffdb3420b3ecdb0f398516c2758365b0db11c117d8b61d1b0bf5842fca1f8f3ac1b8d866a3a095ed1b0c28a42f1e758360307f587aac21e174eb0775862f9a08deceb0efe841abe170d2efb87e6c160e1721397b7558792c21f67046b82b3d8ac3177739e2859cc3ce6176b1e4e9c53c2f9a094ee4b0f0584eb060b170b9b85cfc3beee161ef409c73ce29dc1618eeab7984cb9e1e7d38a777986172e1e7d308ea36835cc317212f67739862e42b660c730c59f57c01f661df0085ddb6cc3a661051487d9c3f1e8060d330c20043e4a161d5930858a43c521e8f046787b3c179e08b32561b4c0364c31f257430ae18528c21e1f04ef85f7c147e095f0459829f413b209f70f16ad685eb42160d3e2382d7b28c384617bd082c5c5522efa0c230c255c55226ebedc30c5f941abef7a10b1f7a1863baa88610f469f35b10c30c010f0e858543c2a5fed117c78186196ac4c0d030da6fd2801c061acc18213b00c317cf0b3ea58037f4308df0f3e8773499edefa1a2e7933db5f430b9147d073e8643a60a8ec7d0c22343ca1f7a1840087c94114a161d0fff822cc14fa43cf0514858a43c52092904738335c3d1e098f0bc78353c2e9e08cf066787b3c139e0c290f9282ddc2e0a1e2d04ec941acfafdcda1b35f877db1b431f9129c37d6869bfe162edad0c78b4d285d5a1efc0826fb2b4317130ad987ecc3b6608730af59e56b73430a8d2f38766863f2249bf3b237a6863e4a1713053287f142d26080305a18b7ac4181e1a18452877554d42b6a162609aefc17ee1de50b729984c3f3672c35f00876fb6d431fff0f5fa5885ec4216fed350c22950642baa106149aefb754308a50fffb528415ca16e575e0af8042dfeeca1615082b6c2b360ac7281770a863ca209514050960bc147636cd25727b286120e0b070acd87e6c10761edb4050752863ffe9e215190baf04114a1fff4a00abc84158e1ec70acd87e6c15b60a3b405082f642fb21faf05979511ccace4796c050c30042ce21e5104a8836443d222ad8d790c7ffc95ca5cf7048382c1c2e0e159b0fcd8316c3d4e1edb0b539330c16260d1326e285efc83da17cd10e896d543ca2095106c890e13464308a50ef2ad303064308a50fff8266c2f360a5b0acd87e6c2cb6090704538569c2b8ef9210ef285b94cc26ee214f107e486114a1fff35dfaf8856c4216ff064282214101e1f6f0bf787cc483da21d10bdf827442f9a4c2edf10fb8843ffe9e21db1085bfbdc431e1d25729330c802a6284fb10c59f56c431fff5f008203b2c431f250452bc8849986ca214d1085b9413b28220cd10c7c9413b2ccc16be0728863e4a1fff37c37c8863d4e15a70acd87e6c120e179b0f63940cb04431f250fff9be1c114a1fff6be082b94190a0885040787dbc2fde41ed10e8950cc3e4a1fff39e2856cc3b6615cb7010829942b8a1faf2f389c1fc3f36179b74207808614e21f250fff83114148a0b2f0b78912141b120adb0f6d8bb1c2b361f9b4c2075f06c05e72c30fcd87b6c14760bfb0ad3bf3055782de8175e0c7ffc101dabc18fff8203c3e4a1fff2a1982185a5821faf3af19959ca88e73c51a4e82ecc3f660d0d0bd9821cc1b06084b0f4d87fcc13161f1b05a188745d38217ef0b3485714d39e0c58f4e0c7c942e261f134960b07041746176305298594cd8fe1692e0e0c22942e261f130fff8244c1a264ae504be85b1c138e0b9b062d826ec11f61e7b6560830e43d72)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf70fec85c84114a17130f8992a44db9e0adb0b6d8566c1736083b0f838261c1a7608b52a248294c2ca608c50b49a47c4b1ae90010af49024b23e31671186b9f1242c125acb0ff08f38b7de31f25047bb4bc4b34e17212ae7910c4144616ad05a183514418208953066856a46365faf18f538569c3b4e159b0fcd8596c15b6179b0f1d9050d0141d2f18b8985a4c13060b4305fe9614305e308a546d087cfc3e3e0d3f058b830a4e29e088d62787d3c70c22c4f1040685a343c7e66036338713c62b9ad8f10acfa36842e3dd8f1940882294fb9e17370f8f85cfc162ea7710430830a43e4a08a504a6b3dc43e4aeae10f9685c14148e44c3339573dc613660d0521257ddc62ce208a5061d834ec48827952d3b8c88359b41c771860087ffc18820a4105b08259c1b2e1f970b2bbb5c42b9a93710eeaa368326e31f250b8b85cb41aae0b67054b822cc2e0a9d71a5df9cf13dae3cd7156b8f6ec42e2dcd7185309d91c3b9a0a96dab8c7c9592e20d17049b82cdc17be0c3f06afb9f842e5a163f0afbbb6c411bdc9718f92b19c41aa20967061b87adc2f6e0a770b9bbb9c42e5a097705abbb6c4156dee7185abb59c412ee8e718452830a4185a714eeb38c229413660c292276933db8ce3a8713609a90c43e26ac7179388214c3e7e172d39e2ae1c3e4e3167171388302500e21716f138ff1c416fec271869fa09c62e5acd10fe38fb1c50b62f0116dd8832fbd8e315cd71d86b1c7c8e217170f9f832fc157ecd117438b3683c8e3ece14c3887fdd70e215cd41d86e1c6141edbb0ec38c5c857d619871cdd887c93d0e315cd51d86a1c63e4a0b33045985e9492ce16717fd887fc410ee1f374038c5cb5b761ffb18452adec42e2ec7b10ae688834ab7e0c2904469feab6f6316710b96b1ec4181208576dd871ec70b62a5b17f707eec63ffe15b7518876ec62e42a9b0cdd8c5c157c01ebb18b89910cdf62275cf0ef585a4c2f660a9b2ae778ec6e78a83b0d1d8c7c942e0a70c4c1d8e76c4121e17f71c339768b3b63768311067b6c62e0a643ed6d8c7734153dcdb1e688aa6c4197df5b18fff823fc15fe167f5f5882cfb4b63097f05bfb34430b631fff04cf85e7c14bef350ccd8c7b6c14762766d4d8c7c4c3ffebeb10fc98795c3cee0aff60d8821843c1dc1b1845287a3418527abedf58c7ffc3e1ac6b10b4287f9c182e0a370f478787c3d3e50ad0452911fc839dc6b18452858742e261fff5b9882a742d3a16c30f618270c2b860c570b2b831dc2cee0c5f067f830a4114a447f05ff826cc3e4a08a50b078341462a6087f38a782ef5c1620ae504428321459020c1f067787e6c3e6209d105839e91c1a6a0c71062a9003c2de5e0b19e039cb0c1a6a0b350fcd831541a2a1f471f9083074155a166d22a3821336e63161d0fffb4cc4113a0c9d05cb87e5c3f6e0b9f0fbfaacc4a15a447ed598c22942bfe09b32f67ba3041149d3318f9287ffd0fa20b330b9987ccc11661ea50ed285e9410ca30e5058d85c6c3e361db30bd9821cc1b160d4b0ff58232c3f660d6b44988205c142e163779a88267b126308010452858756fa2ac316e18b38c43c520d29047382f3c16ee0c29238e822159f41ce31a856bf0c54462e63106ab825dd1dc1e6318400829c4114a823105a885d443ea209674db082214190a17d70eeb9f51416f270ed399a8228b44630b61703093d3b04637f8346707f0c6122e5ecf051f770c61aa21e67066bb90c3586308a504f282b959fa2c43106a88799dc8630d375218dcf142eadc431dc188245c919e0a3edc18c30042ce23c9d581882b842dc20d575e88831436063e061045285f65ffa28611267ba00c689da0b56ffe8c200414e21761047087c5c640e0ae6e7e8c239c19ae48cf05e76df463ffe099706cb856dc3b6e174f6bc861f463e4add5104ec830042ce2d9d105b082b842dc2080904b38239c122ed5d10ffc82d9c114a8e6106ab82214190a17e70ef3907b443a20a9704e8a1b43aba31f2505b38341414a2bd1106ab859f558020a96ece8c7ffd26a2f1d10adb876dc2e9eb790f8e8c30042ce208a555a8835442fe20cd7069b82e0545a20cb75d6887fe42d6eead10bab82214190a1fd705eb907b413a221d14368c5f343e624c2edd68eab44114a09b37568efe041aedaad1eda0835dce5861f9b0fa38569c114a0c2918cb68b46114a0cb5061487c94114abb5106bb826ccdd0e0a710f92822942e26af510442832143fae0bd70bab907b443a269530b5b82744e78a15b30fd9876cc10e615cb064d87c6cc9ae169305e282994148a16f1069885f3418e1af51b9618f01d7a221f9b0fa3830743ca248430f7ab7304e06676330f1a6ed463e4a0b050b5ba50442eadab51f030bcd44a15a474ef9a8c30dc131e0d1f668864d46114a1fff0f338205c132ee061061491d3bbaa308010538822943ffe0ad904f2857943eca0ae557288220419020b610fb0823843cce081704cb82294728e0bd90f73b4544bd9e0956e8a8c7c94160a167d78808300c72620c9728e2a8804c126a59130d86b946180216710f92822943ffeb05106a882fc42fe20cd7069b876dc170209f1612882c142cfa1f9105ec85f642bae1ed778808300d5ec21756e128c7c942eae0d7706829cb0d7a223c070fcd8336c3e8e15a7060eb9145e8028f60f228c229417b217d90aeb87b5da8020cb50601824455ec20c5105de87bd41a69b0518400858743ffee89167c8858a43c5208e704c785d3d5f225ecf05e76be462cfad300e7c8c7ffd2f220d975bc8c267daf2316df458865e46180216710f92822950b220ae10b7082024122e15f12bdd8225c17b217d906288279c2dce16db04edaf44418060b9b062d8355c128e08c70582859f4143a0a97053682f342ca67cc752c8c22542d527d02c2c8c20042c3acd110ff2828541a3e8991626082d7b13230c010538822943c3a17131a0985f642c5e0c03246791d0cb5ee5ec5051f87e6c13ee6f790b5d82dec160e1ec72e7ba32443ebe51c53eff9431456ae0b4304c19824c2d26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95290b5b64da63ffefd690f6f82f7c187eb168feb4e35a4141e5447321982184c78ad8690fdf635a63e2695690bc9b59a43c1d9569c8b4b59a582d1a569845287ffc1aa20c370f5b856dc2f6e0a770b9b825dc2e5a0c2938a76c5a62c7ed1698b96b9f8322d31fff0b3fa09c42efdc169848787ffdb762172d0407779a7cfc2cd10cf34c7ffc167e0d5f0f9f834fc3e6e0cbf7a78759a63ffe08612a199511cc86663c54934a69a57c0216fecd34ea9a57c0217fed534e0bc43baabe010f2f942b52a52c6e0c934c7ffc13c6ec69058f8267c14be82f13b2385cb50b61ec698f0e87ffd28d2165d057f9d91d00e20cbeca34c7ffd88d2e5297c34711a63ffe50ad7c34f41a42f7db869842bb1dc3b0d308a50f8987ffdba52d0690629823fc18529528e834c22943ffeb329057f876dc133e1edf0b7faed852a5276470664877941aca08e50b72827943f924f873af19a11c10760c3b051d858ec2b360b9b0fcd8316c3cb615db0bdd825ec3b8e08a70bed831ec11f6179b0b3d87b1c177641432572bd6c4165a73c505d082a842b660bb30fd9831cc3b6617b30439829cc16e616f304458362c16560cab0fb58326c3ee6160b04258232c115617ab04f587a6c3fe6098b06958252ceeaa17ef755487ebce37e0a196364a6b24165e443306c187afdc0220b42f554c58743c3a17130f8987ffc2f32ef290fb7a62a43cba095d04d1a42a4133a1e13059782e8c2ec64d2305298594c2d260c8305a18300c1a1a41bf0f2a879b4c30a1f11047a662a63e262a430fb1b93043c2620e70f5187e0c14a590a98f898268c2f521e130fdc85d8c18620a530f018a50bde530c010f0e87ffc2c7209d10518830e418e21e311521827e43cba0a69067485fa412820ca9055483654165e08110ae06cca6114a76470614a54a42c6e0b1f0f2fa16c42e5a1f1eee94c7ffc136e0adf0b3f825fc16fe177f41789d91d04e1952984a6b14a3ca53714f0b96a0bc38a531fff3b23a64a410eeb2c9047f664a61802b1296164859043e6e807106bb6c4a6114a1fff057f876dc3dbe0b3f0b7fb67243f5e0bd91194822943c3a1fff3a8e9330dc0520b2f0b909cf1417420aa1383f856cc17661fb3063992b943b6617b30439829cc2de6088b06a58572c3ed61f0b046585eac13d61ff304a588745a49277550bf794d3c8bc20a25041e983a43cba08456c1487dbc13a274ecec14c22943e2608c50fa28268c14a635e70bb187e6c154e1e12f014c5c84e0fe7b872572a66c469ae1f9b056d8276c154e159b062d820ec2ff641ed10e89d78ce78a16710f92822943ffe15b305d9831cc3b6617b3053982e84154216f306a587dac119617ab04f58252ceeaa17ef044282894ecd260e90f0982114198a17450411829942c121f6f2b148362413a2ab88ece4dd78ccace349d39e282e84154215b305d987ecc2ce61db30bd9821cc3ce60b7304458362c16560c9b0fb98582c10961ff304c5834ac2ed621d16d64b1b275ec217fd0f21b12249c75dac984baa6b263e4a17130fff834343e6a59a77fa46cb2785920adf04bf82dfd84e2177ee164c7c943c3a17134ba4a0bc43d1a93490b909cf14174215b305d987ecc2ce61db30bd9821cc3ce60b7305958326c1096098b069585dad9e920c5d0eff85cb5ab425c332cd387cd55ec2ff4985a18260c41821693044ab0a24ad05cf49b8a785cb42c7ef8893fa9a2e232e9308a50f0e87c4c2cba1dc305e182e4c197e17ff04d985cb4bb1acdb104429050d2ec20912c9a4c229505e21e8d4ea482f65f1120c6f0b969c53b3a93954938a785cb42c7e1e6f3a8e8f0042e429948caa4c22943bfe0c6f04d985cb4bb1a0a250b90adb83329308a529b4ae1243cca74533af198f15a49208af3dc38d35c15b6159b05389cf1417420aa10ad982ecc3f660c730ed985ecc10e60a730b7987dac119617ab04f587fcc129677552e0e8274418e21e3105989b61c2de1d2498f929cf1417420aa10ad982ecc18e61db30bd9829cc2de60d4b0fb58232c2f5609eb04a59dd548bc25c1d04e882aa4188a1738dc24c29c42ce208a50b89825d48352afa10b2982b6c13b616930acd8316c107617fb3e24820742cda16ed0b04878242d8a0be504e2828942c3e41ed04b19cf1443a216f105d985ecc3ee6160b04659dbb3571386d12c3f9cf1317130a710f9287ffc2f3275e332b39cf1417420aa11a4e856cc17661fb30639859cc3b6617b30439829cc3ce60b730b798302c1b160d4b059587dac15d6160b04258232c2f5609eb0ff98262c1a561f1b04a585dac43a2775522f0bea241a1afc8906c1b12242dde0b4305f08274418e20b310b7882914841e70ed05017ea263e4a1713065a83034b34e1f3557b082d0cf81609831060829942d2608956144c35142ea649cefe44c22943ffe0d0d0edf8360c168615fd6244822bc42c21745224282b6cea3216dae244daa55630295a0fc44c22943ffe17d905ec822bc3cde73c52a239d78ccaceaf6105d082a84693a15b305d987ecc2ce61e430601876cc2f6608730f39a56841a1a0d8b0b0587fcc3e36176b10e8ac604d529bb098f9285c4c3ffe17f70487822cc70ce09d925df9431456ae591b2f7b8286c2c361e1b048d876cc2f660873053987a2c3f160a4b0f3582c6c2d360af305a5856ac11d60a9b055585a2d221221531f2389c9ce4fe417f06868224da5e19109845285c4c3e261fff7d788f00557e20cb50b90ac8241a1a9209047b8360ce4feee813e3f87ddc15ee169322428594c886209db0529833dcb1ae0c5b0f1285d145b71b2099393823dd24130801045287ffca6d24c470fcd85e6c2df60b271d7b82b6c2db6159b05cd820ec1a761fbb0bd3a002419ee097506869418cc8861f770afe878442e8a747f065485ea42fd21fc1278e82604192a456ac004c22942c727313283487ddc3cca176505428784410f245e10fff825d417220d0d3f258230c12ba090330d89d1fc19523566d5f8c5c4c17ee574b5f7885e641722bdf10b1c9d24c2d2617210ae99064b7be3) (ReplayFast.packedGroup 6 0x1e8d29d1a5ce3b5731dd57a1ca3683d5731fff4e5c85a5c1a9e0adf0b3f82dfd05721dd546d0820b43fed82b9869f87fdd04e2871948b4672e63e4af0b94b9cbd2e41a0a0b76fa5cc7c94114aca2106149feedd1729e694874857355b621f253383b0583d1731dd51c3387c941a0ac8e8f85cc7ffc101a76bf479cbfce576c20a8d747487afbfe731e8d0b46abce521d26b0323226bce63c7e66035ab863ce63ffe174f2cc187a34109d9739f59cb8ce43eae098f06679660da07209e3438c82ddbd67308010f808205c2f2ed03904f1bde850e320d66f19cef4e4126e0b1f05efa50e5a071bd398400829c43e4a08a50fffa88e42b9ab0e93b2397bdd287217510468856dc2f6e0b010bb8830a4156e78693b0294314b236e3990ad28286c2c3617210ed985ecc10560bab053582c6c2d360a9b531c832d412ea161d0fff9f5b41a1a7b7906aa698e6114a08b762749573cfada37816978831541aaa1fa30641830cc13ae166d05ec82e450821a2398fffab0e4186e15b70bdb829dd1bb28e7105ab6b0e72872e4395a1cac3a3e8731dcd0fdf6d0e6141e17cd0fdf650e613c6d1d8f21ce57651bb2b839051487d9d31d1b8398fffb40e4102e098f068f8267c14beb0e956d8ab763a0731fff74ec822941852cfd90bf28785c2f1e0c3f5874ab764105a15f6e7ecf9f64139e1fdf5874857342e427abef3ecc200537b208810640ac3a41ace17cd064b66f66114a161d41ec87a74147e09b351ec857342e5a7fab04fb68f666a3adbb104af60f673bb2c06141789973d5bb19dd98eeaae3a55bb3de690ae6ac3a31bb30801054085a050062b0e8caecc7ffc101a76bf7cec822342b6df9d9ecec828a531d1d9d9844687ffdd3b3174f0b6f87b7d76c2b0e90eeaaa3a3a3b308010452858743ffe98990bf287f94102a0c15050a834dc1a3e0cdf0b6f8577c3fbe09010b8082c743e3a1f9106148d47412be1e8d68f4827dc185a1721045287d7cdbfe2b5728629f7fc10f221d10b1c87c15c732da590af2825943eca34130bec858bdbcb20b1b0b8d876cc2f6615cb0595826ac1436084b0bd5859ac2fc61fe305d187e8c10460a2349ac82d7c14e21fff04ba83434c88608c30afe8220d96b2e7590b789f5b43c12cf990f188e1bbceb3167106c482cc47912160905a6833442c221fad0b36a13a396b30c3b13c482e6c15da0a67069964d6614e216710f92832d41806514305a185bc474d2088306c482cc4791217c505a687e342cda08490bda87b841a3208590534a85642b360adb05a383144103a1e911cea87e6c147648ed2abf6856617b61f7b390e85fe43d2215b0ef2cc5c4c3ffecd01050d8586c3b6617b30b4d82a6ce4fefa5906868300c9a9e3a50fd2cc5c4cb18a6442ed2cc5c4c3ffedd9905af9daece1b63c0169cc8220d6f321eaf06c18260c1a1a64433e29857f415b616db0acd82e6c107617a7422cb34042d26161b05118354cbb7d84598538859c416361db305b98572c13560aeb050d8d7dc2fc61fe3050182e8c1046cf990b78877841b12f0010b049544418da09d2e7ccc7c943c8a5d437c006de66114a0a255cd0983a43f3617450bcdb4b0415b609db0acd8316c10761dbb043d85fec4f323766e9ccc7ffc96e208c2f1ccc32ac15561db3043982c6c3c36cd00eeccc25d5633262ed27088220c16860c030ffe858bcfc861db306858222c2d9609ab050d876a4a286cd010bf482d142e363a6921236c66614e21671317692a449c22dc99058d85c6c3b6617b30b658572c165609ab04358286c2f56166b28a185f8c3fc616f105d187e8c14460d8905988f224aa22530305a6859b4d3c2081d05a2821b4180616090bda820ec3dc233a8ee4cc29c42e26cd01050d8586c3b6617b305d5856aca28616f106c482cc43e9a0ba30fd191e1caa219899fbd0bc26551330b3705efa1c642bedf099f04c826dc12fe87190ffb782678132be010bab702677e321f3f438c877db7e33be010507baf042cfab7190ae682f3418fede68db8cc5fdc3c1e1ef72ee793ffca15abb08c38cc7c942e0acb190b4b8353c3cfe941105df72c662c3ae319064e82e5c2cfa5447114c78c661002161d0fffb94642c521e2904948263c2f1e174f04e7859f4114a0c292835830b4fafde5198fffa1464132e8e60c28cc59f57c020801053885d843ec208e1040b8785c14ae0b173b5f820350232e4010f06b5803023308a50614830b528320ae52fb08325c3e4a161d2c8d8286c2c361db30bd98292c3e961e6b058d82d2c2b560c6b0b75b70642d4afc1904e88348c13526d1304ce917843e620b6932da7f0663fb2bae93c207706718321fd93c2087cc42bd27d56c60cc27441a466d1337ff98fdb28331721064b94314b2360a1b0b0d8786c3b6617b3043987e2c14961f4b0f3587bac16360b8b054d8772d13d297e9375e858742c72bbe90fec82f9c3e6216633eabb6b8540026814cbf4c7c94114a394705ec87b9df3c27f50ddf4c7c958bd21ee73fa8b0005c7d20ca56ef49573c780276bb0f8b78fa62e26e1e91a8089f2416a615e93066777a63e4a08a504e28329417cae9a12ae785fec15ce1f17062d8276c8909c5e9845285c4c3e2636e705128f004c1d208c560009e31b13d31f250b5285695c3d1d1e9849695efd5361e1e984529646c1436161b0f0d876cc2f6608730fc58292c3e960b1b05c582a6c15568ce90f7382f64ea3a3c010b90b6ba375d31f31154076ba6a6d26ebd045285c4c2c721fd97e74983a4de320a250b2982f9c2d26166350007f3a6114a17456000bff4415ce6a6b0b5487c6319d31fff2c3489f24fea20d830f2195a0c1a19c4e98606baec309d3081d1f60bddc371d30bcf6c74c775500e198e98fc7b1383d1d366037dd86a3a62b9adbb0e474c243c3c1ef0e9e8b4a09c361d3e0e90eeaa43a71b42bb60f074c7ffd2ed21f670f0b85a5c132e1797058ba01c412adaf698452830a5cec257bf044297634192d97698b3887ffd4ad2c4e14f34a4da42fe21ff10edb85d5ca88e6433043098f14a15a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa2f8ee02c7c943ffeb7f9460287dfda8098c058f92a50143efad40584eca47e3280b1f256202830fdeff1c405dc02bffe3080b1f25052fbdfe3700b1f250f0e87c4c3baaa9b120a18266c2b3608a747fc8770c17861eff3a1782765f4f1fff98f92ad5e42e7e0cbf04ecbc5e35ff31f2504eca15e31ff31f257bfcc276571f1b7f98f92825fc13b282f8f3fcc7c954ff309d94cfc71fe650221fff4cfca2fe597f21f7d0fcb87eddd3f1cbf9f9fcbe9e317f3097f417c7cfe63ffea3f90edbaf7e42cfa0d76d1fcc7ffd3bf208ff4f40af7e6114a09b36cfc677e6114a1fff7afcb67e41366f1f8fafcc7c943ffef9f906cb85bfc1166f7a10b82b8c63f3f3167d06abba9e3b3f309e358fc667e6159ec4e0f4fcc2e7c3bbe1eff7ebc87dfbe3f31edf797c6c7e7c3f21f7d48fcf7a05f4f1e1f98f0ea0be5cdf2165d0f2b879dc3dfe42db7d3c8229c2b36099b4b7c877548286a9b0cb7cc79f4197de6f98600a6be42c821fb77d7cfe9e43cfadbb10f9b66be63ffed2f90fbf87b7df4f2f2f98f3e87ffdd9f1d2f98600ab3e41482a2f9e3b8879f55ae182f98fff87a5c136e167f05bfab3e3d9f3dbb1059f6b3e771f216970f5b8353c19be0adf0f3f835fdf4f21e7d0f92b69e41a7db8f98400a43e43d02178f046787b3cb306084f7d3c859f571d190f98b0e85c4d0ef20a9d0b6187b0c18ae0c77041fb2d843e4a1dd5403882ffc1166dbb10ae68583c2e0a6fa305f161de61002b37906408785c172efa790f3e82c5d00e2167d04ab6cde62c3ae579044e82edc173e1ddf0607bf5e6114ab5790b9fa35e41366172d633caa6c31af31f25553c857fb6af31f910f3e9973cec8de579fcbc87755c6c285798f3ebe9e3f2f3080178bc85a04126e17377d3c859f500e20976f8bcc7c9502f217e506afbc3a42c7e08b3544c605e7acf2ae7904afa1845bd02220d19486b9e76cf282716f40859f4121db679ec7497b13acf3fa7904afa19e5b1d20a3ee33cc30a49dcd8679dd3c87c93f4f3b279793c6e9e6160aca78ed3ce45a4116682b8f53cc797d1dc1aa798459a1c6394f31f250459a50e3e4f31f91713c6c9e62ce20c090473ae1a3c4f30c010b3887c943ffeb9b90599822cc2f4a30e5058d87c6c3b660873044587ecd20f2164106a887fc43cce0cd70edb821dc3cee0d77583c857342e5a76474f346c1e67a8ed8710f9b641e77f721dd52cc19d91cde3a5a451ea36fee63ffea7b9047f82bfc132e15b70ba787b7c2cfe0b3f6dd8857352ad1a7b98452830a48b06c3b9040b8785c2d2e1797052b8255c6a520b170b968359d53620c970be6abda387731e1d76dc831742f6e1f3f5bd8877fbdb73d5b97adca79a42e5a4966fadcf1ec4187ede68eadcc30dc3d6e0a7704bb85cdc2e5a803126eb6e6e610021f250fffa06e415020d510f5b856dd437217370f469a8152e71a1b98eea96914ec8d81b9fb5c8799c19ae17570f92834152872b0e90be685adbed731f130fffbaae410a60ccf047fb6ae43e7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xccf04e7a7813fb0b0a710f9287ffd2b0a0d5106788259c11ae15b70bdb829dd3c0995858fffbba143fce0d8f0f0f8247c2d3e1e9f0acf8767c3f3ed1850b8f931fcf48a8da0e8c2c7c943baa9e850459859f4160a16f70616a75c4193d9e85c0388597bdd0b1f255e82857356d0a1f677a826da162ce21fff454283024122e0d970fcb8215c2caec7715542abfe42e2daa858b96859f41aad8a858600859c43e4a1fff6242859043fe21e67069b876dc3f6e16777242877542e5a0d770bab822cc2e0a09d90b3eb8263c90b1f370f3ea3683890bb7f90f9287ffd510a1edf05ef830fd3c09a8858f9287ffd960a90850561a781419fd90858f9287ffd5e0a1f7f04cb85b7c13b2fa791e4e98f14101daf058f92b2415080a87054b828303d5ff19705d7fc87c943dfe09d97ebc61c163e4a2811567c832fc3c1e172d553c85ffb960b1fff0fbe8577c13fe08ff0f9282765f4f2aff90f9f85cb53d01bd05c882b34142bbe09ff43028283b9a0b1f256a82bd4163f1e15cf53fc754178a0a0d370b3ba18142eadc5058fffa641419fe16df43028203b320b89050b2bbb81416cdc9058fefa7813120bb1050561b4413620b2811567c74417dc0a1e0ec882c7c943ffe0b610f3387d9c132e1797052ba781613b2acf8f702c7c943ffe8605048b834dc3f1e0cdf0b6f8577c3fbe09d959bc61816180216710452b1fe43dcae7f97102859043fe21fb7043b87c9413b2faf8f102c30042ce2dc0505208302410ae) (ReplayFast.packedGroup 0 0x1f250fffbf614145208e7066b87a3c2e9e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 76 ||| pos 84 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 76 ||| pos 84 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 76 ||| pos 84 ||| neg 103 ||| pos 106)) (b4 : f 4 = true) (b20 : f 20 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 41, 87, 90, 113, 145, 152, 168, 207, 212] := by
    by_contra hno
    have : (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 76 ||| pos 84 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 41 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h41, h87, h90, h113, h145, h152, h168, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b20 b43 b45 b56 b72 b76 b84 b103 b106
