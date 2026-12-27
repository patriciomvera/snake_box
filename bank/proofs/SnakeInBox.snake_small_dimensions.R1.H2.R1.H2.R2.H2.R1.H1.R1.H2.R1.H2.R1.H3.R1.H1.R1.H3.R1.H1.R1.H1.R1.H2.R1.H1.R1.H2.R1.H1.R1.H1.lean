import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559501)) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 117110136316053) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 84023517546408279781031942) (leaf 118208171548823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119309428007063) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 125905692598437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125906229502117)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727649128485))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 64324987412517) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 99517816152213)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 125908377215173)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 56630687883271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 118211393151111)))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729796874309)) (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 44535388921925) (.fork (leaf 51132458688581) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59929625468997) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523106831) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134704470319253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 122610110881991)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 135804116164759) (leaf 135804653068487)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 103972048137830297584173128))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020))))) (.fork (.fork (.fork (leaf 1826911) (leaf 52232641437727)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 122609976598687) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025113761)) (.fork (leaf 123709890961617) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 147497805479605312215908520) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 139104127590573) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (leaf 132507191877809) (.fork (leaf 132507057856721) (leaf 132507057660081)))))) (.fork (.fork (.fork (.fork (leaf 132506789224625) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 135805189939383)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905641238745)))) (.fork (.fork (leaf 136905641238713) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607285) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227341)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4325717) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4325721) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4538767)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4555247) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543863340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 123156845821996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 16308863020) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 116562057658446)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17650b1087e52785308211614c77942f2934298535833ea48531e431c14c250c50531dfd0afe8224c1a06089c97e4c34a46f930d45062c49f2610820ce915e4cee24116533c98600825b477e2097a96e4c31cc2ee135c98abd875ec16f6086b0535879ac127608bb0f838e8443ca93ac9841e8790a559317ab05d54cb2614d608fd0b838250a59931671057187ffc150a1685064f8279c3f1e090505d289d263fb62b31061d4ad2615521d7899a4c241441e123498b3887dc419e20b0517c4495263c9a39498bff835342bbd31499428877b43d162e4984198772a6c9316730bb84992610660c729d24c27cc2e660b8a9924c2db415c609430f2182c0c3e0624909c24c22646f120af29824c58841392095104204be263c9a3d889bc4c28cc3fe5278986858ee2614660af295c4caa4413d236d11da84f626180216710bff87ffc19fe0a17064882a44716234d111a88f0c410121609146885eac17621ec10af08776c2b76087b0f3d8581c2f0e1e1b1c80829ac18760ba51c848d4224613289104a18b2443c85350986268c4245be1390985718334c3f59310985b682b8c2ea608930ee28318c113a1e8304fe8590a44131deb1bf8829ac10621e1b04384e0262ce20a911298820241756275106384dfc6180209eb1df8c5eac57e30bab0ac04cfc63d6a09e504ca4f7c62bfa089c96f8c59d42d1935f18ee0823e42cd139f18efe8214a53e30b6d05ee8345243e308010f4582e2c106617330fe9827cc160208211e78c2ca411d12cf18b7d856042ad6096a9c78c27ac546227309878c211c720120f19c588f1c478623d7115b88edc62f56235095b8c5e1c72021e4d19184f5c62ce20bff0bff85dfc3efe23510bd585e1c7202273118e882a442f3608090f358246c17613c7185b682ffc2ffe39311c80886c42efe1f7f1398894c41756096b0bd5855ac2b3616fb1548857a413d209430f2182974187a089c90d8cf2c43bd60beb0535879ac3c360b7b0f2688ac65a6216709e58c2a443c9a3d911c988e40271630d0704438a9442f56156b05d585fac4a61273184f5877ac566317ab053587dec173631d09698c31c41412156c9298c98c418013931860085e1c108e17ab0535827ac18d6263186488e8c6158215809518ca1847201323184388ae443c353c318b3887dec2f563d509218c28b42ee138318600859c43aaa09e90af48250c3c860803064c85604174a16c10fd48570417521dc50f4185a24116931d19548827a4608215e89768c82443af536d18600827a43f5215809568c7e443d6132d18fe0857442d613cd19220827a259a31e330be54d34619220a910ef08a3461802167104048560417620bab13a8c5eac14353b5185d48771256a31f710b384cd4613c2158091a8c59c47aa309eb050d8e1426aa30a910f0d8e54614d61dea94a8c2ffc5ca217d9041c87d3a5ca30bff0fff8245c3fb21f669528c59c42e0e08870535855ac3c3617eb1c28ced84176128518400875b4132a15950b9e85884104232609dc8c7fa42d312b918535877ac3af632c09ec8c59c4458208090ebd8824418e129918b38825b443231d7b05bd829ac3cd61e1b05f58d58255230b6d055e876f411393c91842e8227259230b6d1d8882b8a492308931c48c27f4113928919f0882db261231f2905a04824614d61e1a9f88c264c10ba08029b88c79ac4e23179b04f44ec466a22089d0fee8340c16c62d1184c98224a6a230b6d05718217413fa0b631088c2d4c11253e1184de822f411393611862c8d0842fe53a1185b6875542dca2211862e85e7412852c118f2a8595418ba083d044e4a04618021671045d832ec14d61e6b0ef58246c19220a91040485604158217b09af0c30042ce20b6d0bff8599412ca0a5f1fb085a7c3aca1d9f0466825b42af60b7b0435879ac2f760beb05488202472c120e184048f9827ec30acd062a825b462c208ba9db0c202415212b618b3887dec2f5609eb050d8d5861522080906384e5861a5a16f494b0c561c62c30a6b0ebd4858614d608ba9f30c78242de92e61841082c026cc3086b0bdd499862c861e430ece8200a64c30b010ef68f1861666173304154d18617d209189230c2b8c498222a09430c5eac2f0d306197208c5046a8221c11ce088084704234a1041c8b68455413da1865482c025b430a710b0f87efc2ee139a185b682b8c2efa1f7d0b214fa862ce208870ab5878242fd60a909550cc2843c9a096c9150c59c413d61e0905484d28614e20bff068f829fc2ee130a1853889c842ee20c271d904dc861a5a156c9390c5a9c76431e4d0ad6855b452420a6b0635888844a430c0104908560252430ae304238a5024243156d04a18790c6c430b930fa98224a744315d50625820cc3f1522218f268908278430903069a4b0863d920d189a10c20cc1815242193e0855b270430a710f7b8243c2ee120218538833bc3f3e17709be0c20cc3d1527c18b3882b8c2b5a0b2d0f048224c15223a810bc34970616660b009ce0c29c43f2e0cd70bb84870614e21fff0f738205c2ee126c18fbd85eac13d632c1854888b062ce21e090ab64b30616ca15e51060493062f5638c18bc38224a51830d3505aa82cd241830a710eb68ad042ee217bf0f3f877b256831d6d050f85c7c3bd93d418f268b506135a096c9aa0c29c43d9a17ef0bb84a506165a089298a0c29c43e3e097f0bb84b90614e217050ff785dc274832c4106484a90616da15bd065e8227278831eb50eca4b106180234418ef08560248830c0106488a1062d8215809820c300417561f7b0ac08300416da16c1063483244113a17eb052e855ac110e09429cc0c300416da1fa9043485604113a368184b5855ac2df53a818bd5827aa55030c010fed828ec2f561e6b05d582fac71030c911440c57842b0130818400829c417fe0d1f0eaf829fc76030b010bb88cc062c661e330b394f40614e217ff040f876fc2ee13901857182ffc2ffe22010bbf87dfc19fe0c1f05df85b4c13a608929100c2b8c17fe1ed30ae985f4c3bfe0b1f0b3f85bfc1125) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd33069787bcc406932358bff833cc3d16203506978320c3c7e1eb50af285e52406b0bc50b6c85ca411d137d5840082f143ada17ff194a877b43d6a1dcb0415878fc106617330641833cc16660d2f058085b6413920ce8956ac5ffc2aba0b03194a87ad43c7d34d5840085ffc2d6a1db50fda878fc2bbe359514628ae524eab0c0114aa8e4042f0e08470bd5829ac13d60c6b1bbc82a4252ab3a55195282a442fd6156b04438995651221e429d2ac300460aa28910f218341c110e17ab0ab582eac2fd63778982ac30043ef616fb0bd5855ac13d6096b1bbc4ae56652a0b010af287f4c6f8217949acac2f1478521e8b1d0a8762a632b1dcb0be5820cc3c6617b30b3985ac415a23d00994ac20043ada28c5058087f4c166608330b9987a2c105625e89f8ac75b42ffe0ca90594877b41a5e1dcb0641820cc3c7e1e8b10d24945610022af905e24a456178a1ed905648da9419d20cf30f798e85610660d330639821cc56f13c15860085ffc3ac22ba50fe7823f46d4a09430620856041756096b0bd5855ac16d616fb1520856825bcb080105e285ffc654a28910f218250c180608fd1ab287884184217c10aef82c045f8a1fd30b9d822ec106617ab053585fcc2f0e1deb181282a441a5e0a610eb085b643f9e2d6584c28c6926acb0bc50bff8ae94152209eb0ef585eac14d617870ac38c924604a23090f1f834bc180a16d90eb7835141a5208e90679820cc18e60c0b1e8082b8418b12ba585e285ffc14c21d610fe7826143db20ac91c24833a2634b0ac9044c486963d6a3c289f52c31042b012ea58522876626d4b0bc504c287b64159230849952c200418020bc50eb685ffc3ef616fb0bd5855ac13d6096b05488324414c21d610fe785604130a1ed90564831042bc2308506978308416021fd30599820cc2e660cf30bf9820ac2ed208990b948d09615fa1dec9212c20043f820a2105804c09615c622a904418224a5f8b2c1105b64df1618021f7b0b7d85eac2ad609eb0b9d825ac7ab20c9092e2c300410fa0d05123c8790c128638f10648856042d8209e90acd85e6c2f561e6b0fbd85e1c3b0e2c909462c2f1414a217650fca87a2c3b16083306998ad1618e608731e808f5162b121eb096a2c2004178a17f30ff9820cc14661fd3063987ecc7a0215890f5885ac414a20ad105804f11618020bc50bff8341c2e0e08870bd5829ac2ad60bab0fcd8556c3ef617870bb582e6c117615870bf58981415220c910eb087f3c2b0209850620857843d820d2f056c8a2a42bbe38850ea78341463a13885856487884610b080105e2833a419e60af30f79820cc14660d330fe9831cc2c160d0b043982c047a020a510ac485ce4116216d1051c4981610020c0105e285ffc178226790ea78fde42bbe3d790b92830143ade15a1062085d04118208910530875843f9e17e90f6c82b242eb20ce90697833cc1a5208330fe982c0414a230a89d7cce3e478812af9867987bcc10660d330fe9831cc10e63b789c7cc7a2c10660c4b0b958f0827ef30c010590856026ef308910ba08560276f30b0115bccf40466f30ad111bcc56242d613d7985718a2446af308e30fb18f9e43b46089298bcc7ecc14660d0a9f3cc2db4104617a3044e499e618020d210ac04a9e6160a2c7906838f26471612c79923c894847771247985d5831ac12d617ab0535855ac3d0e08470b7d88c2277732b611edc821c4477322091c044f6e614360d1b0bd5855ac2f0e323894dcc7ffc3d661f8b0ab085f525d7315f5065f4dae63ac21698935cce56415c53ab98b3882b8c2f9a156f0ab682014497134b98f04882e249730c0104bd875ec74b20b7a905ccd54445613f39857187e4c2b261db8939cc30042ce222390ac8876442de21ef105eb82c143f620a1b0f0d8346c2f560a6b0ab587dec2f0e1707191cc2e1c461122398b3882b8c7db2252105d5831ac12d617ab0535855ac3fb6097b068387a1c108e16fb04b68e6843f9a0b0511848e7662ce20ae3054285a1417493ed98b3882b8c66b20a850b428247c160a0ba50fed830ec2c7617ab0535855ac3ef61e1b0ac385dec512208710fb182c3412d933598b3882bc46f313d599db4859525ab33a3104384d56619422cc892acc756410213959850d8786c2f560a6b0bc3875ec2e0e212104b64e9662f560a6b0f3582eac3c360beb1290898c410e1385985b68755444220ae4902ccfa847342246097ccc56b411253799994c825b46932156c95ccc30043e42158091ccc2b8c17560c6b04b585eac14d6156b04bd8341c2df6096d0ab68a90452421f530f214ca6612f628991e4cc5eac175625209a4ccfa84734227c09c4cc20c42b0128998b38825ec3af60b7b0bd5829ac3cd60bab0f0d82fac4a623b610bd84b4661a7a09429a8cc57944ed1251984c287b6415920ce9067982bcc10660a330af987fcc17d20d18990cc75b419e60af30419828cc3b96084b0ef682d942fa920198eb682ffc16ca17150ef682f2c14660a4b0f958f0827bd31f951e1485d94160125e98fca82d943bd929e984188dda263d30801197482c0410421de5047482d046ad20cf29974c75b43fa60b33041985ccc19e6082b0bb48c3a62b921dec9074c25ec7ed317ab05d58dda62b020c0093b4c22a413b93b698f608560256d31d7b10b08595246d308bb1520892a25ad321a91e944d5a610660ab292b4c2004178a1ed9056485da419d21f290b1082c046f521fd3057e8567410660c2a9634c200414e21fa1065387c9c3aca1eb51d10824d25f5317e50ef64dea610021d6d0f94822a464c133a9841987f4a47530cf30579820cc146615f30ff98d182535321a905804c6a62cc2084090d4c29c4139230a90b10859843ed217711954c992419e522a985b68790c128617031c48492a62caa38a98b0a8560251532a410b2a4c2a6139217650b1087da46e532bc9042049ca6146608b29d94c2db453e23ac9068a48ca666a21e889e94c2c045a531fd30619858cc10660a330f19833cc14161df30bb485e6415921de89514c2c046453) (ReplayFast.packedGroup 6 0xa6b042d8796c18760ba504e285b141a5e1fe90eb785b642d320d290474891f43ef617ab054d858a240c717ab0f434fe8e180223290600828c42b013ba3867d8561c51221f6291d1c29ac2b0d3da385718a2443ec60b5305214e68e15c61d61052282d445946252106388286c2c3617ab043585e1c2e363f229651c2b8c17560c6b0bd5829ac163608471f91c34242e5a08929b91c300417561f9b1290856043fd222090af085c426a470a5b0b2d85eac10d60bab0b0d8a70a7c4717ff19218c88c3f6d2623868d855ac170d2a2384238224a64470ae30eb08291454f234c318e185eac14360a9b052d8321c3d0e16291752877f42f06089304718211c2e460a6b05a8831ac5387252106384c70e16da0ae305d587e6c3ef6178712908a244113a08930efe8cd0c650534c38571857f4137a2e430bd582eac3f36178712908224c104608e319a1c261c2b0e086b05358596c3bd6170704cc85c44148615590ff44b90e16da0a5b0f438ba943cba08e29921c5ffc2b1a0cbf05228be0c2f0e29830bd5826f42c463f838f438238a5f070ae30449877f41846172d04298291c2c8e17ab043587dec130e3d7894c1c2db42f0e08470bd5829ac3d0e0cfb144882274650717a30fb148a0e2db20d2904744b20e10020c010eb685ffc19e609f3041985ccc3fa61dcb0f1582e2c3bda15e50eca85d943aca0b01065f83104195209dd0f918a2442c4636038eb18efc43d0d3a038bd58286c3f61320385e2875b4130a1ed905648c6345cfa23a904f9879843daa17331b3e82e2c3bda15e51e204cff67132087091fec27242eca084096fec29ac108d35fd8af2822a43b2a1f690ab28332412b93efd8eb68772c3c5635190ef64ebf610020c010eb6833241392095d0ab2856046cfa0c410ef682c042bca1fd31be0876524efb0bc50eb6833a43ed20c251bd4822a414a21ded0ee5820cc121608ab0be182ae25cfb251905e24d9f610021dcb0415820cc2e661e8b05998f1043bca0b00923ec33cc15e6083305198772c3d560a2b194e4def6138a089293dec5ffc571a1fb70fc48d7b42d6a1db50fda878fc2bbe3bed18c687f3c583a338d0f458262c10660a3306398312c3b961eab0ad5828ac14e21d6d05b685ffc3be21d61052285dc45fba252105d5831ac12d617ab0535855ac15360a5b0fed8341c10b608470b7d8e404653a1d9904cc833242c521fe90fb4832743f3a1ded0521822a412b23f2c97eec2f143ada0ce3057185ffc3ba6215d112e8300c2b0626b50ef6880d42bca0d2f04418ed742e2209eb0af585eac10d617870b2d8224c3b320c9306648304c19d21f69055682314124a16dd0ea94ed7619c60ae30bb0855641a6a099905568296c182617ab06498e30242bb0801060087dec2df617ab0ab5827ac12d6311c912ec20042ffe269d068382c1c3e0e08870bd5821ac3cd6156b05d587e6c2f0e165b051d85fac653a1d9904cc85c4419921fe91b0e87da43cb20b010f948fcb24d3b331d194e8b872553b0a6b061d4ca763ada0b6d067182b8c11fa15fd0efe822741126155d0629877b4182615c905b28570c2b39331d8400830042f0e08470bd5829ac13d60c6b188ec5c446c3a3e1d9f5282c025c3b289105214d87618020bc50bff827242b020ce90af0892d2583b1d6d0fe982ccc106617330f45820ac7fdb1f950bca82d944fdb15e50ef64efb619e609f3041985ccc3fa60b8b19c64d7b66e5a2aed04d28e4042f0e08470bd5829ac18d625211d76ce4c446a12aed953c8ddb44ada265506838221c2f56156b05d585fac4a42356c9fb6c57842c523b909bb6c7dec2df6298d0bd5855ac124209eb04b58d5b64a62234892b6ccab46cda08871c58855ac2b6217eb11a44d9b616da0ae30bff8eab4152209eb0af585eac10d617870b2d8aeb43f9e382905b6857741306089d0fce8ba92575b080105e2826143db20ac918c6833cc15e60833051987f4c3fe60b010f308aab411313aad95d28aab611fa378c9956c94843b620bab063585eac14d60d070f438211c461120ad8bb287e527e5b1d6f040282e926e5b0c4116168a634625a252105d5831ac2f560a6b06838211c720226549896cfda4180209eb068382a44574a1581047e831ac2c860a6b18784b0b63ada17ff0601877c4531a22cd18c689e344d6a1fcf06978758419061e3f1448899d43bda1dcb041987a2c434a15df055082a4413d617eb0bd5855ac2f0e08871dda48b3614e20bc50eb682db42ffe0cf304f9820cc2e660c7306058772c171617711e2682274193a1ded06548dda418d60a6b04238e40454f2224d0f1f8320c1a5e16d90fa28c9363ec20c589126c869472913c4d85e285ffc2e060b030697878fc2db20b29067087d1418b1378d94488250a4f1b0bc50b6c8f3c2571b09311e464ce36100217ff0b5a876d43f6a1e3f1ef48577a531b2cf106004c636178a1ed90564833a25d1b156b0bf54da3614e20bc50be58f9d445e9328d8bc385eac14b53c8d840082f143ada0b6d0bff877c4171229150fe78758469aa2755179a8aed42bbe2a4119ba88bd47dea26b50ef685574113a15fd1ffa82c043fa616330419878cc2f6616731e80856243d621e51065f87e343ba63c4504a14ffd6178a09c90528833a43ed21e250612822a43d6217b30fd9897d610660a330b058342c147217389f7ac2f1419e61ef3128a820cc1a660a5115a248bd610020bc50ee585f2c105608330f1985ccc2f66167305998f40416021589052887ac266eb0801053882f143ada0a01128a89ad44cea1ded0be58f9d6632a1e330ac48d9224ceb0b6d0bff8557419522035044e87da41a5e15fd06648ba9414b6165b0bd5821ac2f0e0b071ddace40460492bb5840082f142ffe38b50500894544d6a3f15047485b641a5e0c830f1f87ad46b2926b585e282db42ffe0c9d0ae48227419d21703125ac5b641a5d38b585b68ab546e6a089d064e8df525e6b305519524dcd610020bc50bff8c8d410661fd3063982c047a020a511462856243d6a1eb10f1f821cc1906))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7b067d85eac14d6097b04238e4044d8126bb9ca882e6a757729f305e24aaee484a1794995dc7dec2df617ab0ab5827ac2b36096b1c658324261771671057185f343f9a1e6c9b9dc5b041021273b85ff821d42f6a17de999dc2db415c6245b0bbe821f45c75253b84798282c13520c58989dc7e2c3d961e2d0bea4b8ee17fe17ff058f87dfc72b6365b05b682b8c3aaa1ebd14ed85b34113a1f7b0bd587fac16360c0716ed85ff43ffa0a110bc985f244ed52ddb8eaa827ac180e345b05484a76e18020b6d0571875543d7a089d0fbd823ec2df617ab0435855ac13d61fdb04bd8301c3d0e0bdb04b589b042ffa0a11050985e4c13260ba50bb185604423615e104318771272b71d551c808574c2f0e17fd0bd58301a6cb70b6d192d85eac3ef6232a992dc755413d60c070b888d16e15321ffc922dcd26c2f561f7b1bcd4c16e17fe17ff0bbf8aa443efd379b85b682ffc10fa16ff11954ce6e2e360d0891cdc78e43b713d9b8572857d25b371e450ee282e924b370b6d057182ffc3efa16ff043a8590c160e08870435855ac2d3617eb0548875843c51349b85ff85ffc13d61feb050d82c6c15360cdb0fed825ec1a0e0c870f438291c4c3616ff0bbf85f4c10ea39a0948dc21f43efd311b85698224a423716710b8882a2417a60ba4930dc2ffc2ffe087d058f859fc68361f7e960dc754418e1341b85b682f4c3d7a089d047d833ec15f616fb0435829ac3cd6156b063d8211c11b61dbb04b58a6ac74d6171105488ebac174a08450522878a24dd71e5106584ebae15c60b251ab58cdac4ed617631475834b42b2617229475c2b8c1a12166d0669823446ed70c23044949dae3e9a0a6d04688342266d70c010ac082b043d82216a9ab5c2b8c2ea60a6314908214c1125216b97358f9ae2c9a17629735c798c1246167506464e9ae2ce208090b04875843c120ba50f148c1ac3cc60a6313d54c1ae15c61db90429878e42d8a089293d5c2b8c2cda1763066988eae144608929ed5c2b8c2d8a0b7904498288c3b7129ab8b3885b346a560c71040485c426d571dcb0415820cc2e661e8b0599894aa79573f8b06004b2ae151a168d0bc6859d271570bc50ef287f042f2a1e8b0ec5820cc1a660c7304398cde46941232b8f5e822727a5708931695c56b415a5352b96ac830024a5708010580890944159312b8eb08266242571d551a658290c78562fcb0be48200c5b96388b06034f0ae2bd2159b0ecd8cc2c2f56086b0fcd8596c3fd236b897e5c30045b963f0b0bd5827ac15361e29054c8c12a5b970c0105b6827a42b360b9b198585eac14d60a9905d587dec3bf61deb0b8885604113a1ec1049e4d32e1a0e244b0b834e32e50820ae89465c9d2c651530cb85d585eac3fb63b4a97a5c21cc1a661d8a93a5cb12c76970a4505d24ad2e1802167105b682b8c2bd209e9052e879742b023b8b0b608290c16a60b630ac3829ac2c121deb0b884892e2b0216c10b884b12e3fb60c3b1225c5eac4d15384b84198b72250970d3304394c12e2e2216c11fc5c560410221fab043585baa77170c010b3885c1c3e0e08870535879ac2ad60b9b051d85fac13d20ba50b60858242e21268b853582e6c7e1609e89945ccc2c611626790af4827a45116388b8bd58fc2a51170a9b0f144c22e16da1d5513054fc2e18020b6d05d587dec2b020c69044e4cc2e16da1d550acd8766c173617ab0435829ac3ef60a070b838d02a5c17158104f085c424c170bab04b585eac2ad60c07068385bec68170803044e8340c1485280b840082f143b9617cb0415820cc3c6617330bf987a2c3be60b330aca8779416021e6114f9c22643e320ad905f44fbce3ada0bff0ef687cf43b96083304954cbce138215809179c211459653cf38fed8e3ca59e70bc50f6c87b2419d138f3842282e9251e70bc50bff856bc3bf22db297b9c20042c422e6093b9cc5243ad93b73853882f143c4235730bb885b4446f13573840082f143b1216b10f58827443f220b009739c2f146d1a1d89042887ac254e70b6d05718341c3d0e1f63047182d4c10ba0a429439c2db41756096b0bd5855ac3d0e16fb19b14eece18ea1ff495d9c5eac67671f7b144848ece2b023db3856085c425b6717ff13de856ba4b67228305e24e6ce2ffe2b8d0ad74c6ce178a1ed90674823a43d9216c91bd44eace12721df11e99821d449653cb3853a875d259670ba5154e8ee8a4967265305b6825ec16f617ab0f3587dec3e0e089d14488340c3c853333847082f4464a53d33860085ffc103e1dbf13de8b84c2e4a2033153c87edc788a2de51a198790c51221f7b0bd5827ac6ef134338bff8220c3e060d2f15a9878fa40670c0105b685ffc3b6a15830bc1878fc56a60d2f1b6985eac2ab61f7b044e8a74e7da6158098e9c238417a20b409f69c578414d208d89b69c300413d615810af085c443b462cd29e69cfa9418012cd3860082db411820cc1046c8756c16b6086b0535823ec2ff63b53849e8227256a70bc50b6c834a41a8a08e90679820cc18e615f306058f4043bd22e53857085e626ca72c1d05804994e2b5a096c9d29c7ad410292a538486827d264a708010fe982acc16021de518484914e2ffe0b050fdb85634197e1da3164985eac15360a5b068387a1c4d260cfb05358216c3ac209990ecc87fa411060a4304de858a26d271e330b1949a4e16da289105218758c1a061623044e4b24e3f361f7b1448875846e260a6b0f2d85c1c5dc609989b89c2db43d3615870eb18588c113a0d03052182c1c10d6165b0b148ba9262272019049e87b9475f12e139f1187584148a26e3100985eac3f36241305358768c774524138f2d830ec133230e305d24804e14b61fdb068387a1c13320ba51ed18271447c70cfb0ff4829ac10b535e385d5825ac2f56156b068387a1c2df63da29771c290c11061fe89371c57f47ac53ae385d5831ac2f560a6b054d87f6c10b6162905d285a6461c709c50ff44838e16da0a1b068d85eac2ad61f7b05c38cd8e113a15a30fb14f58e178a17ff0ed18a60c7746) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97b1158494be14fe0817139c82eda625f0bff0fff8a0bc13ce0c171317c785c122e2a2f97738759c5c6e24571fa3856b45242209111584a0be17fe35cf1be7859fc4e7217b69be7c2ffc479e0a7715e7c2c144772323091e7c9ce4156e0c7718e74d73e17fe1fd7139c87c5a539f242104b64c73e2c9a27391d678fd1c5c6e27c104b64eb3e178a0c050f02822dc3e6e0ac904c285da41a5237a905f482bf41a313f4f9fa38dc825e9f0801053882f143ada0bff0bff87ffc4c1e3a8f04e782ddc3f8e1fcf0473828bc2c5e1dcf0624820e42fa61eb5160e899dc3d161d8b05c5820cc1a661733063987dcc18961dcb0439827cc548e3cb71db98fb9c2b1216b10f5882b4411121709058085e043ed215a90f6e833741a693a8f85e282ffc2ffe1fff0f6c89ddc114e080f04cf87cfc2c7e1def0f1f834fc2fce0b3f0624820e42fa6200f06528dddc5eee1e6f1c87cfd1c521f164d1fb3856b469ed3e0f8f3085b2447520ce89307c2f142ffe2c0f0f6c89ddc4d2e1e3e9607c2ffc2ffe1fff0fe78239c10ea0a2e9007cbfdc3f8e227697fbc2f1417fe17ff0fff87b644eee08a704078267c3e7e163f0ef7878fc1a7e17e7059f8dddc5eee1e6f06028fd1c61ee0ba50b628593469ef156d1490829ac10c63ba2987bc7f6c18762747051d4bdde58ce31b29bbbca2dc2b6d27778400875b43d6a2c1d133b87a2c171608330b998772c13e631779679823a419d21ded0b648f6824cef080110d28a8a254ef0cc5193bc218c5965227785ff85ffc3ffe09cf05bb87f3c11ce0a2f0b178773c185e1eb5160e8f2dc610e1e8b0ec582e2c10660d330b99831cc3b96087304f98edcc548e16cf05678301410c6164d06628b2ca796f28b7059b4b2de5cfa0afd1901492de3b122ad09c5bc7f6c174928b78f2689ce2616f39a1105bc2db43aaa2660979bc2db43bfa164304a1857744a6e08110f4187bac2ad60906929bc2d642ab20ba504cc820ec10d6165a971bcfd1c6c6f164d0ab6498de174a083b04358591c165a08529e1bc59cc6d2634378639859cc10661e33067985f2c548d3fd785e2856243da216b093ebc5ecc10e60833069987f4c3b961ef315234d75e112208090fdc4e75e180208c10fa0833e243af0b6d057185b3412da097b0abd875ec16f617ab0435829ac3cd61f7b0b0385e1c140e15871dd187c1c512208e312ab8310c460e1fdd0f81822746aaf082304494955e16da0ae30eaa8fc4262af096d176887ec27caf345706004b95e17fe1fff1c8085f4c108e0917053b829ac18d625209a2bc5c842b0124578b668e99a70af17ab05b54a15e2f562056982bc5bec6491205786008755417560abb0f5d856042aaa0cc1045a48e5e4cf2368115484b65e175617ab06838e68448f1299785ff85ebc2ede1ebf04318248c7cd5269785ff87ffc792e091704da85f9a792f0bff043a856d4167d249785ff87ffc3ece08750fa74825e17fe1fff053f821d4102d271786a58ceec16952b1785ff87ffc3c422c1d184387a2c3b160b8b0419834cc2e6609b306258772c2e56087304f98a91c6d0e16e10b1a824d42bca09029c0bc7f4c1266083306998352c12963cb29bf3c34142c9d27e7853882f143fa616330419878cc2f6616730bb88762410a20cb098f3c3414160a0d369f73c7ad4614d2ee78fff8db9e160a1d669373c7ffc1a0a1f669573c21044e521fb29173c75b43fa60b33041985ccc19e6082b101a8b3cc3bd93f678b268a11a5ecf08010eb687f4c3b962fa905804cd9e2ca21e610b6489f225acf1e150ac04d59e16da1e430b2187674700d316785588859e50961ef29f33cd0a4108d2e67845988ff26ccf0c83055a4999e3e9a3a679fa3825b254cf3f470b26825b244cf1e211e33c96cc58cf0cf30f79820cc1a661fd306398819e10e63b729fd3c57a413d208291cc049e9e2f0e08470bd5829ac2b360c6b1b684b69e3c9a0a769ad3c2db4173a1d9d04294a69e2f7a333b10034869e16da15dd0b414ba9e2f3636d09b53c5e1c108e17ab05358566c3d0e0cfb0fb18c09c11c524a784718ca0c514f0823044e4c29e10020a7105e2878842ff22c1d184387a2c13161d8b05c5820cc14660d330b99831cc2ee6084b0439827cc728e17709313c79ac3e0d3a27862887ac2544f0ae30fbd833ec2f560a6b0fed8211c174a1d9304494c09e16da15e910e3827a25f8f0b6d050d8246c1a3617ab0f35855ac3ef6179b05c3857a413d21f6304718871e2c7a1e5d044e4bb1e16da0a1b068d85eac2ad61f7b05c3822742c4608e29a63c30cc12660a3306998232c12963bb29fa3c25ec3af60b7b13a3c5eac14d61e6b0fbd85e1c2b0e1f0711844d51e178a15f91ab94e51e3b1216b10f5887e4410a217f105f882c043c823f869523c2004178a1d6d13c6880d42db2348705804e11e2ba20b009423c218c12da31611dd14fe1e178a1d6d047487da43db20bc905b2826742fa93d8784f5877ac2fd617ab0535855ac3ef617870ac38221c46113687840082f143bca16350b208290411d21e250b584d21e19d21dc90ef64e21e2eca0a210fca4c21e7852252a9043c2e2c43e217330b10827cc11d13b078af287794480d33078f198792a460f0b6d057182d4c3fba1e829283c2004140216c912958e92419d13e0784008772c105608330b9987a2c16660b011e148779455760d369203cdaac3bd938078571875542f2608029003c2ffc2ffe27bb1bcd87dec11f60cfb057d85bec2f56086b0535879ac2ad609eb0acd87f6c180e0a470b7582f6c18f608470edd825ac15d239011cec8c3ec177e08750b3f4c3ee2ce20bff1fdd856d410ea16ff0fb888dec1801337b9b9d8300246f7297b0eb0829142e220ba50b608956252f71d550ffe891ec174a356b103d8300415c615811cc0827042b821dc506698b2aa48f70c010b38858244495307b8fe982c0240f737bb06004feee17fe17ff148d4deee1752158093ddcaeec6f353bbb919582db2577732bb06004ceee10660a330fe98262c6b7724251614894aa7377) (ReplayFast.packedGroup 6 0xc730439827cc53de0b00b2f0c5dc43b1216b0bcf0c20043bca0b010fe9820cc2c9a0cf30f458c6343f2a1faf0eb287814adc33f4f04df59b8610021d6d2e509f584f6c20cf3057987bcc13e608330519834cc2e661fd30ed987fcc10e60b8b23b087ad44cee1f9519148592412921d6527b0834643daa0918a7b0c2f14144a098505c29b8828ec31ff720d05ed8610021d6d0474833a4631a2cf30f2485b24d8c17d618400829c4178a1d6d0fd28219418ca08ef05cf87a7c172a1eb50f458262c3b1608330519834cc18e60c4b0425821cce4c2177104b0876242baa17f10f585c98614e20bc50ac485ac42e1208890b1a5b18610020bc50eb68338c83421eb513bb8f81c12fa157d0ebe82df42fc616e322d08350416021fd30b19820cc3c6615b30bd985fcc3d161ecb0b3987e543aca6da104b08bbbc59816da185e285ffcdd42171905c2878b28b4308010bca87a2c10661fd3062582c042c821e34a0d0c57bc127e0a3f1d475ba8610021d6d067187b741a820b0116b787f4c3bda083304be875f4127e1f8b0f5a87752b94308010538875b412020d010f488264413ae1d57055887ad42f6608730419834cc3b961ef30ec5823a459e617950f6e877b28e4309e50bca5ec862ce2096d0ab682eb452420a6b0504821143eb616db1dd182e94137217790f1c594863e9a3f4ea290c2f1415e61ef30519834cc3b661ff3043985c64144a09853710c55443d614e218400881bc4fde5f812340828042eca16210f3085b24172a0ce90f72833cc15e61ef30419828cc1a660c73060582a2c2f161eab0ad5822cc109609cb0515821cc108217912be085934d58157c185ff8cd9c3f220a512ae087b34121e1fef0fcf87efc14fe0a3f04d7822fc135a1e0513335570614e20bc50eb68338c12aa54410bb8820542b121edd046e82b742d621709044487c2418b223a90b1285e143aa60c12b560c3004178a1d6d0fff87554733e4e811d4782554a882081504d687b7411ba096d04bd875ec16f6177b0bd5829ac3cd6156b05d58776c15761ebb043d87dec2f0e1e1b0f83858ecd282098106878323c2ece09370aaa82c14116a31570bb087f84186217771be4833dad2830c0105b682b8c3ffe52410f328259410be155f0ef387adc116a170d05828768c10c61fe10bf08b66c1125524185ff8d0fc988217b7063b8ff7c14ed4c41841882c143f6154418538875b419c617ff05f28ebbc3bda0afd0ace82f542fe216930f1657e0610020bc50ee582f2c2f962d6f0419828cc3c660c41041085ecc19e617f3050587c2c2ce61df3047489e341a821e4105f482e542f2a1d65066a82b542e320a250b5889dfc9d023c7f1d4753a0617fe1fff048787e7c4a5d468185ff9a2043d9a090f0ff787e7c3f7e0a7f2140c28fcf903164d04d6825b412f60b7b0bd5879ac3ef617870f838ff7ad1031671057187ffcec02266f348082f049a026b0104fb8203c1a1e0c8f0bb382c142d9a7300b580c5934733e37feb980cb4bc2f56178714c882eb411260b2d1e97534063ffe09370f5b8759c3e2e15b70b2693802d2031d6d0fca85e5416ca1ded17b387b7410660cf304745380671fe2d40bb00c2ffc3ffe377f05e0878845ee61fd30b19820cc3c660cf30bf9877cc2c9a399f17ff85edc126e1eb7063b829dc3ace15b71d678fd1c12da156d05d682cb440b12fff93ff8dffe6bfe31fe93ffc7ffc47fd3bff92b485da4178637a891ffc343c191e3b2f0bb34d7fe3ffe085f0aaf8ecbc3bcd31ff9acf8e0fc79fe3d4104bd82dec2f561e6b05d582fac7fdd3cff85ff87ffc2fce2739059f4e3fe12f60b7b0bd5879ac17560beb1d204ddfe56fe3a8e93bfc5b343e9a1db695bfc20045fbe0cf30f79820cc1a661fd306398302c2e1608730580831042c9a0a711e3f889fc64ff1df10bb8489fe66f20bc49e3fc300414e20b6d05ff826b412da097b0abd875ec16f617ab0435829ac3cd60bab0f6d87aec10f60a070ac387c1c467e343f0ba482324191e168f049b877c42ee20b05125f833dc597f0c310431833e2497f0bc50f9482d1417a21d790f9185d8c4aae164306018320c649a1776919fc3004178a0b6d0fff859943cca09650ef387adc116a170d0f868b87c3fc21f23066887ca43c5e0d450ebc4d0fe1802359f0ac04e0fe17fe1fff0b3f89ce4182d3fdf94488c9225fbf080105e2875b419c6318d1679823a419d231b30ef685ca419921edd065485b7419ba0b950580855943aca0cd5056a87f4c186616330419828cc3c6615b30bd985fcc3b561df304d582fa42e320a250b1285f14170a17850aa88304c3d620c530ea9822b42c9a096d04bd855ec16f617ab0435879ac1756087b0bc382b6c17d6399f060087ffc7b3e279f0f408967a4f3f1fff134f8217c182e3ab90bdb4f67e2d2e0d0f134f4d67e3ffe259f9ae78559a733f0bff0fff827dc2dde0b1f04f389ce4156d269f860082db415c6221f178f82324191e0937050782c1411ee0893061182d4417712f1f85ff8f47c18ee0a770f5b876dc759e26669e8fc2ffc3ffe2e1f12908785c122e1fe70b73830144ccd2e1f860082db42cca09650537830c43e19221f8fff8e07c7fde1de71af087ada703f1fff0bb3824dc160a29909ff7c2ffc3ffe3a41131749fbe10021d6d0f4582e2c106617330fe98772c13e62f7318bb4a7be11d21e410b588fbbe2b1236ee9777c55447a8936ef8ec485dc24ddf0b850b8c4ebbe3ada16210f3085b24172a0ce905f2833cc15e61ded0419828cc15fa178b04598212c1456159d04aa8210412ea0bd496b7c20043b96082b041985ccc19e60b3317b982c042d920ce89337c20043ada1e210fca85e5416ca2f670419833cc11d21edd06a08901a40df0bff0fff89ddc17821e210b108bdcc3fa616330419878cc19e617f30ef98cabc3c9a17b7055b831dc14ee1d67049b87adc639d32af8fff8c2bc625e09f706878323c2ece3b2f049b4c2be3ffe16ef042f8557c3bce1eb71d97c2c14565f167114c889f047a5f21910ab64b4be1436)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ceac94def243d6a1e95064a85cfc84521fb30439828cc1a660b4b06959c8a417fe1e05060287cf43f5e46c90fb75c8a6ca42694904df588a6108e3056a114d70a4135a2a66ae14c200417fe77c90639829cc2ce608330519878cc12561f0b0b1987cf4180a1e050fb787ebc99925ec905805df26180a1e050fb7927243f5d7bc9840097624119e1e212a64830143c0a1f6f0fd791b24bd9249c90539859cc14661e330f85858cc99920b00a4e4c29c4ff121eb10b5882144fd9316d10bb857b2613920a51065c87ac4121666c993249fe228d9308010bd987ecc10660a330fe985c2c1a164cc905808272414a20cb8a664c27443e521578aa64cfd1cdf1271490fea99484137e1d6522a49bd24ff120c7304198352cd2916f498400829c43d6216b106289552416021fd30619858cc10660a330f1987a2c2d1616730aca85dc47fae0814aaa4c2744bae21f6ea2a4c7ecc14660b4b34a4c55d4105a2e36b8a4c20042e7e6a490bd9821cc10660d330fe98762c16021de528c4856543aca56e0b524c200488920b010ef295124ff120c73041987a2c2b2a1d652888551262d6209d120245112614e216330f19859ccff1216b1193f85b448093290f0fb75fe2614e23eef05e25be262eca51113bc4c59442eea0b4b051987ecce1e26b89853882f142ca21eb10bba8562470960d4aaec4c3414b2122d97133c89712ab1308010fe9831cc160259898538889fc3d6208510bb85462610020b011212877942b2a1d650bc6826faed130c9104f582fac2f561e6b0bc382dec720229ceb944c2794a5131dd105fa832b44fcd7c898b3885e34539e157b05bd821ac3cd6093b0bdd8281c3e0e09430696820244aae38590afa5fc2617d61e6b05bd834b42f1a156cab84c2f1415b2253aa384c2db415c616c33ff8856fa961317ff380487b5aa6131e61058058c2612860d070b838221c2f560a6b0ab582eac173617eb133c8f342b2130d070b83924262f560a6b05d587dec1736267918e85782617fe1fff0463821d410cd56098bff87ffc2b4e1ed70b878297c142e0d2f0eb7876a4198a0af90f6d8276c2f56086b0acd87eac8813267904f45e02618020b6d05a485d242dd170098600859c417221f573ff8c5e3419195ff185718755411260b2d0f2283424174a0b61133c8ae22d7e30bc50bff822cc3fe6084b04e582104757675f10bea537c62ffe313abaf8c59442f0a1e2cb2f8c7e4455ce70f0bcf8c2f142ffe1dcb1405820cc2f0a313ab0f8c2f143db24170bf78c298411215ef18644820cc3ae54ef18ef482962ede31651042055bc6178a1dcb0be5820cc3c6617b30b3987ac42b1221c0b178c7ac485e3165105805f3c616c20d08ae78c2b8c12da156d0ad68a502a9e31d550f1d85cec12f608550ab6834b42dc970f1925b82f12a1e30b6d054d8336c13721db90f2e828a29ee308010eb6831cc2ce608330f19833cc2c6617cb04748b3cca2e1637185488293445817d719feb85dc2bae309ad1fb35b5c63c0a0c050f975d5c610021d6d0bd9821cc10660d330fe98772c3de63176a8b8cf6843bd9617185268bf1282e3467129388235c3c1e17ef0bcf821fc2afe4e20a338c5c142f2e16f705778787c113e4e20a938c200414e21d6d220887f54c7620901068087a44132209d70aeb820dc156217b30439820cc1a661dcb0f798762c11d2318d16798565c3bda08a90f6e8765c172a1ff90eb2994842ead63b18400875b4f8621fa50432831942bda08ef05cf8597c3cbe175f0f0082bb4172a1e8b04c58562c3b160b8b0419828cc3c660d330b99831cc3ee615f3060585cac3d561ff304258322c10e609f30474833a4631a0caf28588306414320be905ea896cc105a6230a858c29c4178a0bff39989d8c412c216190bb885624b26216b10f0185c242da21f0927185ccc614e20bc5067185bf43c320c132c9885dc43b121eb106288567c3c0a6520ac98c29c4178a0ce30ac4823142d620d250b6885c242ca64e31842c856a2ec630a7105e285c6417aa0a2505c2820b42d6217710b68988c618de1ff9171b5f0c610020a710eb69da44eba2164904a482bdc2c1e16010b76833a419e60af30f79827cc10660a33069985ccc18e60a8b0ff9821cc17165dd10bb88ff5c102a179505ca8335415aa0b18aee8c2f1412c20b85048c5d74614e21d6d06719de44eda246d10f3085b2419d20af3051987fcc1632091904be87c149c4176d186718204c2f7e4e20a368c200414e20ce335a887c14143e09710eb889fbc4cde7f5105ca82d943aca0cd5056a921448a420833047487f4c18e61dcb0580832a441817f51a7a8823a459e65b90a7a8c33cc15e6083305198bd9c3fe60afd16105ad4610021d6d0671938843cfa097d0fb696544b72208e90679820cc3fa60c73308882c02b2a308012428820cc3fa60c7305809494410e60d330f798762c11d2318d05ca87ca43b5e1d6505b787fe4ca420abea928c200414e20bc5113f85dc412c20b850ec485c642d621ff30f20828cc15e608e8a428c56cc2f6617f30f4585e54172a0ad50eb293d842e3177918538875b419c60c8505be93882b7230801053882f143ada0ce30f6e835045ade0b010ef68ad043fa60c330b19825f416fa08330519878cc2f6617f30b45859cc102a3fd70bb8825844ddd76918eb68338c3ffe09ed0ef182f8c146e09ff068b9e844b12208330679833a4631a0cc90fd78781461ee3f470b269ec82b12308010fe9831cc160261113688823a4631a278d049487ca43f5e172f0fb787fe419061fe10662823642ab617ab0fed8301c1a0e356705d25b4463de609f3069985ccc10e60b8b1db982e543ede1d65060294446ca4209beb088c200414e20bc504a08350411d21ef30699821cc44fe65e0bd08c5d942d9233670674826fc19e61ef30419834cc3fa60c7304398edcc3ede0c053290510463ada0ce3337087bb413da1de305f1820dc13fe173f0f5a99f846452250719d487a2acfc30801053882f14f3c217950f458762c17160833069985ccc3fa6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16050eb787edc1a520d45062c8302c14160833051987ccc18660b010b6487d94184276f0a2fcc2db43aaa0b07297c85c1a93f30c010ac0974e417567d993bdc5fbe6adf20c00af7cc5ffcaef215af04a6933e2adf309eb2d7c85eac2c2a2bf0ad7cc2db43aaa15eb0ef594be610d60a6b049d822ec14aa0c5d0b72533e6180216713a9c856042c2a16550f9d822ec108a086b05358281c3bd6170705488250c10122557323c55de6180217ff049c82534ea7215810b0a859542e7608bb1be285eac14d6175b0f6d8581c2f0e1deb0b8382a4419223a4112988250c3c863025053085d842d822307047e8300cb0f20d2eb33cdc5a43ac20a90bd3cc2f1415920985055c529e615c608d30ba9824f2c4f317530449509e62ffe23490fdb571e65aca0bc4b63cc20043ada1ec90b648c982c8f3169b056d971643f71587985e285ffc2c7215af067c82b24130a1d6f044c834a41a8a3610bbdcc30042ce2158105d587eac18d6096b286c85eac10d60a6b0ab5827ac2dd608470b7d83244604a1f710408516e62ffe177f1cd0831243e0e08870f35855ac16f617eb31b857ae618020b6d057185ffc3ffe0969063e902e4163a177d0fbe82f5c2fda177f0f0b8e684189216a10b838221cd1d20a6b0ab5824e4173617eb12cd87ba4192216c12e9c502e62ce26f3906789ace2de7317ff0fff8343c177e0c17062485a84f3b230bab59cc5ffc3ffe49390f6b85c3c142e0b892ec4574e6e1b21e42b69cc595471520c00ba9cc2eac12d617ab0ab585cec1a0e16fb2dec524e618020b6d0fff968e4169217490bb3831242d421ee905cd829ac3bd61d7b31b8568e62ce208f1391c528e618ea17f4b91cc5e24c87256d905d5831ac2f560a6b04bd8211c149a5cf0b21cde764c0714439869882cc418a26ca8b41cc200414e2085105288ec02c0730a4d0ab6825b42b5a4599149085eac14d6173b0683833ecb7b3094317e28790a97b308010fe985c2c56920b00a1ecc59cc59a21decaeecc55b412da0b9326345d7663ae60c88aaecc2944160165d985b68a0a415c579d984bd875ec16f617ab0535879ac3ef608bb0f838250cc2e21e42a76cc2b344d7222b0ab6cc300411421580a36cc20cc3c6617b30b399272295b3174d1b905cb662d624d191c2358b6610021dcb0be5820accf5208330f1985ccc2ba217b30b3982ccc9a320b00a46cc2b442ee170d99fb48341aa1b30bab0635825ac2f560a6b0ab58341cc451775984bd82dec2f561e6b0f83947a2b6b309eb0bf585eac2ad6088728f458d6612160d0b0419828cc18e61fb331345d566180216710430831841121795985b68214c16c609fd38acc7e8c113951598fff82f9cc4b24e20bf2cc2f14170a7968b72cc2f143b9617cb04159316410661e330b99876242f661673059998c62c4b36769340c509665c926818be2cc78143f715c5985b68297414514c59853885f2ccf521e330f688d922f0b30c010eb08d10411214859be4085f9ae0b309691373541663ac20890b02cc29c43fa616330419878cc2f6616731feb9fe242ee21eb10b58821443ba26d70b9ccc7f4c4fce6399841985ecc7fad7d998bd58341abb3317b306a5927243aea55998b398cc1c14e945998bc3973c2f3337c8105ab5666673420d3f0f8385934135a7ce8b0ccc2ffc10ce1fd70b4782d7c2c9a6699204c82cfacd330a710f5a87794715617950f3887a2c10660c73304c50a6617fe17ff0fff87dfc10720a16ba4cc2ffc3ffe168f041c85d9af1330bff0fff8231c10720866b84cc7f846ccd5099933c8e902c1331df11a5050266135a33c8bf8cc2004178a094106a085ac43c4a7f891954823a2f6330bbb0bdd85eac10d617870abd95062c6330801268c8cb4416015d19933c89d22da331e2506745346614e270f13eb85546614e25e1938788ff5c2ee20c7305398d0dc10660a330679823ccf4315e198bd9821cc4fae0833069987dcc3de67a198ad487da2b4330b650eb28fbccdad20c75041993ea42f6608cb1968828cc14e67f88aa0cc2b8c2f1a156d04b6824b45f3168198eb682cf42e7a1deca80cc20043b9617cb0415820cc3c6617330bd9859cc16667f8931785efa62f5658e8adf4c25ec92121d7aa5f4c7ad4583a1eb518438fb9c3b16284b113f5b7a610021fd306398592c16027f89053a859443d6250a90eba5c7a63d560c12a8f4c7dec2f0e3248a0f4c2db415c609430f21877f42bfa1f03058191ba611263e67044e56ba63b9617cb0419878cc2f6616733fc496622f9d31e6b05bd825b2d9d308910f048b8dae9d308912a74c5d04c9d315810ad08e15c175558e9868395da2d1d30b6d057185df42e9e0baf050298c22fed335473f6457da67e8e3d870548859344581576986018790aced31d6d0f769b6a2f6d30bc5121287f4c4fce08330ac485ecc19614369851687fc2fad30a712eb4c31cc64fd6d698eb68592c3e961dcb0ef6831d49f51796984b0965a6178a1d890628999a2e2d30b6d0571827ac2fd617ab0ab5929a2dcd3080105388798412c23b00b334c28b43d621ff10fd9828cc2ae54a698fbd85e1c110e2428b134dfe243d6142698b648798412315c6995408331417494c698fa989182e8d31e5105588c5e411714469866294ea2f0d31dfd0449561a62c967ba90f25521a61a960b4b0419828cc18e61fb339d457ea6106a0c3504ea53ea63ada0b5d0bae87fd2cf531dcb0be59eea610661e330bd9859cce7537f890b5854ea6174a1fdb15409f6a62f560bab1fbc5b6a63ada0ce305ff85ffc3ffe09ed06a182d0c2e861f4304618778c17c60c670b33828dc131e089f046f855fc13fe08ed0676857fc11fe0d170be983124107208753994902a43fbd6ca98400829c42ba21ed10bb8831cc2ce608330f1985ecc2c6662f0a854c7ecc14660b4aa054c2934b6520c011cdd8a73c12f61d7b0bd5829ac17562368ad94c8e647ef16b29861085f0416017329aa94859dc160a7d28a194c328466917d298b668b65c7e8e26b9129088ac2aa530bc52c9485fe4bb12) (ReplayFast.packedGroup 6 0x1671369a8bd3cd0321dcb0be5820ac10661e330b9985ecc2ce60b333fc48edcc3d627e9536b88f61cfd0a17413674582d62c9a71352d9a5fcd614e21fd30b19820cc3c6617b30b399fe24744e1770ad9adb4d42b9e5a951fa3916642f560c070f43974d64aae08e2b69adc5a4f4694d35840082f142b126934b29ac200414e27f890bb89a4d63d62227f21785c4d6178a0b6d057187b642db215cf0497877f42bfa08830b8191ba28c6b72d904005e8d6cf8a0c00ad1ac2f14ccf2618520549b3543c4217c1248a82b7c2b9e1fd30619858cc3db208330519878cc2f6609730bf98282c2ce61df304d59fe2487aa164d0538877c48d2a17710b6f95c54180a1e050b3785abc2da226eaa1eac2f143d1a1f3128ea95c54180a1e050b3785abc15920985068c82fa415c27284a8eac29c4178a0ce3373485dc4170a1719044c87fc417d26c790416858b41732155d0ab68304c12f60c530bd58581c3d056cd5a1ca87a34f1aa15cf0ac691a54179d78d585e287b64a6aa0bc50ef895c54180a1e050b3785abc159209852c4a91a542dbe1e51364a96d5614e27f890bb885b44116153558ac695c54180a1e053fca9a0649ca94d55853882f141592098518c68b9f419e60af311738d0dc10660a330bb8857cc3fe609611d5d5395610020a7105e2877c480aa0ac904c28c6345cfa0cf3057988b9c686e0833051985dc42be61ff31d5d829843cc20a9105809fc2415a21f6104b78c94c187d4055a34a87abaff2b1dcb0419833cc2fe6479518d98c634dae147958b9e91a5412de1eaf0564971e416d21e611bd450e56dd2a2f4f340c8772c2f96082b0419878cc2e6617b30b3982cccff123b730f589fa54dae25f68bf4ac2004b5d255d8b74ac2f142b9e1ed90b2696a54ae294695be449fc2415215a9585e2830143c0a166f0b5798a56159209852c4a92724d92b0c730f39820cc1a660cf30bf982fccde2958958bd987ecc10e608330519834cc2be61ff30f799bc561a320b69069482fa2ae2b3d871fa38cb028e2b0a713f2c92364a0316b1585ff85ffc3ffe0b7f0bbf87dfc11fe09a70ad385b5c3dae0b0f040f8317c3b7e0a1705c49c452922b6b2904005c4562ce20bc50bff87dc43be252150b7c998543f6e17f93c22598562ffe093121948753ced0a38b12a0a8b1e2a42b17ff237287edc86521d4f340a9e054160a38b0aa0acf61c5b2e2531213c5e056160a0b4d163c5a0562ce20bc50bff82f041242252105508a63417561fab0635859aca1b215df0bd5821ac14d61e6b04f582a6c19b60c07068385bac108e08db04a18790c970a3025047e87f3c4aae5c59040887b6411220a610b0482024930a15af2e3c8ae9484b217f2a372c5ffc12625c453fa282c54f08a0bc50bff825a484ca66790fe787b64c30a0bc50bff878fc3d6a62650f4685634197e4e650ad782b24130a08010600955941a0e08871e2285eac2ad66819054a82eac2fd61dcb041585604152208330b998310414c252c4aab2c200412862de5047e927e4d0320c410ee5820ac106617330bf982ccca6120898a732c2114a70a09230fa887814130e15870435829ac2e0e647904a158996f0ca6f24a132c30042ffe67253792821148b4a1e3f0f5a95f14f0cb08010bff87f3c5e9e6819059e8772c2f96082b0419878cc2e661e050bd9859cc16667f891db98c6543d621d6f280c9b1e416021f810431832fc3cc2084d3cf88cb24774545a58600859c416da0ae30eaa96d64e94a0d07058385eac10d60abb0f5d87dec2f0e16470aaa9fa142e820cc10448832d43c121f0305818224c113a09fd06918214ae94b094320f4947a42f560a9b066d8301c4aae1e050600859c4fd0a5c590ba08d75ade4b17ff0ad78e6cc6d1a6818b392c29c4178a17ff0f4685634197e4fc52dac94364e44a09430f21907a4a3d20c830fe785eac1a5e1ed9060387a1c4aae53850eb1856bc3e4608630564875bc1a520d4505b4833cc10660c730b8585dc42da21d78b912c20042ffe170705358561cf0b253850fe7856bc15923c45340c82a543b96082b041985ccc3e660b333f428310416021e613e6253f1618025bc52be2dc5a4cf8b1d613a7451f163ef6178725c256f162ffe1fcf0400830042ffe7e85062085d0419821f413a6285eac10f61e7b0fbd8581c2f0e5cc50b838221c14d6156b0ac385fac11220a6129c2856bc159236a5340c82a543b96082b041985ccca58b1f33059982c04f98b0a5104205731615c61e43181290412e98b167104f5878ec17760c0706838224470b209430f04820244aae5e84bfa2c59c4178a17ff0aef961143a9e628505908fde417561fab0635859ac12d650d90bd5821ac14d61e6b0ab5827ac15360cdb06038341c3d0e1e0704238236c2df609430f2192e14604a08fd12ab971643f9e3cab118387b6411220a610b0482024930a15af2e3c946145a895c458bff82f04c88a15df2c2298a12c88b17ff0f109e116bb121d4eac22c5ffcbd7215dea422cfb9cd0321dcb05e585f2c105667a90419828cc3c6617330bd982ecc2ce60b331db985f42970b094332ec8790aa70b1e0504918238a870b0ae305468758c3ea6376aa6c2c7aac135608330f19833cc2c6617cb34c2da064548d49858bdc94a143f7151858f468758ac30b5b59286c8e902fd0b64e9060057a162ffe6a84b742c8c1c4aae1d62bb42c2f142ffe16f90bfc87edc5b2e2520b542c7a342b1a2eb8b942cbf24178952858ffc878e2c50b0bc50bff902a4134e16d705878317c3a9e66790fe787b6418025ef933828250c1a0e17070bd5829ac175608bb0ac085854129a1654b382c59c415c608fd0fb8927e418821615370287e34ea7216550b9d822ec2f560a6b043d879ec2c0e1deb0b8383244748225310f2185784820b2307054687d4c3f596e05840085ffc197e7ef905488324414c217610af0834bc8bf21e43060193fe42b5e0ac904a6971e4ea7237c517e28a0442fe6080b0fdb820cc3c661e510fe9832cc16021f650610821029ff3080105e285ffc3ff2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161704639c6742df217f90eb3821242d9a3f47122b89ae4e5da156cb8cec7ffcee3a08e7390685e242c9a4e9cb74ec79343acd4e9d8fff89ae42ada096d3c8e8759cc53a749d05f385634a53b6a0d0ff358a76e93a1fff05f38788490b21fff3f8e5d27616da15ad22cc8a4842f560a6b0683833ec128615fd044e82854a9e17f1d8f5a917348a396f1d8fd887d042b01771d85e2820643db24bed04c482894b23a1e8d135c9f472a63b0b6d0eaa8317415c97d1d8fff91eb42ada096d3c8e8759cb3da451d9b9087f9af23b0b052576564763ffe164d23d6855b4105a7c1d05f3945643b9617cb0fe5820cc3c660d3306a5859cc12967f890eb382c14843a3f4f0ff3508763aca476cbe0ec7ffcd7da1d673fc4831cc2ce608330f1985ecc19e6090b0b19924546e421fe7213687ffc3c0a0c05057385b9c15921e5105b485ce418f20ab0b5f6d46b4ef594bed8fff926b43fce164d0bc487ffc4d72786d367691eb42ada096d21368db9cb3db0b6d0fff875542b1a0be722cc85eac2e760c07068387a1c165a094312ab8200c18ba1d6306868215295db16713976c56b452420a09053587ec4161a3ba2b676c7ffca6da1d673c7682c148f5a22b0bc76c7ffca35a0be728ac875943b961fcb0419834cc8f5a0b0506a58252c2ada082d23b6c77d414ea157522cc87b0c2f563f82a9b6d32b4a8da47ad0b38875b43ffe1d550ab6825b484da0ca50ad691664524217ab053582a6c19b60c07068382cb414121f5b04a18955c10065c5924c28327415ce1ded05648c6343eba0b68a136d16642f560c07068387a1cba6a0942aa36c5f2ccf521e33327a5e1b61782406d2bd687ffc17ce51591e308bdca80db1fff23d6980e417ce158d15175deb6160a4ed8abd6d80e4ea7241aca3d6ddd64c3e97bad8f83879ac16f64ad8a5d6c20043b9617cb0415820cc3c661733067985fcc3be60b3305b4834a43e520be9213482c02935b1f4d0bc49a832a35b239915cc586b66e4241ad8ebd829ac11766d38b756c59c4189246cd047897d32cd5b0bc50671823143e8a0c1305f485bf41a3152ad84b0858b43fe142ad85e282d1412f15cad85e282e143fe14cad867987bcc10660d330fe9831cc10e668ad8f5883144ca6970ad8416855b2a15b0cf30674582b610021d6d0fe98772ca2e16f2d85e28c634159209850679897d415e57b2d8b989fa52b65b0bc5067185f143b0a0c8905568304a865b17ab043d5f4b6945a7b192a0c85e1c3f0e17ab0435878ec1a0e0b3b063d8e164765209f525848588c2cc62982af16c2f143db2318d0564826144751662d85e29fe24b6aa158521b45a8b613920840a516c2db43eae7b192a0c85e1c3f0e08470bd5821ac14d60d07063d833ec1286502d044e8217419ca09f4a816c28542f464b08a016c2f143c421eb53766917343eae6dcd05cb9f734cf526819160e8c29c610e15890ec58a12c2d617dcd8b688274490896dcd86028218c7e8e3ba316fe950628b9b1d6530e682cf42e7a681913b987794a03161cd960e8c29c3f2a2f4b269a5bb36c5b2768d04f29a0642f2966cd8ff4826628d9b755904f5857ac3bd617eb2dac9c5a42f56086b0535855ac3ef616070bc38281c2b0e088704a18790c4aae302511839fd32a19b0ae30ab68d88412d97f4d8b268758abe9b0bc52054915343d1a7d4d0bfc93434f41a158d21a698d34f9ea6a0d05f758d36d41a0abea1a6da8342ead7d4db6a689ce42e2d6d4d85e289ce4929a16f904fc9b9328a9b564d3b2698534516e494d865b821dc176e7cf4b0a6c2f142df209f93e949b936721e08b6a726c78241121764d945b85c5aac9b0801053882f143ada09310bfc934343c427c81382687a44132209d70eab82ac43d6a17b30439820cc1a661dcb0ec59a0647fd9704d8eb68338ce51a097d0ebe85f8c3fc6093f0f5a9ce34871a164d3dc6c55b47d4209432c3a8790ae71b6d35041795634871b0b7b0f3587c1c12861e430b26956d2ab1b4e8d055f87594fcb2718d04ea820b46c6d718d8fc58212c10660a330fe9831cc3f666534a746c7d346e41768d8f458762c10660d330fe9831cc10e67f89231a5ca3614e20ce3228687c14110a0c8504f1857bc3d6a448d369a999e2891b080105e287b3cc3e21ed9340c82cf42e7a1dcb0415820cc2e6617f30485822ac166642690580877944ee61d6505f785f0c3e9a6d0d0457878147e9d6d0d856487ce29a1b1eef04ab87b7c3bbe7cf4a286c29c419c67cf504e6857343b9a0bcd0ab882dc43dc615e33b068a2dc176d760dae0687a34f41a40a90f6f5e8362b1a08bf3506df204c3ea3720b906c25ec16f617ab0f3587c1c8f895c0d85ff87ffcd7ea0819333c9efd47ef21edf3e40828fc3d6a2b17340c85cf43b9608330f5987e2c16561efd04ea877542eca1560bdfac2eacfb326f74b5fac2f142f9e1ed9205487b7ceda268190b9e8772c105608330b998242c1a9608ab059985934e5ea08bf0be193bd2c3eb0b7b0f3587c1c128655b50f2153bd6100237211fa7883a43c0a0c4104d782c0414a27a78b97ac75942aea1d750f2887f0af9eb70f5068387c1c2f561e6b05bd923d2c9eb1673238a513d615c6156d04b682eb4528148f58b2691662e1eb09430f21823f4180628b7343a9edd2deeb0c6b04b5829ac2ad608470b7d92e12f6eb0c0105e29a9d4b6b250d930c2947a4190641e92b5a8fde42f561737059b87a34136e0a9b066d8301c2db24e2112ab9a0643b9608330bf99d3a42ce20a61040485824b8f25c593e2c87cdad4eb164d223a96ca4da6a59b50600859c42ada1e0922cc85eac13d674e8b23ac7794a6114475b33c966d4b0eb5dd905715a1d6b46a0bc1205499ad43d1a56b523da5fed63b9617cb0419878cc2f6616733fc4822c28f6b6d352cda830042ce20ae30ab6825b417261f53044985e1c2f5609eb0f049d3a2ab6b097b2cda85eac8f8979b58404857d2b36b097b0abd875ec2f56086b053587dec2c0e178705038561c604a6e84ab5addd645a8166b5b05a9f2041802) (ReplayFast.packedGroup 6 0x4f63a14087ad4562d57638b2696d8acec71fd331cc9fcd2f6c70a45189556d8eaac60b6d05719910c88c60cc30b6187fb43e7e1eb52b3191734ccc555638600859c473420d070f838221c2f561e6b0ab582eac16f617eb0ac0855b47d42174127265598e2b1a66638adf8dc84f4c71d550abd821ac127617bb06969898e15ca0af4a131c20043d6a4be91b295b18e734216bf0f83879ac16f63720a231dd8f4f0c728912c31c7dec19f648638bd5829ac12f608472e785018e17fe15ff0eff85f5c1a3e1d5f053f82bfc2dfe164d2f61834f4c846158d0f5f8dc8412f6157b0ebd82dec2f56086b0535879ac1756175b0f6d85c6c15b608070ac382facbd463cd33d9157a8e180215810ef891a8cde4621673a5151a8e16da0bff0bb78301410c6163114cb85d8c12720b9d0b1c859f42fba0cf8ba51c2ffc10f21e393791833cc10660c732daa85e4414a217af0f028248c108a1db8b791c2ffc4b6631b30597828bc2bc25058bd91c200416021fd30b19824cc166608330f19834cc2e6617b306798242c2ce61e0b04159a48c3be26622b491c2f1417fe176f051c9a88c180a086306748a65c2ec60c250f6187ce2cc470bff18d996d54a97a0a2eb511c75b416da0bff0bb78301410c629970bb185724173a1ded0aae859f2c847080105ff9c00c97860b01301182cfca0471eb5160e5808e17fe09ad24fe825b43fc2097b05bd82cbc2f561e6b117382eac17d661fca5e1c5d94178a0bff22019910c167e1eb51f738e21cc39a2c1d0ac487a2c3b1608330699831cc10e61eb11db982944dae22996af61c200417fe54832cc192b0cd03267a93fbe87904a0321ebea561d030ca00608330bd987a2cc9867003040082c042c661e3332c15930e10021d6d0bb285e043b920b950f5887b7487b27f88a061c20043ada0bff31c1828042eca7a433b468cfc4172a0b3f0f6e9190cfa865e192a8c8cc049a317d4385e282ffc3ba20d29059787f8493fa08ad28a1820cc2f660cf3368c85ac2a2870a7105e287ffc13660c730eb987b84ff12177105a2832228c87166132f85e90e17fe44033bc19210c10660c73322182cfc3d6a38870ec599cf41a6620670bb75910e180209ad04b6927f4a9d238fea421c2f1417fe0cf30f45833a4645216d90f5a9e7f4165d77838eb687f4c18660833051987a2c2d160b95191487b7474a56383b8018200416021fd30b19820cc3c6617b332c1c59ccff126c030b585660e17fe158d0f5f8dc8412f6157b0ebd82dec2f56086b0535879ac1756087b0fbd877ec2f0e171b0ac382facce7a53850bb785ebc99067b3d25de5320e139215c91bd45520e10020bff20fe9940c2b1a1ebf1b90825ec2af61d7b0bd5821ac14d60bab0b8d8561cce7a53850bb785ebc159209c905178f34c160254bd0fe9858cc10661e330bd9859cc3be25b54b281c2ffca00608330bd9833cccc0668190be5820acfefa1e330b9987afc2ce60b332b01dfe24d1596603840082f1411d21e250b5887ac42f0270030580858cc3c6616733601c2ffcc13274038b6885dbcc807673d2201c7a1c2b0e58038bd59a00e14d61d7b22cc5c00e18826198a801c200417fe1fd306398772cff12681929fe87afc6e421d7b05358561ca70a17af04e49e9f2a7fb0bff0eb29b3f4d15a2a47043982cbc1a661d8b0fca87ad4f3fb0b3f0ff0826b493fb096d04bd8a15c71fd61fdbc2c828ba83fb0bff377e9d3f43d7d6efd85e285634d9fa0b690fb487894d0321dcb0be5820ac10661e330b9985ecc2ce60b3334565b3f619e666c926565d3f617fe7d7d3fbe9a0643ed20cf30f79820cc1a661fd30639821ccd6f97f7d85ff8772c2f96082b0419878cc2e6617b30b3982cccd6fb37211db9875ec2ede0a6b0ac399cf2fafb0bff1b90875ec14d6158729c299cf42f5e176f38be9c1f4152a6a7cb8bec200414a24e7d0fb4833cc10661fd33d3e539f610026819041585ccc16667a7d8580969f6188220e8b53ec200414e2707d340c8772c2f96082b3fda820cc3c66173304e885b443e661673059982c0463521770b83ec200414e21f69067987bcc10660d330fe9831cc10e67f892daa822c43ce209d114d452ef617fe09290454834a4165e65bd3cde82cfc71fe09ad0ff08815acb7b0b650bb28dea2f37b0c010eb682db417fe48bd1e208b2dc3dca0a2f2a5e98af410661dcb0ef6832742b02089d0af085e8ced12093d0fa090e12c57b0bc50bd9833cc12160ce90f1283094b17954bd8bc8834b4148a78bd8eb083422b17b08b1063c85ce2917b0c010b9e9a0646f521dcb0528820cc2b021f330af09fbc41081673d86028218c3ec57b3d840083004178a1e8b04c58762c171608330519834cc2e661fd306398582c3b960d0b0439827ccff126819067487da4184a5e3d05288f872bc7b17390458831e41471763d8400875b43ffe51dd36ae859241a921ec70ae38225c152e0af70b0782d9c189240a905fb920f4c07a1e8d3fee85634d41a0c0ea41ec2f142ff228b70f1b580f62c9a5fdd3feec9ce43c6d5fdd8b3882f1412621e2123d6855b46e420c0f22cc85eac15360cdb06038341c12861e432c3a8242414126d350ebb8955cb8b27c590fbb87944130a63590b9c5477610021d6d0fff87e9410ca0c650b138249c18ae1657047782e7c2bce0c49205482a7ce6ba6cdd0b2691eb4e15a64dcb66ec2f142df217f93e9485adac9bb0a712eae87884f9021e9f0f5a856543d16098b0ec5820cc14660d3306398312c109608733fc49c9842baa1eb105f885dc2e6bb1e8d23d6975742b1a37210acf575764e7216b6b6aec200414e21fff352e87684174217a10fa38331c189240a90593859348f5a156d04b6820b4115a37213e408b1a4f7d24598bd2ec7ad413ca1594b52ec75b419c61fff3dce82d0c3e861667041b828dc1a2e0c49205487f7c2c9a479d382e85634d41a09beb82ed9da4f90261f50b9f855b43d6a082d138b99e746e4209beb3cec75942ae9479d939c859daf73b167105e287ffcdd5a09670ab387b9c102e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dff041f820e4e495782b86008cdec10220ac1067c5c0ae17fe164d38e582ffcf79641cb0bef93f2ef99616a53ba555f2e16da173b0f439ab2af7970bff31e585f7c17be08391cdd8a242c7970bff2ce585bfcab955dcb85e287d143da20ae106445572eb0c665cb85b685af4177a089cace5c20e4737645b92b255c72e2dfe0bdf041c916e28397083936a55fb2e17fe654b069e9c32c2d4a08390eff85bfc2fbe0a4d3e655ab2e2caa1e55047187d8c2cba0a3d044e5f32ed6963f7920d6825b42ada15ad14909100c14d61f63045d834342ca970cb85ff9cd2c3bfe16ff0bef83334ee956f4b84f5825ec6581774b86009ad2c7ef215810b0a8ada4539d6b4b85d59218c18d5734b85b682b8cda960cc305619a92c107d6d4bbb1e82f7c8b72514b1fbc5952ee096083926259992ca2963f7922dc9d92aa2970bab04b585eac2ad60d070b7d8e684ac95764ba4259592e5482763cb325c2db415c60cc305619a92ef8960b213925c7ef4199a1d6315c88561af8970c010fde833346c054c4b841f82f7ce9c5544bbb1e8a9042df6156b04b58fde490970a4d1cdd5c12e17fe15ff0eff85f5c1a3e1d5f053f82bfc2dfe17df05b682ffc199a518b0b5e82ef4113a1f7b0b7d85eac2ad6097b04b592b647ef21ebf1cdd9b3f419b209d929a9823a416520b2ea8c5c2004178a0bff361998b64f2e6560b0f68877442ede0c052e8587afcd9fa6763221c9a42c548e5353058082cbc3eca0cc53f79855b4105a430b0bd79822c3d620a250f128f83cd7e5608b8eb68338c2f661fb30419828cc18e61f7305a5832ac694215a9047a859842eda1fc30f49965a286173ff504e495462ba170b6d0571986cc11c61f6306118588c17461fa323745a42e10020bc5367e99d8c11d21f69058087894184a0b812cb49b2a2ac17080105e282ffcb0d248f30bd987ecc10e627d70419828cc1a660b2f0fe9831cc3ee6160b0b8587d2c3d560d0b051587bcc13b20b013f79825b4115a4bf336b991dcc11d217af0bb79b5c43db20cc535f9d84cc145d4bf385e2875b4a3e61ded0ad48772419d20c252cf9829442e720ab9053c82f0c947159f385ff85ebc18721e053d79547ce3ada16dd0f6e82032fde70c0104bd82dec2f561e6b05d582fac7ef23880bd79c29c43ada0ce305ff822a43bda08e50ee49190c2ee242ad0f9182a8c3ec60c1330d9833f43d7e09c30ace523ce10020bc50b5882ac47fae1e250ec49fe2461020c730bc0820cca159477385e285ecc10e6083306998582c2e161ef3061c823a43f8a1678b6b9c2004e7320b0104e48294462ce1f68bcb9c200417fe0a010ae8961a4bd661ebf063a986cca70a17af39cc9a9cc165e09d923d994ecce4e6176eb539c9f5c686e73a8b939c75b4f0e616a30ef6857243ed20cf30f79820cc1a660c73043992722f0e70bc537d985ecc10e60833069985c2c3de61d790fe2823a2df677f1924e487fd414e60a33046551ece16da0c0506628238c3ec6162324d954ece3ada0b6d05ff82ca43e520ca9059785dbc3bda0c0506628327411c61f6324d9c2e8c3f462a27044e586ce2b0e0a6b0ebd92b62bd670bc505ff9b3f44f1a0b2f04ec952cc2d620ab10f129fe243ca208e927b885ebc3e520a2f0f0287e1488d2176eaa59c2ffc2f661fb30419828cc2c16170b0fa5878ac3d560d0b219987ca4c15a176f051c8b3cc180a0cc50517904cc3d0a1f850bd7879442b921738a199c2f1417fe08e90fb487b643f8a0c250517948cc2ede0a39060283314dc6617af3099c7e1482670ba52e349f6a43fb56e338eb68338ce8d215c90ee1877b418261fe50451820342aa609dca919c75b42cf21d79061c85a8c61d16c3385e2875b419c60bff32a987afcd9fa65d3320185dbc13a21f292c3499ea490d208e90fb4829d43c4a1fc50b5885ecc1066160b0b8587aac3af21679061c82ce43ca215c905ba877b4185a0ca306095974e10020c013d6985ecc10661fd3058087d94dbd2082d0ab6825ec3af617ab053582eac11763f7912545eb4e10020bc5067191d4c18e60a730b39820cc14661e3306a5822ac176616330f2582c049a6a0a750fb2859442eea1eb10558875d43c4a17d10b49833a411d24c830ee487f0a8ea70bff3fc49a2b42d6274033f9a5cd4ece7a176ea9a9c2ffc19b21dd904ec833a411d20a2f059785ca4d8f165539b90825ec2f560bab1fbc986b292a7080105ff82c543c424c93066c85a943bb209d9041c857fc3bfe17d705478347c3abe0a7f057f85bfc145e0b2f33c99fe4c4fae22e711338d0dcff1268ad0f5887afc2f1a60992201889fc16020a5114cb5fe4e17fe0d3d340c85934a8da7f7d0f5f59e4e15c60bff0f46856343d7e372104bd875ec2f560a6b0bc38561c8b260d3d0fb18238c3b46376aa2c9c8b9c686e5a7d0400829c4178a0b0116b785d943cc216c91523833cc15e6083305198582c2e1608b3042085cc43f220a510bb88a65c18721f450694859e299270bff3c4987c3c151e1e8f3a715e24e80c670930f2f87d7ce9c57093a0498350c13fe74e2a049d5c4c3cfa1eff3a715bc4e109609cb0f1682752ae275b130aeb830dce9c57b138f5a91c82b6270b6d057190b8c1a7a68190ee585f2c105608330f1985ccc2f661e8b0b3982cccfc261e8d0ac69578cdd5a0cc30b6187fb4ccc57e138400829c4178a0b6d05719004c16021765387894b8c3ae20b710ac4934d4cf523b730f5897b8c19a27b2d36b887ad42b2a1ee52af19bab419860ac305b191c24865a1e86a009c200414e20bc5113f94b8c12e215710ec48d51cb31267a9345687ac4dae209410bc897b8c3d6a15950ab29178cec7a55e38b5f87d34d8c545e385b682b8c19860ac30b61856fc3e9a1f6304fa8d984130d5ee385b682b8cb3326ead066185b0c3fda15bf0f9f87d34135a7a6304b654b8e5b423141375650b8ef1c6161f0f8f9d38ad9c70bc50f6c89fbae9c7164d22315538e16f61e6b05f594162f1c70a71067195d8c2b9a0bcd0fdf825fc16e215e327b187a3488c5) (ReplayFast.packedGroup 6 0x1d6d05b682ffcd70e155d0eee90e1c19b21dd904ec828bc165e6ce318c682b24130a22e7067982bcc10660a330ee587fcc3bda0afd05b282264c8ea1d94b5c3c2db4113a167d0fbd85eac3ff54387aec39f61e2f564486aec3c200418020bc505b682b8c17fe0c1b043d87dec2f0e0b47044e8224c1a5a155d05ee857742cda0a8d056982dec138a16c50f3582cbc2ede1e3105f585b641a520c410fa082b0465d20b010b888294414c230a8a243c25ecf10f0d2d0b365621ee6760d2d2b835221e18e60a730419828cc19e61f0b047487da43f8a0d390b3c55c1e18020b6d057187554b9f61e8704c38561c2f56086b0535875ac1336175b0f6d87dec2f0e171b049d85eec140e16470ebd859b4115a15ad04498324c18461e450429877c411fa58073bed87c942d4a1dd904ec834443c221ffd068482fb418ba1f51057a858e42b02160d0f06828346be15807860082ffc1222531d06849fa1415ea17910fa8831043e8208c10b0685ebc2c7243fb0bb79f7ecd03267ab3fda85b44bed543fb8602833e2fbf70b6d22fd82b2495f62c0f0aae82ff4113945fb853882f142ffe7b3d383e996f4c57a1d950419831cc3ae67f890bb896d54168a16d10fd98322414660c35378952bee3ada15c904e4877b4610216d13fda573ee17fe5385339e85ebc2ede763b3b9d85a942e4a0ca53cdd859c416da0ae30fb8877c4b536625b3e2d85844b2f6166306118588c112615ad0b36825ec2af617ab0435821ec3ef60b470b8d8227415a60d09041e833d42e19597b85718758c2f461da30449969ec16da0bff04bd855ec2f56086b0fbd85c6c2c8e687b044e569ee16da0bff0b3685834ab7617ab0fcd8556c3ef61607044e82a0c9f761fbb053587c6c3c8e687b86848214c2f2208fd05fe828bc5cfa5fbb8564834a4e0f94fbb860082db417fe1ef5057a85e4418ba7e85042982304128e08d90f3582cbc3fd2095b069482664fe7555bb8f1d82eec148e693abcddc300417fe17870fc38311c2f56086b0f3582c6c14b61e3b05dd825ec3ab60c7b0f038316c2cda77db0ad68584412220d090bc89fa1419821f4104609bcec3ac617a30b0682a0c15ea08d9298e82cbc3fd2312b06949fcee145e0ac9383e5bcee2cc60cf506465dcee16da0ae30fb18238c2f461da306118588c8dd1733b85d5831ac2f560a6b0f1d82eec12f61e8705238211c8a75653b8ac6917328a770d2d349d5e4ee11260c2304715a4ee15c6166d0ad68224c18461e4504298758ca63a160d057a5d8ee10020a7105ff85cf4d0321dcb05e585f2c105608330519878cc2e6617b30b59859cc16663b730ac6822543d7e53850bd7920eebed61e710b6896d5414a237a905808238416814fdb84c69bb32efb70b6d0571877d4ebb60bab0635825ac2f560a6b0ab582eec12f61e8705238211c2df6589abaedc200414e2167105e28338c17fe756b2af5877c4b536625b0b9e82cf4d03208950ee582f2c2f961fcb0415820cc14661e33069985ccc2f660b730f858292c2d56167304d58782c16667f890bb89956c2ede5b5505a285b442f226d5b0f518254c19121761047085c4416021609052885ebc3c0a5385049187a1c130e17ab043585d6c15b6239ab6adc25e43af20c392aadc29446f51655b867182b8c17fe0c05339e87a1c2b0e17ab053585e1c18761d7b0b36822b42b5a089306498791418260ba5066282cbc15c21603069a5896ef8b6771b0b885f16e1802167105e282db415c60bff0eaa829842c121d61040485604145e0c410f6c9d5c4d9c62d6f3ccd85dbc180a673d0f438261c2b0e17ab0435829ac2f0e17bb05038591c18760ba50b628224c184608530afa831743ff9799b8400875b463660cf30579820cc14661fd30639857cc16025b550bb285e043b2a6bf10af28d092b5370b6d0571827ac2bd61deb05f585eac10d60a6b0f3587dec2f0e17bb0b238561c16f6589b8b36856b411260c230f228214c3ac617a30b068227418ba0af4bb8dc2b8c17fe1761200d859b4115a15ad270d85dbc180a673d043187a1c130e15870bd5821ac14d60aeb0bad87b6c2f0e171b061d8224c3c8a0d0905d287d44198a16393c155386ef836761b853882f14186616330519878cc16e616733fc485dc4168a16d106445f06e18020a7105e282ffc2b0215e10597896cc1a8a343706799fe242ee208330b689d7628037080105e282ffc3af60a6b0ac399cf4a70a176f0bd78dda4188215e1059785b644fae0d2906a28b4a4686e662b05805d7ae596e0a2eaaf5c300417fe0b090ed6859b412f61d7b05bd85eac14d61e6b064d8561c17d6673d29c285dbc2f5e5f6b17058200414e20a612875833cc15e61ef30419828cc1a661fd30639822cc10e67f890bb882144116223fd04e882c02a1d70bff12d982cbc3d8a3fa2afb5c200414e26819054a8772c2f96082b0419878cc2e661f330b3982ccc2ee208513fda827441602166135165d5aefe5617ab0bc382b8c17fe1df121358224c2b5a1da30b36875ec16f60a6b0f358561c17d6673d0fb185dbc194a7dcd2f5599ea42e2268190eb08983a84d70bff06498308c3c8a5eab33d59a0644c1e4be9160e875844a5617110f458762c3bd608330699829ac18e608730ac38edcce6a567ab840082ffc3b9617cb041599ea410661e330b999f7342b6617b30b3982ccc2ede7f89339e87ac4130e7e950aa887e043b02086b26f88591c11fa0852af55c2ffc142274ab340c8772c2f9667a90419878ccfb9a17b30b3985dbcff12673d0f588261c2f22086b19cd5d2ae18020bff25f48b0744a5636ab05c5856042e6615e104f98a91c165d7f2b85ff87a1cce7a53850bb785ebcfb9a67a9340c92fa484c62c1d129582724f679632b85e982db415c60bff24a9918aca4561e8d38958330c15861dff041f820e4d495712b85ff978ac2fbe0bdf041c9d38abc570bff2b1585bfc3f7a41caab15d572c9f95662b852896d528c570bff0f8782a3c3d1e0bf7041c9512aa4570b6d057182ffcfd960bc138158330c1586))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x440fac3182004178a1fff3a718a2442bb20bd906738239c45ce34373fc49900c2dce0d450694896cc19e60af30419828cc2be6160b0b85822cc2ae61ff3061c859e42da209d110e082c04dcd20b850fc885b24757608410b6a972b2fdef1fff387b82f9c176a1fff05269618c5482564b0b528576417b20ce7047389f5c631a22e705798d0dc14661573227b923dc3fcd44f78f289bcb4b6aa09613316523dec366773ab87bc2f1416da0ae30fff82c54fcae61570fea87ad4ca761fe70b269d38c85ae63370ac485b44fb6e7e77064e826f42c460d2d3fdb8758c3b4608930bc39dd1c2f56160d05dd87bd415ea1791062e920dafcef66d721db834b418020b6d057187ffc8f6e2891044e85574c64e0ce70b81941dc2f56097b0b36856b411261f870423821ac14d60bfb063585604122a0a69049e541de15c6178705a38f4aaff6f0ae30f438561c2f560a6b0bc3875ecc76d47b7857187dec19f617ab0535825ec108e63b797cc859b2876f1725309b5f6de1846092d3a5b96adc3c8a71b70eb18a2442f061f7b042985eac148d71b785b687ffc3d0e09870bd5821ac3ef61647044e8214c2aba1dfd2e938239ab56f0b6d0eaa85e8c113a1f7b0bd5878ec1776097b0b3685834c4c574b7864e826f413fa1e4504298591c10d609870eb187c8c2c8e1e470435829ac2af60b070fdd859b41486160d060187bd47dfa1791041985ecc116163379f739de9cd5ae2c0f2c9b8308c125a16450efe8214cf06e0a46ac9bd58dc2e4a6137064e826f4986d6137857199b5c53063ba30449829ac2b5a5cc6ab1bc2b8cb86e09bd14488760ccdae08fb067d821ac14d6174704238f4aab86f73d7064e930de2c4615fd241b8758c3d0e78378ef885eac175653e6a41bc2b8c3e461da3044985e1c2f561efb06838290c18063efd0419833cc3d1635fd243398af4e0f973d7b36b834b415c61fff0ef88870418e616730419878cc19e616330be58a91c19ce4ed70449856b41106166d0569825ec2f560b46a76bc211c14d60c6b29f359b5e16da0ae30bd18768c8dd16ad7afdd8b2da95af0ae30b928571453060892a16bc2b8c3ffe16e704318301477460a6b061d875ec108e1e4733ab9835c112615ad3c435835e3ffe0c2304968791410a608fd0efe9355411cd675785e282b8c3ffe15890696859b4115a15ad04498308c3c8a0ba5153b8214c128a0ce70efe82b8411ce2f4f18c69bcb419e617312f785855e3ffe2697242c5f95e10020bc5067185ffc3ffe0cd90aec82f6419ce08e726c289f5c130a318d056488b9c19e60af30b798d0dc10660a330f199fe2415661d730af98302c2b961ff306459765cde5a0851052888704ab120b013356826342e620b290fb082d041a4a0c590644877942ca616acaecbc2004178a0ce30bff835141a52226706929c1f4131a0a510b989de9c16024bd90fb08cccc14a616ad06445da5e15c60bff319585ad42f6a273b104b856d44d2e08750f10857fc3bfe17d705478347c3abe0aff0b7f8593417a64fdb329d87afcb10e0d3d23e3822b42b5a086d22139079c112617870fc38211c2f56086b053582c6c15360a5b05dd87fec180e1e870ead8276c18d61f5b0ef89479c2f5e16393d0b83364154a1dd904ec83444145e0b2f06849d5c445ce17911a1b96d54de597a178eaa9e05c2c466b870bfe85574f82e46a31bb45f05e178a53e70ac485b44de4e5d2705929649c581d78178b3882f1416da0bff0bb185c94180a176f29f3856242da26f2735c385e743b3a1f9d0afa85e44101208b1175297c9aa7cf08010600829c47dce17713bd3831cc2ce608330f19858cc2b020c41058082724c57a21a8a8f3c781412461762a0f3c2ffc3aaa0c9306119339cd9ce17af0f02831142ec60987043585c6c140e164704298d69c3ea278bd0ffe5b39e127260e6a673c7554154a16a50eec85d8c130e086b05038591c10a635a70ffe5839e18020b6d05ff87554acce17ab05d585d6c3db61f7b2753858e4164a17250ef885d8c130e086b0b8d824ec2f760a070b238214c6b4e08fd0ffe9ae1c3ac217dd068482b942b021791057a83104fbf61e0d21fd85dbaaccf0a7105ff878ec17761e87052385d8c194a0c0504298d69c2ede08fd35c3855748f4e3ee73bd39219ce0fa62bd0419975a290cf08010eb68572413921ded04159fed42e6609d112e05de9e2e6268390f949d31a8f4f0a7105e2875543ce2158905a285b44fb4e17911ecd5f69e3ada17ff3fda822c43bda17b30fd9821cc16ca08330519834cc3ae6084b04e58762c19121e2d2fd4876529d4f167105e282db417fe0bab0aad85d6c3db616390ef887914e24e158937939ae1c2f3a1d9d1ad3898dc3c8e0c05053585dbc3f7616d10afa85e44101208b13e1397c9e4fae75eab793c2db417fe155d0aee85f74924e176f0b6898c9c165e08d90bb09386ac64f0bc50b6c89f5caa4d5d2785e287b64eae22cb72a93c22c41a520ae105288c7a2b24f1d613493c58a43b314927860287de2e24f0c01053882db417fe17710639859cc10661e330679858cc2f962a4718c682cbc581e1d613e139ae1c2bba29d2be13c2db43b3a1f9d1ad387664128e1e6b04ad5109e16da0ae30bd18298c2c1a6b870bce82bd417761fbb0bd5829ac2f0e1e470449879146b4d47c7ab638308c125a166d04bd855ec16f617ab0435879ac1756087b05038591c17d60c0105b6875543c8a08531ad39ae1c3ffa0bdd0eee877643ac20a8d0ac087d047b6556c7857182ffcd98e17af0f028248cee8e08930ed185d8c2b0e0a6b2e63c75ecf10d6cc78b3887dc4d18d74c7853882f1410a248870bb85e31e3f0e58c784358781ad18f0b6d05719c91c173a179d0ece87e74ae8e1da304499dd1efb0e1786aba3d791cfb0e1671057182ffc2c0e178705a38224c1a5a166d0abd875ec10d60a6b0b2d85eec2b0e15f50bb183024101217250ecc82b4c145e21a73f23c2e64596d5e47857187c942d4a09d90bb187a1c2f5616070bc382d1c434e311ab923c2004178a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fb067d8f61c5b2e086b0535826ec2d761555305f912fe1a5e16d913c6880d419d26c793c2c87f3ac17f7099064187f84181a0cb4b79fc5ffc9e7f1e213b9fc577cae7f1dd30fde9ac528e7f167105788300416da0bff0fff94f7c2f4a0a650b328799412ca0a570f2b857dc19de16ef0fcf8257c2abe0b5f046f8337c11021de70be9821d4107267df0b269bf7c2d3e443f0ecf9ba7c133e4a3f84d6825b412f617ab060d87aec10f608b50b8687c342fc208630f18510fe6e427b190ebd82dec14d61e6b0bb582fac2b420a911070859c2dfbf1fbd2bef53f7e188a0b23320755f7e97be0854b3efc2f043c42169f05268315497bf173b2c01822eaa7bf167106789577a87bf0c05193b5f77e18020915064682704127975df86039997aabbf0c0105b682ffc3ffe772f052482d242e921f4904648325c2d2e1ef70efb8243c111e0c8f0b478263c2b1e1f01060e878742ece74990be9821d4eabe0bc10f10924542fee1fd3041985fcc149a4e9f386f87ef49abd70df94e79eeb42af60b7b0435879ac15b60beb0548829843ac2167105e282ddc3db21609040490d7c3f7a0942a1afc23f44aae5c790bdc823da9abf35c93dc65d57e2c9a0bc50efa9100c8bde0a0f390f9687c16ee1ed9274f9217cccbe17ab22cc9c97c16f626271ab35997e15c6097b0683855b42c860b93105b5c97e2ab645990abd82dec10d61e6b056d87c1c3c861643069e823f44aae7571270f98dba90bf0bc50571875541806569f047e8e01c4aae080305c9855b42af6086b040d85c6c15b65e9f047b82344130a1e5105648342414c25c790bf987fcc101608330519878cc18e6160b0fd982bcc16167f892f1e82da2bd3f1e050adc5ba7e3d6a653aa74fc301cc43e0a06ab4fc59c4853e709f394f85eac12f609090ab65ca7e15c617870f228224a853f15ad044187c0c12da177704bd82dec2f561e6b0f6d8581c3e0e2d1921375c27e15c6571f044985e1c2f560b6b06838250cdc3e6f4aab8fd6c7c2f56097b0596855b2b63f45990abd875ec16f6177b0435829ac3cd6156b0b2385dac17d61f070b1d8250c1a7a7571270f85ddc165a085304b182e9416b20c91370fc7ef42b414e1f91738d0dcff1268ad0ac687ef42fed5a1fabf79707c148a1e98b90fc296c2cb6621f8bd5821ac2af64598ae0fc260c3bfa0a450571977bc2f56178704499433411a60b530abd85dec10d6156b0543858ec174a1e050b918758aafdf6bef0b2182c1c10d6165b3db15afbe3bfa0a450571977bc2f56178736f78224abbdf0a5b1b5c5b7be2b5a096d0abd821ac2cb636b8a2f7c75543cea37213d8c825ec2af61d7b05bd85eac10d60a6b0f358556c3db60abb0f5d8581c2f0e165b056d824ec140e16470bb582fac3e0e155525d7834f4fede54ef85228dae2c9df0ae338778260c11061e990b228224ae1df0ae30b2187d643bfa37bcbfb7c2f1416ee1ed93b378c2dc2c8635670649824b411fa255728b78203c9ade636f8bbb8b9f43eb208f70b92856e29adf0ce324b7833dc6366646f06798580c106671e8a4b7c218c180a1762a8b7c59c4135a1f35060a8568470b279b505485d9be15c60c0304c1901bc1732426f0f818224c1a5a1e4506118214a84df0ae3040787a0c460e08d332379249c19ed646f85e28c6cc1a8a0d290679820cc18160c5905709f5a280df0ae30bbb8320c1106080f044987ef4184617f732078b2dc188a08f6a5d7c250c3c8608fd06019f6ba875f08112a715f6be178a17ff339e94e14815e0cf7047b83294dd5e41af058a876346d720b770f6c98a52835f15a1054887584f9116eaf85e28332c159616cb0419828cc1a6615f3060587fcc3de66caf05bb87b64130a0ac9378a5b2be178a0ae3040c877f43bd2089304419633c2eed68af84a1943343c8570af8bc385eac12f63720a057c2b8c11c61f630611884429e5f296104715dcbe17fe1fff351785a44152e1f970b2b8335c3bae0bd70feb828dc2c6e15670be9821d41072763d0fde8a2442aae1f7b067d878842f560a6b04bd8211c8c5e7c812d1782d5c3e9a1eb522e687d5a8c5f158d2a0c87d5ab45f402d3ccc5a8be17fe1fff3b4b8259c16ce1ee70af38205c2c2e1e17048b8345c162e17d32ee782f043c420be705da97f3aa05f0b6d05718288c3c4646e8afe7c2934b0c6440315209592c2d4a0b6d05719823c11c657cb0bd18768c2f56089d0bc38d55abb9f1fff3787834f42c9a7e8f05f385cf4d0321dcb05e585f2c3f96082b0419828cc3c660d330b9985ecc19e6090b0445822ac2d6616730f0582cccff12458f0b5a89a5cca761fe72da78239cfe9e773b04c3821ac2c8e70ceac67c5b641a8a0d290fcc5c33e1a5a0a453fdb8308c73e17f4f8400829c43ffe1e05060282b9c2dce3b73044a920eab69f0bc50fff820643db2754f0f028301415ce16e704c282b249759754f85b682b8cee761e8704c385eac10d6175b0f6d87dec2f0e0adb0b2395e3c1246660f352785e8c3b46089d0449827f4d21d6a4f857187ffc909e0ce7117982c94a89e16c5044987d44c8f2640eaa27c7ffc2dce444f8f1c834a42b720cc905b45213e15c65f8f16598311411260883283b57e3e164a0cc50f1c87d443b71578f85e28338c3ffe0ae70b1c8261415920b6925d6824a42dce0a39043187de43e72758f84a285f0c15260d24a2c7c7ffcdaba44030b5282f64ee7608e70ff385634a8d97e8f85e282db43ffe0bb536ae9618c19b216a50aec82f6419ce08e7247b9900c3fce16e706949823c2f46089d22018238c3d861e2305738261415921e5105b489e241571608fa20187d8a811f0bc506a2834a43cf16f0f8fff9fbdc15ce164d0fff9103c2d6a0bb5134b82f9cca761fe70f028248c921e289104de85e0c3ef617ab0f438291ca3ce66d73487c3114c81d490fa9c28261c10d616472b07824b4188a08530efe87d44c8f1560f86969fedacc1f0ae30f9282a9410860b830fc194e143d0e09870bd5821ac2f0e164732078224c3b465076b207c24b410a5) (ReplayFast.packedGroup 6 0xb3d0ee582f2c2f961fcb0415820cc14661e33069985ccc2f660cf304858222c11560b73050587c2c2d5616730ef98782c16667f896d908b03c3db2c0a14e50856bc5ce6ee2104c282b243ade0a390f9c9d63c87bd9ca1857185ffc12461e055e00b3505fa82538505d287a1c130e5f8f0bd5821ac1a5e17870b4d8591d41421d6f0b628224c2e5a1f510429971648dfda0a1843c9113b814317ff065282c94ee761e870bd585d6c3db6f7210422856bbee4317ff049c8b9cddc420ac90b1c875bc16d20863049487de3b64308190ef482914178a0ce30bffaa484127209230f02af0059a825385061c82e95ca821e8704c3825141a5e17ab043585b642f0e16475c90875bc811e0d290f518794c3f31b921857185b1411261dfd6be06a48615c617ff0ad78b9cddc421d6f060290f7c10c616c54d108ee8dd4420a6b0efe8a88bdc430801053882f1419c65f6b0f3882d142da25b5536ad829443d46095305808238419119a21866290f7bd4430bc50bff834bc2db2bc210eb78301410c63ba305358758410b61e5b33666f086178a5f6b06a2834a45ca5ac218bffb0105e68215af16d9bad043f9e2e130b9283294180a1d6f57a0834bd0b8217ab04f582a6c14b60d070f438291dff82178304de9a49c14c262feffe0c2b8d0f820cfb05358211d2f820a4304418224c1846d7c18b968214b2f8308fd0efe8ae943be2da00c3e0c2db56782089d0bd185c0c148608fd15d285c4459a67e84d9e0c2f14193a15fd0b118290c3ac60c030f918fbf4590608330eb085ecc12161d99066489df419d21f690ec287894aab658bcc2e0c2db415c60bab060d8266c3f36155b043d879ec3ef6178714488ad443ac286c105f6832742bfa16236c608758c3e461da304498324c2e5ad2c1042985e441a8e0d090ab58226b0d830b6d044ebd8042f4617031669823643c621e3d0546b18043f59d2c18600b930414d615fb66608300c11b20a430f3482304110e2e8d0b88733067dfa2c83041989df43d1635fd2433793063cb617070ecc8290c19920c0377a07630616da0ae304c38561c10d60a6b04fd85c1c14860c030b818220c113a0893064e8588c75fa0c9377a0cb20c4ef9af418400829c44fae3c3715a9834a44b667f890f388214419e621a90458820cc13a2307af5a0c2f143db22cb71e1bbf903e68309230f02af0050b02894166a0bf504bf1e38f2fea0c5d6c11b617ab0f3587a1c15f68c00e6a0c7f6c187617ab053587dec2b0e8c00f2a0c7d443ac2a201237f85eac18520b1b0f4383424a3ce172d336b62506178a17ff069785b64786efe410fe787e143ac2c640ff20c2004d9c622e7434082b8419c23d0137348b5bc16022a470b6485d943f223728e320c30041032ea410bd5b4905a8821580f520c296c3d0e53850bc18a24447c60998e920c7e6c3ef61fe914489dcec130e15870435829ac2cb60c3b0b4c82664174a0c290efe92b5ba8830b6d0bffa76042f56087b0f3d87dec2f0e1df10fa88ad4c8dfe1d6f061490f7c10c63dab044e8e424122a0a8ce020c300416da17ff0bb0828442c22f4810491878157802a181040c87e1553020d2f42c0856043d8216c104f0a76042f561f9b0fbd877ec2f0e28910ef887d44ee762b53237f8cd0c3ade0c2932ec8218c76a59d81857187f6c3d0e0ba529c29479c92de175314488771411f6086b05ed616061756096b0bd5855ac3d0e16fb46006a606180215e10ac087d4417562ca30bd582714716da181860082f142ffe2c0f0f6c9b38d0d020d2f0af085604108a1f5105d59f164594617ab1af182a6cb8b186818400829c43ada22e77a0082c045ade1e610b6485d94548e3c41067982bcc2bca08330519877b42be608b3042582bf4108217d50bf89afc3e903080105e285ffc2b5e2db350408b03c3db22cb711739b38c631a09850564bd00415e60b011842828cc2cc21f9117336820618020b6d057182ffc2ffe0819170985c94194a0c050eb7b44054a020b990af08560417561fab0635825ac2f56086b0535855ac15360a5b068382fec2e8e08470b7d8a2452a0215fd0efe99764113a1629336b8224c2aba1699062982b4c2cb208ad1889654061332155905216940610020a7105e285ffc1a5e3cab0b6c8ad4c1a8a0d290620879c410a22d68e880c2004178a17ff058482f84ef4e0d2f0b6c835141a5221a916948821de8020b00fb00c2db415c6089d0bd1a18041126c6019d598914b0c030c230efe8cd0c3ac5da018571833ec2df60a6b0ab58211c12d608931229857f44065e201846d878e34403175b2fc78211487be239ade00c336c15b617ab043587dec130e8c01944894e13e8031d6d067189e3416521de506798765410660b6505598312c3b961e2b0555877b416820a0304ee827445182095304d1680062ffe69bf279f85ffcee7e0c010bff87554162a6a7f393f85634197e1dd3358a8a244137a1f7b047d833ec15f616fb0bd5821ac14d61e6b0ab5827ac19b61fdb068387a1c2dd60bdb04dd85aec11b6096b0aaa9b3fc173228812d7f51bfe124608453e2c56bfe11220a61317f8248c3c0a7ebeb17fc5ffc2b5e5e2d0eb087f3ad9ff17ff3abf97dfc11220c912c7f925fc2b5d58ff8b388248ca3ce1e051e79925bc3b461f710ee257dfe2ce2737f04919479c3c0a496f0ed199b5c188a0ba5054487712e6ff16710bff856bc3ee20c010408877c42e822de4babfc5ffc7482717f0ad79a5fc3bc27e84b4bfc224492ff1df11e0a5c5fe1802092328f38781492de1da3336b83114174a1dc50ac085f842f5a1e15045a5a9fe1a7a1dd3358a5c9fe3aaa28f30ee9878147b0e30f716cb9ac54512209bd0fbd823ec19f60afb0bd5821ac14d61e6b066d87a1c137616bb046d85554178a17ff3edf832fcd9fa6e9f0f1f912fc18020c830ff08b59c19697dbf8bff8248ca3ce496f336b875bc188a3c6705d297e3c1a5d69bf8bff87a34de7e573f0aef82134bd7d7ebfafc78f3cabd7f0bc50bff87554197e6cfd374f878fc3ba66b15069e8a2442ac6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbd104cfb40c5306209cf0514b50c414261e4505d287c3413620c310f1c877141372ebd0ea18c59c415c60893105b8234c11060ba50408858241121983185229538c875e0ba505ac879643ab270eee818c2b8c5f320ae3050982cb43c8a0ba55be88304410222f37068482e64139e1d5155e86df462ce208912a7182024139e1fb10586830c42ec61dc50511baf461732abd1965b82abb97a309ad057187cd4116a70990f81830443fd208930596879141a120ba50bc8875443b8a16290557821e42d326f2d04e7657462ce2156d04b6820b41a5a0a090f0482424165a08ad0ecf8759563a217ab22cc6c74615c609eb050d87f6c1a0e1e87044887ec4174a176106688251419a608930fc3821ac2dd61e0775a88790c2c8675df069e823f410323d410eb68267c10221df50586830c43d6a1e590bb1829bcbbde1ec30664bdd44788215e57268b13441a96174b0419834cc3b96162b0ace877b3c9a329b904198c94b89a308010eb6b834410661f8b061585f542b3a1d810ef687dd43f960a7506998252bc1a3080105e2831cc3ae6164b1830829d419121f750f128760464320ce8fba8c20043d16098b0419828cc2c963253042582d2c14ea17d50ec087dd3d6a3173505ac87a0b96a30b6d057182ffc3ffea551066182b0c3cce16370eff82c5c2fa61e4d0b388ca642ada1e090582882e44a420bab0bd587a1c2ec5a5518b3882ffc3ffee1510ed0827c42be208c70ae38249c10ce16673aac85f4ddf427b9cf0a8c2ffc3ffe8e5104d28e4042fa617870feb8245c2f562e571d766394617fe1fff5328b1944163e28b704f3699463c9a383ee328c2ffc3ffeb451048ba0944ec799a518eaa9f3c3d4a30a1b0f0d85eac14d617870ebd913d3a4a30c0105b58286c13421f410fd8609462d9a0b0514488fd1c48ae1f7b0ab685eac14364aecfa28c5b34579db45185ff8793548a227390feb69146d69625210582888244a623230ec28c2ffc3ffe0a770bdb82adc3d6e1e774dd08759ba0a309eb05f5b81462f561e6b05bd9166300a30bff139da5e442fbe0aa105668af3c134a39010bc38e4c476e1d7919a5c855b32f2317d312a482c142ce224b90ab68d2e44a420aa1041f8b65b57230bff0bff87ffc16fe1f7f047f833fc134e15a70b6b87b5c161e081f060f8317c14be1dbf05df8285c3f6e1f8948c88269472021787042385eac14d609eb050d831ac4a420b4d0600859c418e20871040488ecb232317ff693085ad43f6a1db50aefab2443c7dde91850d85eac3ef616070bc3a4a431d23891104497da4615c60bab0fd5831ac12d617ab0435829ac2ad60d070f438781c108e16fb6c8872a462f560a6b050d831ada52329e9043864a4611261e1b068d829ac2ad6170705c3bb2443ec59c918449bb247122208e2d648c2f142ffe1df1658885be43bf209f90ad7875bc108a1d5105a68d48d2e222c1b050d8586c3c360d1b0bd5821ac14d6156b0fcd87dec2c0e171b0b3d8281c3bd60c3b0b8382e1c51220ba529c2a1384198aae10cb88c948412220bab04b585eac2ad60b1b053d87a1c2df68611068472c4615c617ff750882f044a42091105d587eac18d6096b0bd5821ac14d6156b058d829ec180e0d070f438781c108e16fb6b08856bc169ac111069e82c15b2231f630471a244411262a7314396244616da0ae304c98208c1486089d0b8188c1b822328f3058285ffc5c261fcf165b82e655c2328910fb18238c460e25570521758462c0a08450ea883424169a86118eaaa1604512208e3051187cb3d4230b4d057185ffdc5c20d3d340c8772c179617cb0fe5820ac160a08330519878cc1a66173306798242c2d660b730505859cc3be609ab0f0582ccc7a022f734c08bf3842b5d98118bffbcf843ade0a39680887f3c148a9fe0e808c2f14130a0ac9368685ce43d86179104718988c18e19fe1840082f142ffe08190eb0b3b843bd2179105a8832fdcbc20cb9045c827242ad21d690be282c0411c217994d10834bbe7c317ff46f0a8f843f9e0a457ef068f86178a1ed904c292eb3fbc317ff0eb0b3b842f220b51065fb978553c18de184008272499060b010ef28c74bcbc30ce30f618770c11c60c130f438314c2f5634c318e16a786178a0ce3055c832e4184a0a250ec282da418260c79062996cb4698617610b88827ac2f5631c2e770c2b8c18e23523050d8586c3c360d1b0bd5821ac14d6156b0fcd85c6c2cf61deb061d85c1c170e0ba5427087d8c2ea639a2f170c2c1415c696614470bf38658360845050d8786c1a3617ab0535855ac2f0e0c3b05c382e9411c61f630511989e309c31d550eb0834242e221f2d0efea54043fd27b62c470c5ffc2b5e0b6d057185ffd7ac22f730fe9820cc19e6c761065f82d4418e20a1b068d8bb1c2f56156b05f685e1c170e20e33c9d71d863aca17ff55b087d8dc6c21da3191187f3b56c30c010f4382e1c2f56156b05d58346c67f9e3618bff8238cce7a1ec312b4875bb7ac308010bff8b6cc5c261fcf36718b2dc631a22e71e1b833cc15e61ef31e80820cc14660d3305708312c116616cb50b0832fc3aca1d950ef282c05c2c31e611824685862ffe1e7505a882e3418e209e506568bb1c3b2a16350aae85d543eaa08d5190c659861802167119d985eac13d60a1b0638821c41012171105608560412d6156b0b7d8a243a4c30b4d153c6498614362c1b0fd8894841862166b2878879adc4019c6185e285ffc3ffe09310bfcbe18568c317896a30c2e24142d946194489dcebc8c317ff0fff8231c189215a6fc30c30042ce20bff0bff87ffd5f420c810540827c42be208c70ad385e9c10ce1e672f049e264eab217d33b1ebbe86576609ead7d0c2ffc2ffe1fff55d087d1c138e08270f1382a9c134e1da70fd38299c10729ba18be9821d4e9c5aba185e28338c17fe17ff0fff91cfc16fe177f0fbf823fc19fe16d70f6b82c3c2e1e081f060f8317c14be1dbf05df8285c8532a0010b5a87ed43b6a15df0f1f87884dd3e4fdb065f8774c109aac21069e9a0642e7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7f050bbe5243ada17ff7cd885655371215e5065f821343bdaf6913b9d832744cf21e870ec385eac3cd63f0b13887752610020c010bb28f8735a9317890400829c4178a1d6d067185ffd26128b09043aa3925f2930b650bb287c543bda0b010eae82d742d5209d12d0c855e43af20c390be285d14168a0c130f5685dc42c5a0a350428823543fe18e498400875b43ffef9b10acaa6e243bca15e50ff38593416021ded3b9d82a743d3a09872321821ac2c8e70cf160787984d7e1a24984008300416da1fff1aa38f34c160217650ac08230419821f410b748332550920ae70414822742f462cab049e821b42b064fdf3fdb6a126178a0a515824828943d61b0498eb682944939263592b78831cc157208330f4587e542b2a169d13f66be2610021d6d0eb2b7ac53b129b891aa3994d418e616730419878cc3d161e4b49c466e2610021d6d0bd9821cc10660d330b258762d27130a750fca856543bca15e50580877b42d3a7788cec4c2f143fa67f350419856242da217b30b587562614e20bc50fff82f04484a1fc10fe9830cc2c6609330419828cc3c660d330bd987a2c16e608f30f85859cc3c167f897a4487595591216e74544859359d139a8905988794418a20c390bb890ab4168a1f230b3c87d8c125237110ec366a2614e20cb11c0b85b4448618a89853882f143ada33f10ee8832c43ca20c51061c85dc4855a0cad05a282d757361ac898b2699cf5ed228488fa44c7ffc3fce1f4d7b488ad457112773b4244c761c3cd62ea6dc44ddcedd1121e452b077a226ee761e8704c38561c3b0e17ab0435829ac3cd61ddb0fbd8591c18761d7b0bcd82e9413d20b6d0696859b4ff6e15ad061187714c81e17a91c4871c26a70a1e870ec385eac3cd6179b0af4afac413d1cb09bfb4829c3161317ff0fff82dfc10ea1616c984c2ffc2ffe1fff6284879f4174e1dd704478787c12be087f057f87bfc16fe1617041c85f4cbb129c6105a77142617fe17ff4d04826943b4a39010bc38211c2f560a6b04f58566c18d60cfb7f04bb82414be17d305af7f82617fe17ff0eff85f4c19fdee098bff87ffdf41217d30ad387b5c2e1e0a176304a982738c21d4ee304c99e460b63cd0fd04c2ffc2ffeda0985e987dfb34130bff0bff87ffd84121dff05af85bfc3efe09175f9885f651361c2098bff87ffdc3e29c610aa787e3c132e17c70fb385d3c189e29510ea78333c2aee08cf740487a342b1a1e4f1b909f205c561e8098538b47c4180a1e0505c78763d6fe20bc11212858cc3c6616736ff8affc62da2327eeff8deda43ca21e4f0fa68e6ec512247ad1b906dfc610027c811bf387ad597e209e53b46be6c43ba260590bca85d94b0d292b0e5f8c59c43ada0ae30eaa85934b0c6c5b1274fb8ac412da156d68288a24412861e431b90822b4105a0b932c3a8300c3c9e6d350eb2b7ac43ca21e0904019766411220c9d041985d843bda0c4b0af2834d3a3e3ec710b269e18bc3e31fd905b682b8c3ffedf71757885c743e3a0cc3056182c4c3cce1637058b8341410fa0b630f438561d8ee217ab053582eac3bd65098f578c7ffdf9e20a27042b827dc2dde091f04f38341545e339d90fed8ab24ba31fcf185b687ffd99e20d1d058e85e9db2e1ccf1860082db42ffe1fff7478859943cca09650f2b8297c11021de763b885934947de8f18bffac3c42e1e0d057878c21f53f61b0f1e3b8821f4f9026b14f078c7a342b1a1fff043e97624a53a6b14efb8c5ffc3ffe1ea7056b8343c10be0bbf063f875fc182e30bb068296fa38ee30c010fffbcdc419020a81046385e9c3cce755906828f61be6e30b6d057185ffc3ffeb27152b885c743e3a0cc305618244c2c6e1fed050e8584c3c260cff058b856fc1a0a1f4d5e58695c616da1fff64b883474163ad97185eb8785c1a0a087d4cd8725c610fa0d0558b87c5c6b0d25a18d8b8c5ffd02e20a5f0ecf87d359e623720c0b8c30042ce217ff733885a042b221d9105c887b5c2e021f571fa387d34fa59e6718bff87ffdb4e208ff0b879c454142dda71f6389e024141e159b0fa685ead9e624598d938c5ffc3ffe1e75523885d9c3bce0a170f0b82c5c1a0a9c71843ebb1c616da164d3047b16c4b0c644030bd18250c792208e2d238c59c411e20b6d0571875541a0a087d403885c743e3a0cc305618244c3fda0a1d0b098784d80e3ecb105b1601c62ffee7b10b878323d3f6378090acd82e6c2f560a6b0bc3875ec2e0e164d345779ec62ce20b6d057185ffd33620a5f0aaf820742c9a4403274f87d8cce7a08e30ed1b16c41286255704c98224c2f0e08470bd5829ac19b6097b064387d6c2ada17230422828243c7217c904dc716c61a0ee0510f837e6c6ed1a7a5cdcd8d772c3d521678ccd8c2db415c65d890bbe98c2313630bff0fff8219c3fae168f058f859fc122ee0b10b26beac37d6308291f8577ac63b9617cb0415820cc3c6617330bd9859cc16667f8912129a2b34d631d6d0f5a8ec1c1329fab186829ad2c4cf229a714e7875ec16f60a6b0f3582e6c17d63cd0c958d68641601e2b184bd8aeccc3e9c2b18667a0ac738c2cb516c286f2c63aaa087d0bb1bb2c63d0e09870ac38761c2f56086b0535879ac17561ddb055d87aec2c0e0a07061d85c1c2f3626790aaa8e0c311631fff0fb3a71850161d0b1ec28834db2163087d3c04782c617fe1f4f5f98a02c74aa2d850ff98c5ef47775bf3185ffa71843e9d9f31e7988fd1c10fa1576e798c25ec3af60b7b0bd5829ac3cd617870ac387c1c815e1e42fd98c59c43ee21df165988ecbbd6630a1b2c018786b96630bc505e082a842d3e99310b7c877e413f20aaf0537821143aa2ad3122cc830c47405ad3184bd855ec3af6177b0bd5821ac14d6156b0bc382b6c3c36163b5c98c7ec47b560ba4cc98c2c1415c695d104bd855ec3af60b7b0bbd85eac10d60a6b0f35855ac15d61f9b0aad85d6c3bb61ebb043d85e1c2e36169b0b2d82b6c140e1e1b0ac382fac3e0e163b5918a68c61a7a1e4304a187d8c11c60b5316886c8c615c6) (ReplayFast.packedGroup 6 0x87b0fbd8581c2e0e179b044e857a413d20a5d0ac08290c2b8209c105d488c1c3d061f53054678e662ffeaf89065f9dced8e121e870ec3856bc2f561e6b0bcda15a413d1f599853882f142ffe24250fe9830cc2c6609330599820cc14661e33069985ccc2f660973048587a2c11561f0b0b398782c10567f89464c832fcee76c7090f438761c2b5e17ab0f3587dec2f3615e904f4833241252c299059885b442ee21585055cb19a43ada0b6d0ef685f0c2aba52ad044e87f24581dc29985e2875b44fce0b450ebcb32642eda0b5d5358732674cd21d6cc64cc29c59d120bc4da4cc29c4178a1d6d0bffb1865b632084d065f875955f1224250fe087f4c186616330499820cc14661e33069985ecc11e61f0b0b55859cc3c167f894d448794418a20b31061c85dc4855a0b450b3c85b743d521ea3057082ab4ec35db198400875b413ca1dd16e8cbe6c4dcb2768d3d8982d942eca1d656d0c877b4160216a31a637746614e21d6d06718909414421fc10fe9830cc2c6609330599820cc14661e33069985ccc2b6617b30f4587e2c16e608f30f858232c2ce609ab0f058252c10567f8943b4832c4698e0c750b5182a8ce5121ded06098554416ca162d067e82fc42fa9c6198bff875bd66d2084d4d0c768662ba2f170cd0cc20042ffe0cbf0eb2b7ac43bea086305b187b0d0fd294194dc4934d518320b010ef2856543d16083306399580b18330a7138789ae24ab321770ca0cc29c4178a0ce30fe9830cc2c6609333f9a820cc14661e330699856242f661e8b06a5823cc14161df304d58252c2d62227f0aca829d419a217090f8485794cf3a560904d4830b4182616032b8493bc30fd30ce3057185ffc1782242513d387f4c2c6609330419878cc1a660d4b04d58252c14ea679d0bba830b43ca20c130ad78314c4755cde985ff87ffdc4d21dff0feb85a3c163e0b5f0b3f82bfc122ebf31062485f6412d293090b5a89a5c1a0a0bd36db4aeda4178224250fe087f4c18661633049982ccc10660a330f19834cc2e6617b30f4582dcc11e61f0b0465859cc3c16094b04159fe242c9a0a7105e282ffdf6d2f769517487afc3acace88d174c2ffcee76c7090f438261c3b0e17af0bd5821ac3cd6171b0bdd8281c2c8e179b04f4824a59b520cb1647485e459ed215650696a3da4ff6dc8e985e2875b43aaa0cb113f3952f4168a1d79069682d74ff6e1ded061187914193a1ffd042973da78cd2a6b0c7b4c308c2be9f76985ff827950ed21ebf063ab1c24a51217aec3b4c75951511fb6985ffa2da376d3164d55b476da6534eff311b40899e356d30bff7eb4a2da62edef369b39eacda63d0e1d870bd5879ac1756179b133c8db43fad30bff0efaabe243d7e773b0f438761c2f561e6b05d585e6c4cf209e9638485ebd0ad3d9690fe991b642c65d969c334b75259cd217b30fd9821cc10660a330699831cc2be6160b0b858312c2c9615cb0f55855cc3b167f8978e4739a63ada49c90639820cc3d1615950af2a99a63bdac669864e8fc2b0cd3080105388772c2f9667a92d74820cc3c6616d1058085ecc2ce670f10bb8789a63ffe17d34fa48559c2ece09e70ef38305c2c2e0b177a34731a63ffe9c610fb37d1a7899216b5134b826d598520969382c87f6410fada29743485e25ab11e8698fffb01a42f96082b33d4878cc2e6616730599b54a5f351c0698fffa36a42c661e330b399fe242d621eb1066885e459b5216e70bc4830042c9aac89043199cf5ed223ba30f438761c14d617ab0f35833ac3e36175b0f6d821ec2f361581060083304118239d7054685ba42c7216b97d14736a77fe20a70c6d4c7ffd735235bb0f45820cc18e67f896a9485ac5f353cb090b736e6a63ffed8a90b738d51de3527f89658485ac3e35308010600875b416da1fff0639829cc10660a330f4587c2d19520b010bb2be6c42b2aaf890f72857942c9a1fe70ef6bda44ee760c9d0f4e856043d0e09870ec3aa1242f56086b0f3582b9c2b76087b0fbd877ec2c8e179b63848227544921f410bd1831b459558ca985e2875b43bca09d10aca85ac416ca08250ef682d743eba1d78ec54c200418021fff6a94831cc10661e8b7f9482c0418821de50aca87595a0521fe6ff94c30043ada0b6d0bb2856543dca15e50b268218cce7a1ded7b488ee8c3d0e1d87064e8560414d617ab0f358e60453061631067587c6c2fb60c3b0bad87b6c3ef61dfb0bcd85ba415f243fb044e82294158a4a790b1c87ae42f925ff0ea94c200418021fff3fc49a2b42d621eb10ff3833442f221f4d56448218cee76f6911dd187a1c3b0e0a6b0bd5879ac19d61f1b0add821ec3ed6179b1e6982c0414a21ea10573833043f522cab0b748211418dafa29843685f2534a1da298bd987ecc10e608330519834cc3fa60c730af98582c2e160c4b0b258572c3b961eab0ab98762c484a7f894614730a738c22496c614c200418021fff0fea87ad46b760d3d340c8a5443ece7059466485b9dc05217650eb282c043fce0c416814c7d35ed221580f014c200418020a710eb682db43ffef9b10acaa6e243dca1de50af287f9c109aac89043182c043bda773b7b488ee8c193a1e9d0f438761c2b020a6b1cc08a60c8c8617ab0f35858c419d61f1b0bed830ec3c8e17710bad87b6c3ef61dfb0bcd82c2473ae0af9044e85ba42c721eb90452929e4e19e5ff0ece4c2ffc2ffe1fff0b7f85dfd3e921e16f8e4c75b417fe17ff0fffb7324163e167f057f87dfc122ebf310624825a5261216b5134b8d6ec1a7a0bd37164be6c42b2a9b890af287afc109a1ded3b9d832743d0e1d870bd5879ac17563f0b0bcd91023c5930801053882f143ada0ce30bffbe523b9931fff4664a718569929f490fb36332612d2c8c96a646d3262ffea608ea64c774c10fa84c9134bb13262f129308c264c5ffc3ffe0c1f05df8285cd62a1db50f1f723262ffe1fd50f5a8d6ec1a7a1dd37fa4a7d24183e0bbf57a47fd263ffe09e7060babd233e930c49043aa4c235e930801053882f143ada0ce30bff87ffd5a92)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a51c80bf8242f0e08470bd5829ac13d6159b0635833ec17a61ed70b87b1824142da105860082ffc3ffe1e8d50fcad7e5ac0a09810ee385a3c2b1e17670be9bd7e3ac0b0bff4302877fc16be0bd344d8618163ffe17d37e0285e943c4e0a570afb833bc2dde1f9f042f8257c19be1de770f88241419422b2efe02c59c43ffe980504f8857c4118e1e673aac827ac17d617eb0bd5879ac2ad61f7b0bc382dec110e2a913457660163ffef7f904b38559c16ce1ee704f38579c182e0b170fa397ae417ce85d90eb38241410fa3f47122b89ae4f23a156cfbfcc2db415c6f5f9066182b0c1a260b130533830dc2c6e1e8f0f8f87d7c12fe1eff0ff6828742c261e135efc879ddfbf2083f0b509c92bfbf30b1556fc6f7e62ce209050650892e5af21adf98498b08242df2bcb0fafce3de5bef1b5f985ff85ffc3ffe1f7f067f8269c2b4e16d70f6b82c3c2e1e081f062f8297c142e43290fdba2965a4b25eb942ec687e62ffed4f96f7cad3257df3ab910ea777be63ffe86f90be9a5be41a4e1e570b778217db5f21de6cb7cc7ffd05621f670be3a33e30df30bff0eff82d7dc161daf9860082db519f217a50b328799412ca1e27052b857dc19de1f9f04af8237c19be0881040e85874189e9c617d9887adb19f382b10667a3de541f1d4f9860082ffc2ffe1fff04c08771c13ee0d0f0b8785a3c2b1e17670abb85f4d1ef29c610bfb824dc15423b2ed07ce0ac42a9e1f8f05278265c8151df79af5cb85650ab215570bfba19631ef30b1543bc85c143f2e1ef70bf7976250562178ec3bcf2de42cae1df7057785e7cbb1282b1042772de746f21691064b85e5c11ae5d89415887a5b46f30c0105b6aef6414920b490ba487d24119209c704fb8243c1a1e088f04c787c04183a1e1d675c87a35ff72080f503c82ddd2f722b510b3882b8d6cf217ab04f587f6c12f675df0ab6825b43ea60b2d0f04824241126089105d287e1cb18eeb50db3cc2bac3bb616070bc3973c4178a0ae30abd875ec16f6177b0435829ac3cd6156b056d8281c2b0e0beb0f83858eda8620a130f2282e95e8f2093753dc856342ff29f3105077d1e6178a2b2f05e0832842aeea87912ab8288c2c860943047b87a0c1a7ae078d43cc2f1411c615b924b7834f411ee1dc5703cc77e4fc8da0798eb082914e43e1698ffdcf5ee43ac20a450b4c8296c2cb617ab043585e1c2af644f4ebdcf1ee52f7316f90582a9ee73e920936e3dccad4415c61d5540dc85eac3db61ddb055d87aec2f0e1555227a855ec3af60b7b0bbd821ac14d61e6b0ab58281c2c8e0b9b0ac387c1c2c76b9b9044982cb5216215774e30824dc135a709974dc6e6e615c60a130f818c2dbd3730ae3044987914174a1dc548dc8955c92dd91b984a18214c14c60c31067c606e62ce209eb04bd9d77c2ada096d0b9a939339d73167105e2bbf642aee9c61049bb7f6417820b050b66b2ce58972156d04b682eb452420a6b0b6d85a1c2b0e8cb905bb87b641a5a0a09059682424137208f70b91877e411c60d3d2710632e62ce20ae30f0482cb412120893194685a638973097b0abd875ec16f617ab0435829ac3cd617870b2d82b6c140e16470ac387c1ca9de0bc505bb87b656e72380712ab8238c2b720d3d047b877e49c41b73985e282b8c2c8609430f81834f411264e210596879143bf208530511823db96730bc5040787ad5f27209f90efc833dc11eeed390abd821ac15b608450ea8826e3da730ae30ab6825b48b3217ab429c9d77c3ea6292105358576c597d85398fc2977bbf2739c390ab6825b58b620ae3451c834f45e9e5023133b87a2c171608330b998772c13e62a470bbbb58e42c861f5305968224c2f0e17ab052d9ed8bac730ae305c98260c5f3217870fc385eac10d60a5b0ead87d6445820b250b4c628e615c61d5504a18790cd15e0b930bc39c2bc2f560c070f439707c10059c398571825ec2af61d7b05bd85eac10d60a6b0f358556c2f0e165b0ac387c1d34620ae317a79408c4cee1e8b05c5820cc2e661dcb04f98a91c2eee70ef32778220cf0d20942efecc2c142d9a2b2ef7ecf1f64120a0ca1057482e6c14d61deb0ebd82a443c9a22c0e3ecc24dd841216f978786ef6717b20cc7041382a9cbb1282b105e362f67abb282b105a7825dc129e154f0fc7a0f6387b309317eec60f66516e9dd8feeccc79c5b2e25217a2867766178ad0b1610485be42bf23f47148782e3babb3096948ec82a5c2dee1e0f2ec4617662ce20bc50571824c5bee2e0f1054285a143fde930921ef857e410dd91d9efb8a7b6410ae1fef1aac82add261216f9576c67b66bb1208f10b386bb6745e25d88e76cc30042ce20bff0fff8320413e215f1046385e9c10cee4611ec39d563b5b30b6d05ff85ffc3ffefcd9068e85e9c2dfe177f0f0b85f4c10ea5eb96ce482f7bf9b30c0105ff85ffc3ffec4d963ac87a043dae1fd70ab385f4c10ea5eb966f48555b89b30c010b3882ffc2ffe1fff064082a0410c20c6104f8857c4118e15a70433b9184bc1217d30448827ac17d617eb0bd5879ac2ad61f7b0bc382dec110e2a913457829353e921726e3acc77d418020b6d05ff85ffc3ffe9d590532859942dde085f052f82d7c3bce0875062485f4d7ab2e2690b4f6f566149a0c7d2bef6756617fe17ff0fffbe5642e1e168f0bb3821d4189217d32f5ca4c242fed85598fffb4563f2b30bff0fff8341578b28a59692ca3965c2b2de590b3fb4566182ebe5904ef7856617fe1fff058f8279c13debe59939d97ae3bcb31fff732c82ffc2fbe0ccd6b2c6396617fe087d053e85f7bacb31fff5d2cb99670cb20be705da924e30cb30c49139d9762374b30bff0fff8245c2fbe0c49139d9dd2b14b30bff0bff8774db411d25985ff85ffc3ffe1f7f050b8577c3f6a5844de2cc30043ada0b6d057182ffc2ffe1fff058ab37a416fe1f7f060f82efc142e3fbb6a648774cd62a1fd50f5aad265ed22f369133c875bdc7321fc17acc82d943aca1695065f8daacee761ded0f438561c3b0e155d0bd5829ac3cd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d6505c187e0c176a0be76572bab9414261da30fb18818ca0edeae58571be3941125cae585e287ffc2f0e29830bd58286c3d0e08e3339e87b0c3c4616e70573827e509ca17913d3c8242c1a160833051987f4c3b960af317b99a61309cbd25106387e397aeca17ab05d5856ec10f61f7b0efd859d56eca09870ac3821ac14d616470ebdafd945242166cdfb2c300416da086d04298208c113a15810bd19f77b6ecb24a705b675d96178a0ae30fff8286c12f61e870fb18238cce7a17a30f61940bc2b2616e70573859b413f20ac90586821c43f620bc10bc8acd144f127a78ceb2c875c2b5a0b6d05719823d8b6217a3274f9100cb0c6089d04718955c10460c4304499e31c3d05e96584219e18b52cb1fff68b2820e43fb2cc690eb374597728afe656f32821f5270acc2968587f9962ffe5e090ad377996178a1fff69328825c10ea0bb504da8259c16ce1ee70af38345c3e8e0be70ff38759d98d2158d04b4b1d6417f20ae70422ac997098abcc4e932c2f142ffe1fff047f8269c2dae0b0f040f8317c3b7e0a1749c2b4964197e1fb704b4856358eb20bf90afc856bc3adeb3690fb18238c17461fa328176a196178a0ae30bff87ffc164a1f255ca2a2c251b4a08ff04d38569c2dae0b0f040f8317c3b7e0a1749c2b49647f760cbf0eda825a5ed2226791b538bf1d474a1fb70ac6b1d6417f215f90ad7875bc2d8ab36904498288c11c5a3a58600859c418e20871040485604158209c10b8889aec13d18da58fff8825cbc122697043a82ed4136a096705b387b9c2bce0d170fa382f9c3fcef4257b12830042ce21fff0fb88754410120a090573aca94512217830fbd823ec19f60afb0b7d85eac10d60a6b0f35855ac14360a47063d8211c6ad61dbb04b5b4a442cea15810418833041919b2a5860082f1416da0ae30fffbda442b029d250bd58286c15360a5b04bd8301c1a0e0c870f43859b43ec608e30669a3c9410460993052187f74113a08fb04358781da522230705e08f95cce7a0b9904ac8925c2c5216e70accb4b14581e1ed904c282b25ba498f2585e282db415c61fff044985c8c3f0e47b7041899cf410ba1e5d0435821c42dce1d990f0382f047cae1ef91607ab844492e1ed904c282b241732dd25a5d6ad7133a4b0ae30eed856ec10f61f7b0b0385e1c2ceac9250b36875ec16f60a6b0f358561c77461f07047185d4d1d21c925860082db415c60cd375628224c1062087106608323410c617a30ee28227413fa08234da288e8c11c5f625860082f1415c61fff0eb3b31a42b1a0969043eb1d65ed220bf90afc82b9c2dce16c57be28224c14461581047187ea43d0e1d870bd5879ac3db6179b0b74858c410c61eb921fd7d096178a0ae30fff875552f8a1d6766348563412d2087d63ac82fe42bf20ae70b7385b15ef8a089305968288c11c61e8704c385eac10d6175b047585c6c15b64985068485f2416c1f7c58bc385eac3d0e673ccbe2c300415c6edc50ba9b8f142f560bab0fbd8a2443ec60b870ab58346c18e21fb11f2b87d05e589e3c586008286c3d0e0c710fd887d8c3e82087d79627b7161802eac5063887ec43e82d5c4dae2da064596dd5c586008efc52389e5c58600859c415c616890669bab1418e21fb10fa0a47142f561f7b144882c341862df44c8e2c3005a4a21581043ebda43038b0ae30fbd85e1c5122089304968308c9e5e166cc762e5b1416a20d2d5d62859b32d8b097b0ebd85eac14d61f7b0ac3a5183758b15ad7562b2b1418e1eac5850d8aecd7e89cac58fd8820c5e58b0c011df8b4943a58b0c0105e287ffc3bf20ae7160d87544de39bcc5857182e9459661fdb061d828ec2f560a6b0f3587dec2c0e17870ac387c1d392184c585d287f6c10760c3b051d85eac10d60a6b0f3587dec2c0e178705038561c3e0ee34504718955c7b45bf45ef4882b8bbe8b0ae31dd18b2cc3ec60a6b0f43833ac3e3617db04238a4842f561dc50449a69443ef61dfd4da2c2db42e0e1e4705218214c2e0628a6d9a2c2f142db20d2905b478d1616da0ae305d28b2cc18760a3b0535879ac2b0e1f070471a2444112615a31ef88f68b2a8b0bff0bff87ffc2dfe177f043a8785b728b0b6d057182ffc2ffe1fff7122824741a3a0b1d0b8987c4c3b4e17a70aeb82f5c3e1e161f0f2f87efc2dfe17ed0bbf8785c2fa60c491cd08341c2f560bab0fbdaa9142e9e9c61063b894842c9a3798d522d0ca4bd720c7705efa7d242df2379b4cd8789162ffe1fff5a30a8415f30a938552c2a3615870a17d36422a511413ee16ef415887e3b288b1fff7c22a61143caeb0450ef37e1163ffe1697582285d9b308b82b144588265d6089c84586878217d0562154ed822c3005570abf8504c0a3de52b0a0aa10582a0e137f0b0c0105b6bae142f4a16650f32825943c4e0a570afb833bc3f3e095f046f82204103a161d062787935f661eb85c158b0f63570be3856858a7184189e8f792054a5613270bb4c97ac278e162aee9c61049b70e17db0a0c00c1c2c24c5eb0aa58546c285f4ded09ed85864082a05056217c6c6c2c2ffdab09f5858bff85c3d7df1d5858b47a1be32b0b17f741588293b4b0b0b6d0b8e87c758561f98585ff85ffc3ffe09694d4285e943c4e0d27052b8795c2bee0cef0b7787e7c10be0a5f05af8237c19be1de70be9bea156d0a0ca17b42c7934565db68585e287add8eb215f90537821f42c9a6402fd42c5be4120adad90f5b66a161802167105ff85ffc3ffe908506408768413e215f1046382b1c2b8e0c27049385a9c2b4e0ba704338799ceab217d304f582fac2fd617ab0f35855ac3ef6178705bd8221c552268af052685c9d9db216f90482b08242d8d908585ff87ffdca0acd054d828259c16ce17670f738279c2bce0817060b8585c122e0b170fa397ae417ce9c710fff85be4120ac2090eb366c1616da0ae305ffab4143e3a0cc305618344c162616370ff6828742c261e130eff875541a0a087d60386b417ebf289b0e682c5ffc19fe170f060f82efc7f766b14f282c5ffc3ffe) (ReplayFast.packedGroup 6 0xc017a3a85eac13d6159b0fed825ec3d0e09e9047187d8c604e08fb0b7d821ac2ad60bdb04b5a8a53e8eb0ae305ff82eac3bb61f7b683ab6b642b1a1ebf06969dced0e2af3690ac38761c14260a6b0f35b1853a0eb0bc505b682ffc17f215f90bd785dbd66d208e30fb18788ce2b1afb58b3882ffc1262f9957c4a857fc3bfe1fa70beb82a3c2d1e0d1f0eaf82d7c14fe0aff0fb8a6ad42f6a15b562dab26d42ce217d917e3831c410e208090604ab6d42f560bab48ca6b6d6180209eb0acd87f6c2e2209e905d282b043ab23caae2daf26d5fe621f7b0b7d85eac2ad60a1b04b5b4a43936b0bc505ff8925d956a1df90bd78b06d706a0a1b0b0d8786c1a3617ab0435829ac2ad60aeb069d856ec10f61f7b0bc385c6c2c8e1deb061d875ec170e1675631a66ad7c48a2d2f04ecbfa53956b0bff04b4a72d42fbe8051139d82a843b4a16a5169785eac3ef665cb3e65672d6162a8b35069e9a06417a60bcb0be5820ac160a0a330f1985ccc2d66167305998bdcc15c680b5129082eac18d6096b0bd5829ac2ad61e87042385bec6af180b5853882ffc3be2ab610bb887d8c11c6673d0bd18768c2ede502f0bd7becd43bb20a2f0564a8f83f66b0bff5ca289a5c2b6a8de1606aa8f84145d8b3585ffb7f542f5e160572caae0d5926a252105d5831ac2f560a6b058d8301c3d0e085b35a582c4412220b6d0eaa87544108a0d0949308a484165a1da3120987d8c3b3a17fce49acb06c1436161b0f0d8346c2f56086b0535855ac15d60d3b0add821ec3ef617870b8d8591c3bd60c3b0ebd82e1c2cea45990adab18d62ce21f710ea882115c46a0d110684821b45242c4350ed1820c43ec629f10b86788d62ce20ba5561a878245242c4350b888271410620810d61ac2db415c6166d13d5856b42f460893044e8d69d6ec9c43584368a4843b46088cdc1ac5d441246a8351290a6f53506b0b6d05d585eac14360bbb0ffd87a1c3f62538528f3877742cfa179d152977f5612720bd30582b575537aa252105d585eac14361e3b05dd825ec16a20d2d76ea87ec43c1a166ccdeac2b8c16a20d2d55b0831c4ee760a1b0f0d85eac14d617870ebd859b42b5a089322138308c2ec5edd58eaa82d441a5a1ef50b7a8588c15c9d5d585ff87afc3acad2555ca289a5c2b6a8ad50bb783004186208637b6a821c414360d1b0bd5855ac2eb61edb069d856ec10f60b870b1c859d4ce7a43fb06468570453e1f6d584908948417561fab0b3585eac10d61e6b0f4382cec18f61dbb339e859d453e20c8cc56ac59c415c6b3551607b035412422521048882eac3f560c6b0b35825ac2f56086b0535879ac2ad60a1b04bd87a1c16760c7b0423876ec2df6167545aa87ec418120a090b36856b41126b7653e138a7c4d70e17a306467035716aa0871050d8586c3c3617ab0435829ac17561f9b0b4d8596c3bd60c3b1da582c9418020b6d0eb085c442b0237231fb685a6414ba7b62c5aac7f441062dd54d9aac2f143db20ac95d2a8bdcc2c421fd30419833cc77fddd5585b6aa5544a4209b1048882eac18d635230bd5829ac16361e8705228342452421da31d7187d8c173a1762d4aac3005e2aa3bf1050d7c55618020c71432a82c943ac23bf10b3882db413d60a9b052d825ec3d0e17110504859b479560b0d0f2c87d8c2ec6169905ce858a30cab0c0118658560374ab080136718b2dc45cee395069482c043cc2095118547495610020bc505ff833643e4a1dd904ec828bc165e0ac904c29b38dcf2a0cd1642a830c42ede0d290bb4833cc15e60833051987f4c11662f7370b0b8e541601c85585ffbacc5c52a0bc50694835142ed20cf30579820cc1466170b0685875e43e466b4b2201894842ec60c710f6185e441571e7958400a0e541a521769067982bcc10660a330fe9822cc5ee6e1610580b8e55d6628195043878e562d6a26970ef287653072b0bff0bb7bd654143617ab0bad87b6c2c720863047c7d65610e21fb105e085e44de59e5959c808b95c2f0eca9104237e65617fe1fff0bb38279c3bce0c170f0b8245c162e17d30582ba253232bd4950bcd879ac1236d290c0cadad2c4a41fe958bd582eac15d6ce9504389a00c3c35ce958600859c5b52a1e1b7528829ac3bd61d7b0ab6878243e220ac1040876a5618021671063888ac410120b7b0ac0879ac15820beb0f8878a561862176ed14ac560418021671057185b043f520ba90b88858243c120ba50b368334c3b89d49586008cbcc13d1e49585ff87ffc3fae15677c4ac20e410eab944ec4ade264bc12b944f44af8055482aa915684a9e264bc12ced8e84afdc54154ac7150611824b411c609870ac3821ac14d616470ebd9903c3f06156cfb8aee51410ea09b505dabda45f62ac7158696a1c56ff6e773afd8ac59c416da0ae30fff8284c1846092d047187a1c130e15870bd5821ac14d61f7b0efda07142c8e0c3b0fb887914174a08530ac1827f4113a5ab7748a8759d98d2f9155644ba223f22b0c010ac08fc2c1982093cf48ac2d45cb89a915857185ffc3ffe15a7050b90a64d62a1db549c2bda444cf2c7091b53b285414260c23047187a1c2b0e1d8759b485eac14d61e6b0eedb18561876179b04f4859c43ee21e4505d2881ec3b89ca158b3882db415c608933b9d8768c2b0e1d870535879ac187617070bcd857a43ee2941505d28271411a6212b052e8290b282b0b2515a58a32b482b087d144887ef43ef617ab04bdaa05485329384d40acdc85fccacc290421821d4136a8ec568587805750caa9656cf2ae515d7ca087d1448826f43b0693850fbd823ec19f617ab0435829ac3fb61747042382e943c8a0ae3044999b5c5a55ebe58b3885ffc3ffea3e5050ba4e143b6a0ca17cf2ac99347cb09b55932879142ce20ae352f28768dd58a08930bc385eac12f609090604859b4161a1fb0d2f2c59c43ec609093fdb7e7965f8e0c090638767963ffe0aa514a89e264853208390aec82f643fb2096705b38579c2c2e0d170fa38339c11cee9654772826d4135a21d6c772c2b8c3ffe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x95f57c4a823fc134e16d705878207c18be1dbf1fdd87eddb5b20bf90afc856bc3ade084513d3acda47f4e159b0ecd82e6c2f56086b053587dec15b61647061da77d6174a16c504498288c16c679590bbc828247e7195f585ff85ffc2c9a1f7ee2fac2ffc2ffe99f50fbf85b35fde999f58bffafbd5f12a0c1f05dfa2964169ae894e8faefcc523eb16cd6858787d617fe1fff0b47be2542ecdfef585e9b3bd37deb17ff447a8297b3deb17890bff87ffda8c1cef585ff85ffdd5ea177f0fbf833fc3dae170f060f8297c177e429949c283415d129eaf585ffb6255c92ae175447aa43d42df216a55ca2a5514412edcf57c4a859fd99e9dcf58fffbe6543ace70596614733d617fef895139d857fc3f4e17d7054785a3c1a3e0b1f0eaf82bfd91ea0a770482a72d43e9dc8f58682afcc311eb0bff0fff82d7df12a1de6c87ac2ffc3ffedf750bb38279c182e1e174f3a77dd617fef8950aff87e9c2fae0a8f0b478347c163e1d5f053f859fc15fe16ff48babb5d414eebf3104b485f644cf216a105d5825ac2fbe17ab0ab587a1c2df6ff31683ab6b642b1a773b0f5f7b5d6178a0bff0498832844a421f4f05d5831ad956a09f90efc85eac14d6176f0bd78286c19b61fdb0423b45d43aa208455c98745d616226b4ac8baebed5fce9e17585ff87ffc3bfef895058b7f9d617fe1fff773aa79d7d12a0916f73ac2ffdf12a15ff0fd385f5c151e0d1f0eaf829fc14eebf3104b485f65728a273b0b3887dc5b6d2) (ReplayFast.packedGroup 3 0x810d49c270c362ffe860d04b4824152a1a08ff04d385b5c161e081f062f876fdb5b21fb6ca86c2ffc412ef90d7c4ab23d414edf90d8fffa183412ce0b670f738579c1a2e1f476d6c8759b621b17ff0fffbf834142e9ef50b26bfbd3021bcc2948fa7f8374c1ace0d49c2a7bd5f12ad1f57f7a738370c1aa60d4b06825a53deaba0ccb06c5ffdc92a1ed6d306c5ffdc3ea170ec306c5ffdc2ea0cfedd06c59c4178a0ae30bffafbd514b2cef50f46a40341942267905d5831ac12d617ab0535855ac19b61fdb0f438291c108e16fb1ceca57d5f12a2397047f8269c2dae0b0f040f8317c3b7e0bbf0fdbb6b6417f215f90ad7875bc108a9df4c806f17d59dea1e8d0b3882f1415c617ff5f7a833c415e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdb0d0ad28769452a24299677a825a538c26e9d05ffb6c342b4a1da514a890a659dea09694e30be2545b4ddb0dd306ae5152a8afe65588685be43d4a09a5677a87a35861a) (ReplayFast.packedGroup 0 0x3ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| pos 60 ||| pos 66 ||| neg 78 ||| neg 96 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 78 ||| neg 96 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.pinC 12 1 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨(m.pinC 31 0 (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 50] (by decide)), ⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [33, 45, 53] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 34] (by decide)), ⟨(m.upC 42 1 [40, 46, 58] (by decide)), (m.upC 42 1 [40, 46, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 35] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [49, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [62, 50, 42] (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 51] (by decide)), ⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), ⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 57] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 2 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩, ⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 0 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩, ⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 21 0 2 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 3 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 43 0 0 (by decide))⟩, ⟨(m.bitC 43 0 1 (by decide)), ⟨(m.bitC 43 0 3 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 49 0 3 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 3 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 5 1 2 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 4 (by decide)), (m.bitC 14 1 0 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 17 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 3 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩, ⟨(m.bitC 22 1 2 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 25 1 2 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 1 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 41 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 49 1 2 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩, ⟨(m.bitC 50 1 1 (by decide)), ⟨(m.bitC 50 1 2 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 4 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 57 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 3 (by decide)), (m.bitC 61 1 4 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 52 1 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 78 ||| neg 96 ||| neg 107 ||| neg 124)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = false) (b78 : f 78 = true) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 132, 157, 193, 215, 249] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| pos 66 ||| neg 78 ||| neg 96 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 120 ||| 2 ^ 132 ||| 2 ^ 157 ||| 2 ^ 193 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h157 : (2 ^ 157 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h120, h132, h157, h193, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 157/2=78 by decide, show 157%2=1 by decide] at ek; simp [b78] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b78 : assign p 78 = true := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b38 b60 b66 b78 b96 b107 b124
