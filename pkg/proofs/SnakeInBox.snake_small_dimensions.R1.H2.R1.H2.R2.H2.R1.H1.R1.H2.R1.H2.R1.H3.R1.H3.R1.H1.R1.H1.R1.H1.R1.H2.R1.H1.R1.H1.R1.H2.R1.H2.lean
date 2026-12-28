import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))) (.fork (leaf 13087334531) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))) (.fork (leaf 24740957888517) (.fork (leaf 81000833945388945089052676) (leaf 95118293049477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 119690002524450360552145028)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 25840603750407) (leaf 43433863667727)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 31337759301653)))) (.fork (.fork (leaf 18143619768329) (.fork (leaf 31337759301641) (leaf 18143619751945))) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824393) (.fork (leaf 97318121808009) (leaf 128104984289445)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 1466419) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992909299906)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 44535120437257) (.fork (leaf 57729259970569) (leaf 48933703852041)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132727140421)))))) (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232238784583))))) (.fork (.fork (.fork (leaf 52232238784527) (leaf 61028197556295)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644899552838074382) (leaf 131405666967751)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (leaf 131405532717255) (.fork (leaf 122609439694991) (leaf 139639713752531290929283214))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843418185)))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641470487) (leaf 65426781003847))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493337))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15369789603) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 1974385) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4276487)) (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4342047) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4358455) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4325717) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4342103) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227433)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4473253) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4489693) (.fork (leaf 4522463) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 1138747))) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 117657408552976)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1204331))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 10939990040) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 15771828248) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1532067) (leaf 13422362659)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794211)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 11677884462) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13690830915)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 942147))) (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698512460))) (.fork (leaf 13691150412) (.fork (leaf 14698594390) (leaf 123159664394326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732)))))) (.fork (.fork (.fork (.fork (leaf 38521847846) (leaf 38924746820)) (.fork (leaf 39058980934) (.fork (leaf 39730249820) (leaf 39864483934)))) (.fork (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 5046837))) (.fork (leaf 5128759) (.fork (leaf 5128809) (leaf 42149421623))))) (.fork (.fork (.fork (leaf 5210739) (leaf 42820592185)) (.fork (leaf 5227125) (.fork (leaf 42954826297) (leaf 5292669)))) (.fork (.fork (leaf 43491762747) (.fork (leaf 5309055) (leaf 43625996859))) (.fork (leaf 5325441) (.fork (leaf 5374599) (leaf 44162933309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5390985) (leaf 44297167421)) (.fork (leaf 5407371) (.fork (leaf 44431401533) (leaf 44834103871)))) (.fork (.fork (leaf 5472915) (.fork (leaf 44968337983) (leaf 5489301))) (.fork (leaf 45102572095) (.fork (leaf 5505687) (leaf 5554845))))) (.fork (.fork (.fork (leaf 5571231) (leaf 5587617)) (.fork (leaf 5636775) (.fork (leaf 5653161) (leaf 5669547)))) (.fork (.fork (leaf 46981849669) (.fork (leaf 5735091) (leaf 47116083781))) (.fork (leaf 5751477) (.fork (leaf 47250317893) (leaf 47787254343)))))) (.fork (.fork (.fork (.fork (leaf 5833407) (leaf 47921488455)) (.fork (leaf 5849793) (.fork (leaf 5915337) (leaf 5931723)))) (.fork (.fork (leaf 5997267) (.fork (leaf 6013653) (leaf 6079197))) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513))))) (.fork (.fork (.fork (leaf 6243057) (leaf 51277341265)) (.fork (leaf 6259443) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 6423303) (.fork (leaf 6505233) (leaf 6431319))) (.fork (leaf 6513241) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf30f798272c2f961e8b064c859c43c8208589694c200419e21d9d0eae87a6c2b360b9b047987bcc17e60a8b0bc5877cc47e227b11e14c29c42ce234298fc88a824101138298f818a0a6132615db057985f2c18b237c98fe287e924f931fa50bff822942c8631c891e4c5ffc19060ac296e4cbc0416c6176892e4c767414a62ab10bff4c7263b3a17ff0b6c87f2c105608f305798756c13b6099b05618b326132634c98f6e87572499317f50aba4e3263b3a0a530f6e8248c4e921d5297a4c590c6e931d630b5949d263f4a17ff04528590c158616d90ead823cc3f9525498eb18f022729317ff0f2185834138521498400833c43b3a17ff11f889ec414e216711304823cc10d61e9b0fed87574471215db0eed82f6c15e61ef30af9824ec2f56156b168448e2610021d9d052985ffc3d2609930f6e8777412461d530b218758c1586175b0f79825ac116a17350b068348411a92489841d8754a71131d9d052985ffc3b16178b0fc5823cc3de60bf30ead8276c2b36163b13584b4266ee208090ee88274413021d411084c22d42e6a160d046a4d8262e461d5c9304c200472e22a0984e883144130122098acc85b6278130d230ea94b0262ffe2cf106218e02614a617ff054587a2c2b1608f30f7982fcc3fb6175b0bed8ebc247e30cf10fd2823243e92080892f8c294c2ffe1d8b0fc5823cc17e61d5b04ed858ec75e30ac31578c7a4c132615631e78c5b4c3aa52cf18ece82a2c69a21d9d0ac58d2c417e61edd0bed8264a6ee30cf10fd28294c2ffe0d09058485b94114a1d5304918d44272e308010ece85ffc1516166b04ed87a4c132628710f79829ac2b361d5d0eee822d42e6a160d1fe84a1c619e21fa50bc582024119237b18fc8859c24f6308010bd083184130133b18ece8294c2ffe1f730b79877cc11e61ef305f98756c13b60c3b05cd89ac613261d5d1558c7b74124622b185618f2c62c861d529658ce58419a534b18ece8294c2ffe0a8b0f458562c11e61ef305f987a6c3fb6175b0bed87574158609930b21894c612461d529c98c7bcc2b352931867887e9414a61d8b0fed820243aa608c90be28229414e216e50f4587bcc2f552431847987bcc3d361fdb1018c5d6c6ac13fd186908bf46159a08d49be8c2e74127a3dd09de8c262c57a315f30ab54cf463aba23d18b918264a7ba31d3d04994b7462cb20a989ae8c7e9455a217fe9ce8c2e741132087d048c48746100216f305658d984130126d18ab68322275a31f9104044ab46107216d69968c7bcc3bb522d18b29823b42c660b749a68c757411e61e9a9c68c22943aa528d185618c34659221dda9068c5d8c3ab93f51840085bcc3d1609810be8831c256a31e950eae4cd46195a16610f4989544183135518af985b2a4aa316cb0af982f6a52a32e510aed4c54611e609da90a8c276c7ca308f305554b94615e60c1a9b28c25f42e3126518ec1824ca74a30b95056a832d264a30acb040c489463d7617fb0b044b1462b3a08ed1248491463d761efa9c28c594c3e7616bb045d87aec3f4e0a171f088984277230b9d0bde82ef410e523918b29877ec100e08bb05dd85b1c3f4e1e17068a85674133a08ed108849a463e6a3a918bad87bcc12d532918eae88a46110615c29e48c30642ed12c918f7985d6a692334c10b0449246123a0cd29c48c2bc42ca617fb04e38319c142e26110b04826743a920b1d068a8f4463c660cd29688c271c1a2935118f8185f4a4a231f35040c8a4463ad60bf30f65484463f660cd29f08c267411da3611858e8334a4c230c67050b8d8042b39321185ce8259c17ce0cdd1a08c7e4c2f7a0c529c08c7e9414a617ff11e08ee842b852fe18579820ac19b127e18aac854f43cb12be18acd8cf863de60c3a91f0c22ec3f4d3de1860087e9c738208bb0ab085d8464c131e1848e8550c10193ee185298594c2ffe17830b21820343aa6091d05698334a59c31d9d052985ffc3ee6276116d04c3863b3a0a530bff8762c6542276184798240c1a062c4099b0c2e74107a1e3d06294b586114a0cd89ab0c8f0444c1256186988e586174a0b4894b0c200468020cf090b0c7bcc2de53e6194108214a5cc317b504da4d9863f5208189330c2aec10cd3a61855d8251a54c308bb1930c7cec2f0122618ece8294c50c20d0315d089f043aa528618fd28767414a617ff0b618270c12063ba18b398754a57431d9d052985ffc1a063d2096d0c7e943b3a0a530bff87dcc2de61df3047987bcc17e61d5b061d82e6c4e4132a18fd28767414a617ff0ec585e2c3f1608f30f7982fcc3ab6159b0b1d89c8647821d530b3989f0413863d218621875725a432821068c4d4861a3a0ced0b044e48615e20ac90f648582242431dfb0bfd822ec3d7615e704b38a08418a53221857d87bec11761ebb040b8319c7043360104ce4a086173a0c030bfe833727f830cf1052985fc43aa527c18fd285ffc2ce61f030ae148f063f4a17ff05398590c138525c18fa885e0273830b9d0fd38319c11761ebb0f9d8599c3df60a87066e823c42ffa3f410f8c4b30615e60b5a9a60c22ec3bf524c184c08e30617360bf30ef94c30611e609db0f494fd0618020b9d04f4821f42f0209c1044c4cd063d12159c91a0c7ff43e313d41845d87aec3e761efb1ca0c5e042e621f7098a0c30043df60a871d20823c4138209189d20c30042d761efb0bc082cc43ee12c418ead85b0a6883163d048c491063f4a17ff0bc2827f4183120418fd282f142d0a16e49bc0c30042d761efb0fb8823c416623d818ba885e025b030af1044385a1c117615bb0efd827ec2c1209310fb84da063f4a17ff041c8236255031fa504528bc0245031fa5052985ffc187227010ae28754c2f320c9904528dc025e0317ff1b80c590c3db127018fd285ffc2d061fc5052c48c062dd217809e80c76742ffe1ed906218757452030c83052c4c4063f4a0d250632874e42b71360192008594a4c030c010b5d8291c2a8e17810b9c85d443cf134019400826024803157305b98334a500316f30f7985e2c1011) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b048682fcc3dd616f498dac33c42ffe1d8b0ba587f2c10123f351ebc82b0c6a32175b0424857443de62a810b6c85da415962c949f9ac33c43f4a21350b7285eac3de61e8b05658776c14e21e9304248b7242db20999060c484d619e217ff0fff856642db208490f08829c43d161ef30af58d0d63d06090c921ac33c43f4a0a530bff8264c13b615db0eed85f6c4c0a08f3057987bcc17e61d8b0fe587f6c183617ab0bad8562c14e21f91040487c94109216e51a6a8754c2c86220905614d35647720a52926ac294c2ffe255504c98276c2bb61ddb047982bcc3de61fdb060d85d6c2b8623c11ddc8754a4aab0cf105298348c692a3055047982a2c3ab609db053888f043d261d530b1d82fcc3f1624558404857443ba23e24982ac33c43f4a0a530bff8762c2e961fcb0fed820243aa61f250b2188f042eb61f5b0f79857cc3d160acb0eed87eac14e21e930b72821245b9216d9164ac7a6418313495867887e9414a62515047987f6c3aa608a511e085d6c3eb61ef30af987a2c3f561671068485b924a2b0a8b1bd84e45610022ce104c04c4562e1a086e908ac76742f3a1f9d042e8317414ba2c0516788cec414e216711d328eb9410020cf1058085f4417a227a506848c794132609db0aed8776c11e60af30f7987f6c127617ab1bb84c7963b3a09230f6e890947af23e250f494eb9610020cf104c08af142dc21ee104f0857844f921723052985ffc3ffe099304ed8576c3bb608f3057987bcc3d361fdb0675857ac2eb622610ea987c0c15861e430486825b43ce93a658ece85ffc3ffe1ddd04ee8efe413261ddb0f79857ac2eb60ac30f21856543d2a090c93d2c2004160209d114e24ce963d7617fb1c904f6963e7616bb045d87aec3f4e0a171c104c6962b8a1db890d2c200419e21fa51678829c42ce20b910aa08a7143e4a08490ae88774446f23f249452c264c4f923a589052cc9643aa53f258bff8a894124624250f498f8942c860ac30ead85d6c11e61ef30ba587f2c15960c1916e44f89614a61d5305f1820ec744b0af30f6d4a8961002099317e285f6c2a820bf31c224909613b61ddb047987bcc3fb6175b12e44bf1613261fdd0aed82bcc3f352bc586788c1145b8a1ff119424b716438a0c5104008dde4130129c586788e224101121c58400833c43f4a314504c08f31417e21f491678859c2798b0cf10fd28294c47a209db0bed823cc17e60d0b0ba587f2c10d6158b0b38831c42aca08c911228331465d125458bff822d4752215c298a2c7dcc19e608f3057982a2c2cd609db06358fc1418e122458fd285f6c6f0a0bf30b328e1162b1616709422c2bcc19d530458bff8583472923a91045a4de163bb60bdb0bed87bcc2be60bf30bad85b2c2ad6158b1ca485cd418e20911046a8da0459f21fd10bb482ca466a132858400833c4676238891678885242dc21ee104f089f246e093f058b9a8bf443d2537059dbc8294c2ffe1fdb1c648e0a43aa53d059a82884e463913505852985ffc2c862ba11882caf843aa521058fe587a6c574216d89b02c23cc3ab5260584ed85f6c11e60bf30ec58562c4ff12c058400833c42d020c91054885fc42aee0b771b6c4bfe64be2380913fcc8fc42ce13bf98ece85ffc3bba09dd1efcc264c5bf330d10ae14d7e611e609db0bc68264a53f31e930ede8276c11e60c5a977cc32ec157608fa937cc21e411093af984ca8260255f30bd1117c4cbe617c61e92917cc5f4417c53cf98b9187f7259f308010fd28238c159a0a710638859942a823c911b404dde676f21f7293bcc23cc15153b7984798ade613b623d099bcc788419b12379864185ffa7af31fa50bff822942c860ac30ead87d6c11e615f30ec587eac47e216e49d3cc5f1410112a7985918754a64f31fff060d8226c16da084c9a3cc594c3bf60807045d82eec122e1e171b008334c11da09329ddcc294c2da615d30fc648ee617a61f8c9edcc294c2ffe1d8b0fc5823cc17e61d5b04ed858ec158609930b218274c3aa52ab9844482132657315d1040448ae62c1217810bfd87aec2d7524b99b008345271731fa50b3287d2447e20b8b057982c2c105609111b404ace63f8a16e4999cc33c43f4a1f25043282024161217d29c9cc5a0c2ffd293986218e0e442731d9d052987a4c132609bd0ab182b643f96082b047982bcc66b2083b1e784e0e63f4a0a530bff8276c3bb608f30f7987f2c3fb6175b0b6c82b0c114a2dd98b418754a6bb30a530fb985bcc11e61ef304ed8cd6418762af09b6ccb02418e126d98ece8a364197a1e9304ed85f6c11e60bf30ec58562c41b128d992f88e02441b323f105384fd663aa615630b594dd66189216e493acc7e4476b3098104e88202266b31d9d0bff8756c13b60ac3065e87a4a72b31d9d052985ffc44b20ac3065e87e0c3d263a598ea98276c64b308f30fed4896614a61d5b0bad823cc3de61fdb0eed8754c2ac61e929fccc21242db12f9984c087744172208089dccc20043b3a0a530bff8248c3dba1ddd05ee8e2644f6235191e8c826041a4217350b35825ac2ad608f30f79857cc3fb6175b05ed8ac6271330a530bff87dcc2de608f30f798756c13b60c3b158cc2b0c66331e9305998754a7a33080105008f7a26a330a530bff8906411e61d8b0fed88fc43aa60a710f458562c3de60bf30bad85f6c15860b330f494906614a617ff05458756c13b60a71056187a4c47e20b330fc58754c17e6163a9ef4c294c2ffe266913b48cba411e6166b0ead8276c116a1735056187a4c2c1a2da89974c33c43f4a17ff0ec5821ac47e208090624877442dca17ab0f79825ac421127698fd28294c2ffe08c905c8859c415161e8b047987bcc3fb617ab0bad8754c2dca0cb30561499a619e21fa50ab28a1a41a1217090b3885d042d160af30ff94a1a614a617ff1c5482b0c2b86160d10d4823cc2cd609db0b9a87a4c5b530acd0599823543aa60c6b0579820ea43530cf105298762c10d6095b04048250c3ba20b33046a87a4c2e6a2bd105ed4e2a610021d5b05ad85d6c11e6) (ReplayFast.packedGroup 6 0x1e890b1e82de258c70c01057882e743f920829061485a3c2c2617050ea385d1c11761ebb0f23898443d121e7896d1c2bb4492135a38fd28294c2ffe0a731dd04c68e11e6153a90d1c5ffc3c1a1e83064a895124d471f19045d8221a554708e90aec4ca8e5bb20ac29151c274413013ca38fd2830e42ffd34a3845a8ef442ce138a38af98262a514717d106288a58241471e030f8c4fc8e3f2208709791c294c2ffe1d530b418848a56470cf10fed858ec11e60bf3042587e2c101223f10fc88322242470d2312664f88e10c20ba117068d76413013a238ae3834525447161d06694c88e12260c849111cb14413393c23852985ffc3ab60b5b047982bcc3fb6093b0ea98bf0e2d0633429be1c594c18a6085304198cf0e2b660cd291e1c9c043aa53dc38eed87a4a5b871d5b05ad823cc15e60b6b0675856d47c853ec3845d8791a5d871e790abc826a414c53ac38600832ec128e17810b6082b043cf134c38ef4877542b4138c384318260c126530c3868a8269419a53f438b29876243d3a1e2512484ed0e3b52085505e04cd0e3f4a165305698348c3f8a0cd30be98a50e123a1e6d0f4e4850e15da0cd29f21c32542ce92e438fee85e6c3f3608f3057987f6c16b622b09e21c3004173a17ff0ba185aec3df60a870aa385d9c2f021ea90ba88226473a2091905b88780c140a0c3d0ebc4960e3d0615c29cc1c5d542e69298385788de043d7617fb06338285c2c123601068e8267265070afb045d8751a79070c0116c087dc412320afb0f548a982610708ed06694820e135a0a1d0f988dc0e64421f709381ce40c10013b0384008767414a61fcb0f4d8757457420b031c81ccde42db129038ece8294c2ffe0903068182b0a6c07172305264980e18321ef305654a80e2b86175b0f798776c47a12c0384b383372680717ff13488570a700708991ce88280c19b920038fff85d6c11b61ef305f9825ac3bd63dfc99fec5ba4135209189efec5cd412192dfd8400833c43f4a1d9d052985ffc467a16650ab28e2f454fa0a810b7087b8413c21e571dbe8c3f42f3a1edd0f818a29261fb0a531082823cc13b609930b698f41276fb17ff13a48c5f4420a08f30ead8276c1586099306918d41262fb0a5315bc823cc3fb61d531c648a0a274fb1ffd066e4a9f63b3a23f10ec585e2c3f1608f30f7982fcc3ab609db0acd858ec3d26099315de87e744b912bbd8ece8294c537a09030b698754c2ac60bd70eae4a6f63b3a0a530bff8f5e415860d031e0449af6123a099c9d5ec2bc42ca61ea504d28582419a6080705dd8785a717b08010ece85ffc3b920bc90f4b87c04717223f10f218bf841715233d840087674627a09010f808297412ba29cc989ec767414a617ff1c6e887744fba275d068182c0c3f3a165d05618edb43ab6175b047987bcc3d160a710b3882e44755927dd8400833c42ffe1ee104f08795c2c020b01108a8a734188628d1109c4877610020cf10ece8294c2ffe090313ae87b8413c21601058088454527229cc9c6ec20043b3a0b1506808220418ba1e5d192649d7610020cf10bff8b02414e216711ece82e442f22090906848845476da0c431aec8260412420d2114fc8558c50ba251504798d17614a617ff0fed8b76250bb17ff19ac82b0c11e60b5b0bad82bcc3de60b4b10e882aa47d393d9d85298cfb4523a329d18a68f5e43aa60d231c564fa762ffe1e9b15d08296415862a9d966085f2a653b0801067887e943b3a17ff04328df247b7239591c4c820244f4a08490ae88774413021e990ea08fc946a0a1d5d05618d8143d35291d91bc856647c39211d8f5c8264a7c3b0cf10fd28767414a617ff18a68c7b411e61d8b0fe587a6c2a7608090eae8ae843e4a0849052485a0c3db21d5304de85aca67db17ff10b68abb4629a31ed04798eab43e062b6c98f6c7e9414a60bab04ed85b94132608a51e784abb610021d9d05298774c56da08f304ed8264c3dba350506288edb46bb221390b108260276db3d2d17064adb619e21d9d05298762c3fb63aad04048754c2f3a084913e4485b610020cf10ece88eb47b72080904e8821242ba21dd113a48beb411e61f731d56826042f3a1d4110d24beb614a609db19ac87a4c132609d31f1248eb63f4a0a5318a68f5e43aa638ad04918eab411e60bab19ac85b943e4a29c49d56c33c43f4a1d8b0fe587a6c10122ba10f928fe62715b1fa504c98276c2bb61ddb047982bcc3de61d8b049d85eac667216e49e96c20043b3a0a530bff87c041102382d04818340c2aa60ac30ead85d6c11e61ef30b6d87a2c3bb60a71157c87a4a705b08010ece8757458121e9b04cd829c411e60af3049085f4417a2162104ed820ac3db62a81197c4a73610021d9d1da682c54699a08010ece832043cae1d5d160487a6c6bf216709a66c335c5c1924cd85298264c13b615db047982bcc5e9b1fdb049d85f4c3aa53b4d866b8c932569b1e4704a3822ec15761dfb040b87b1c724224b894a6c24cc19a5314d867887e943fb6163b047982fcc17561f8b137a4c93610020cf10ece8294c7b1a0a810f70827843cae1d5d13e487a6c2b3608f30f798276c1876238d9e048264a7b1b0801067887e943b3a17ff170685c54701a17350b35825ac2ad61d6b047987bcc2be60bf30ec585d2c3f9616db0bd585d6c13160bdb0f65829c42ce21e930fc8820243e4a15d10ee8821242dca0be30b218b72415860b99060c4b83610021d9d052985ffc13021f7319d8823cc12060d031206c756c1585380d840087e943b3a0a530b8a87c54112a156f126a890d46dea0d23128a823cc3fb61d530452887d463eb17c50b72487d62f561ef30f458dec26deb0d23157a49bd610121f250b724abd619e20a531bba8754c3fb6163b047982fcc151609db0fc5829c448aa1e929bbac7e942ffe08a50b21833c43f4a0a530bff8c6d411e60a8b066582eac13d61d5b04ed829c42dca0ac30f4985ccc16c61d630f4182e642b320c191bda87bcc2f160c2b109a820226f6b0cf10fff8322c119616310bb48212419b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff0fb2831943cca29bb047987dcc10161d8b0b2587f2c123616db0fed820245cf61e6b0ab582bcc2be6093b04c587ec418a209810baa858442e421e4904b482fb43aba1d530af18320c194615cd0f4685f4a5cf708010600876742ffe37db04c087e0418a209950bc087ec42e6a0cbb0b5d87a2c3caa0b55055d87aec3de61d5d0ebd85c9c142e175b0641822447dc20ac294ddc200419e21d9d0bff8782c15161d4b05e5859ac3ab61fb1062885f846bb61ef30bc58252c18560c3b04048df6c13020cf305798346c78761d5d064187a5415860c590b9a87d643caa1e4904f687a743f4e08bb0abd82c9c102e08911f704f0ee3b3a0a530bce82d54155217351380856343aa60bed0f664df6e3b3a17550b0885cd43d2a1d5d15d0825a43db135db84008767414a616f3060582c6c130217550b9a87a54171a158d0eae82aa42b9a096913808338c2e421d530b088ac8a41b70801052987ffc2fa216b104c08265466b7173504668f56e109a0a4d0f6982db24ab70a710b38877445145315b867887e943b3a0a530bff8762c3fb6153b040488fc46b461dd10f92829c43d161ef30bd585d6c2dca1fc50ea982fb42c8616b305618338c7b370c830eae4b66e65361fd69acdc76742ffe08fd1ce94a66e19e21e9b0acd823cc3de60a8b0bc58a6aa75370bf3154dc2e6c3ab9329b938d8575c17ae0cd70a9b8926e112e08d70f1b85d5c6e3627b11c608ccaa6e3732ab171549c6e19ae1757044b8f86a66370a530bff87a6c2b3608f30f798756c187623c116ec8e0427c3708d70aeb820043f4a1d9d14f582b9447e21d8b0bc587e2c11e61ef305f9859ac3ab6159b0b1d854dc7bd623eb058a85c54166923eb9fb5830da7bd71d9d052985ffc12060d030f614a7ae2a6e2eeb061b487ae18a209951a514bbae17ae0cf11eb5820243b16178b0fc5823cc3de60bf30b358756c2b36163b0f1b8fdae3b3a17ff19958d68c116a1f350ae18277456553d6b840087e942ffe1dd10f1b8eeac11e60a8b0b35829c43f620c65195585b5c79560c51199587df413360b9b057982fcc3c960d1b0f6d877cc6a56098093d5cc4ac3c913bab8f4d87f6c665632ab0b6b8f2ac12d61ef310184e6ae2bba1d5c94d5c202447e21dd105384faae76861ea9066e87ba42e313aab8b658e28c14e132ab8b1c8f72a4557175504c04f2ae100208b50f9a8bcac132a175512604c2ae13ba0abd0eae4fcae2fa209809795c7674116a1f350f4a8acae16aa1d5c9995c76742ffe0afd0fbe875726a5717550b0887924166a312b85f6856342bc615cc9715c31842f420cd705eb85d5c112e39150b6b4f0ae19e21e9b0acd82e6c11e61ef305f982a2c2f161df3040488fc44f621dd10fd84cf2e3b46093291e5c7f647b970d150b638271c11761ebb0f9d8599c150e0c01196585e0450421ea9044c4ab2e69962fd29965c3004173a1fc9041482462699717d71ba54932e192a21a3045a8d68c419732590b354fd2e11e61d8a97a5c581412f1374b857882e742ca637b31385833b413120aed0fb687a24113a248b14b98ed4c3d7609c7050b87c5c1a2a0cd304398be2c11e20afb0afd822ec177616670ff3833747722085297c5c3004173a368b066e8599c2ace08bb05dd85eec178e15e70edd8214c2f021e190b01831541781368b85ce8ee4414fa08530af3822ec3e4e16a71e198cf8a49170c0105ce820a4185221131cb182ac462661e469385c3004173a1653150587f2410520c29108982ac470661ebb06338285c2d3a2133045d8791c446609789505c30042ca623f30af38779c17ce08bb055d87aec3e76081705038251c18ce17810b4e8334454661d8891f9ca7cc6be61e39068a4d7ce180216c71a9987b1a53e7165315398768c2f46297304298b3cc3d760c67050b892442d393cf390b0830ea59e70b9d0b29833ec2e8e08a704d38259c6f020c8d066e821f43f7a0c85045882f342c3a0cd3040b822ec3f4e243294b9c2e742ca6081305098334c19ba0a171d39c7aec12cd2a738b2985ffc2e8632110fc987aec10261f67050b82c5c19a60933058682e0a6f670b9d05ae85d74174635b30fc98204c4b2626b29ad9c30042bce1de7045d82aec3e7609470bc0833447ea526b3860082e742ca60c5319b0858f44e661781066882de43c8e1547045d87aec102e0b1714a649cce2ca61f3b0b5d822ec3d760917050b8a5326a6708bb055d87cec140e36329899c22ec42671d4716b18584c2e0936338bc0833443fc21d889519c5b0416f222338ed18924278671f6d044e8d0ce191a0bcc9219c28742d393833867d85d1c160a17050b09822c25fa70c01057882e744ba6082906148b18c42260b4d05588ed8a4ba717d714e94e74e2dfa1d5c94e9c300415e22453040988d4c19da09890fb687a245ea60ba30fc98f98c3bce08bb055d87cec128e20d38bc08fd4e3b520b7897a9ced4c6ea71ebb15f149d4e13a20a709da9c2e7412ce3213066e48d4e173a26110ace87aec3f4e0cfb0ba38259c17ce3781045d87e4c10a6171705d18337410fa3b91064285874116124538b298f24c4b2626110ace8cc4c3d761fa7043382e8c17ce08bb055d8cd84102e0d1714a64964e173a165305768334c102e0a17045d87aec3c8e15e704b38337417462ae29e49c2bc4173a165305ae8284c66260ced04c482bb43eda1e8906698c84c56271ebb050b4cc4e2ca626110ace87aec3f4e3211045d8768c6227081706694844e15ee1d5104788e58c74c216fa9d09c285c57c60cd29909c3004173a16bb043d85d1c3f8e0be7190885e0410a6087d05fe85c1418aa0c7905e04af8e18ce26bc99f1c2e742ca61f7b0ea38205c2e2e08b106428334c2cfa08729f71c204c19a52ee38b79826026dc71fcb0fed8eb8e55021d529571c300415e20b9d0b2982bb43d120b790ed4858f42f0217930b5d8204c3d760a1706694ed8e5ac608bb0f2387e9c6682396296b1c7dec3a8e08b105824e58e18020b9d0fe4830a43cf13e63857882e743c8e1fa70af38567418a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8f0b044d17e3e2630e71f774e17e15f61efb0afd822ec3d760bbb0b338205c18ce1fe711d34ce7e2e4a1d5291cfc209c184e0a27045d87aec2b761667040b8319c2fce23a6974fc7e942ba20b250afc4ea7e18020af105ce858243bf617fb045d87aec16f61e470b5d85e043f920c291cb1825e42f460ad0958fc762c2f1608f30f798332c2b36359b060c4e47e187635a2948fc2eec2ace2820908fc221c150e1687045d87aec2b7608170633898442fce298e960fc33cc15e61f4a920fc250c3e060ac2940fc78242c11301f8fb985bcc3be608f30f7982fcc3ab60c3b05cd8d68c65213def9aa8830625bdf0b9d0edd8c63c1776080305fe8559c19b93eef9ee587f64539e17e915774ebbe3f4209809577c2bc43f4a1653044b8335c2eae153704eb8aadc17ae15d7056b834947ade08d71a2787eb47d4e26971ff34f5be10021fa5052982ac43d0a22af0fc0878dc4b5e33af0410859a459ae1fc10afc8e1dc2a7208f30f15824ac17560af30f79820ac2f160c3b154088fc46b462b390ea94cebe1002098104b08b6be3ee608f30505496be3b3a17ff0bd089ec4493631570ef9824d43cd20bf3139b82e6c7b3522af860082bc43f4a16530bff85e043e7616bb04dd876ec11761ebb0add82eec3c8e1fa70af385fec142e16470ab388e9c2c1217390feb8782418c217a113d88926c52c21f730b79878343c6a1f490ae8823cc3de61e0b054582f2c187617e10438876443cf2157905148768c19a60d330529878dc478529cf860082bc43f4a328f044b8335c2eae153704eb8aadc17ae15d706928d13c3d0a0ad70bc087cec2d761dbb045d87aec17761fa70af385fec142e156711d3858243fae1e091410878dc631e0a2d0f568c7dc186e0c5114cd87f446656315b13bc831c2689f0c01046b87eb44f1e0ad70bc04813e3b1608089fc7c594c7b4a2da3130849e3e15e21f3b0b5d822ec3d760afb0bfd8984411e2398f8f4485822531f37c304ce4c63e3e7616bb1ed2822ec3d7615e7050b8df0c4c21328f8600876043f02260f0f238251c11760abb0b338205c2df608670ef38fa9c474e1fa5044b8335c2eae153704eb8aadc17ae1fd706928575c11ae1e850f968fdda4c1f1fa510fb8575c112e0cd70bab854dc13ae2ab705eb834945f6e1e8505788c7dc7fce3f770f9687f5c106e1603067682e542c121eb50efd822ec104d31f785168fdda43ef1fa5164b8ff9c3cda2077044b8335c2eae153704eb8aadc1a4a0bd70aeb87e945f6e1e851fbbc200476ee3977193b8dcda76ef08010fd282f442ba2098114b087dcc11923c669cbbce1dc11e60a8b106c82e2c2f160af30f7985aac12563076993bc7dcc2de608f30f7982a2c2f1620d89c3bc58ac155630778a9c857e240ef15d716db8bede11ae17511f5387aa43cf20afb0b9c822ec188d2db78fd2824b43e5a17e90feb8225c19ae17570a9b8275c3d0a32b7155bccaac2dad32b7840087e942ffe09d705eb878dc1a4a3e370b018975c3d0627371b9bc59a4130127378fd28294c2ffe1f730b79823cc3de60bab0ead85e2c187623f11ad188c9a7c6f0b7d0400876744bae17a90b34822f413021f7304f9823cc2be6081b0f2d87fac3bfa15950b6e822343d5217190b268221c3b2208bb0f3c8311c2e7125d78578878dc3d52315705e88b35c3ff215f904b1824e410a61e790af38334469212cd785558e35c11e60baa9c6bc33c43f4a0a530b5587aac15e61ef305c5820ec185623f11ad185b942f8a1fc504048754c2c222a8098abc20043f4a09810fb9833cc2de609f3047982bcc3de615f305d585aac2f160c3b069588fc46b4615390b72857e42f8a15d114b04ae5e1002099b0ecd82e6c15e615f305f985aac1a561df31f4b4865e5d8e08009f4bc26042a720bd10afc49a5e15f63221045d877ec102e2da30b044b25e145a1fad05d687ab411ae17ff10f387f5c112e1e0d066b8575c482e1757040087e94192a08b50b35855ac11e615f30fb98762c13160981160b883642eca1e850fd887e4465352c178be882f442f9d24178bff855bc3ade086f0f068932a7fcf0af11308856743d761fa704338291c11760abb0b9c877ec140e3ac30b04833443b1121e785d687ab43fae08970aeb87e9413ae0bd70f1b854dc2eae0cd7061b87a1474ce332a9873c300415e217791253858243bf60bfb0bfd8201c11760abb0f5d82eec110e1e470af382d1c2d7609670f0b8da9c70ce17809d33ca66c54cf08c91933c7a6c53363c6784798945258cf0b2104c04d19e2ce238a30b654e19e173a28210f5485c643dd20cdd05d18bd2c2f253ba7866987ba4102631a691d3c2e74175a159d04ce8df0c734f0bfd040183372634f179310d3c2e8c19b93ea78fd685d4411e136a7860082e742ca61fc90414830a412f217050ed18fb8a494f1e09156588f2c145a1fad05d687ab45b360ad70bff8d49c3c1a1fd69193c5b9415861fc51e584d49e1802083706768889c7b962ac70f0c85e041726282106688599c7d860b789113c2e742ca61f3b065d85aec3b7634c7045d82aec3d760bbb0ec987e9c122e08fb05a38285c2ace1e9d045882474190a0cd3043e8e30c19b93ec799e58334a5d8f1f731d81826024d8f0a690f1487572558f0c011a6385e0419a2081118a34d31e173a16530f9d85aec3b7608bb0f5d82eec3f4e15e7048b8285c2ace1e9d048e8334c3b4638c30bc98284c19b93147860082e743b120c0705038581c11760abb0f5d87cec2cce0c87043d8faac2f0138478400833c43f4a20870f4d8266c2b360b9b14cd8f0ac11e60af30f7982fcc2eca0c650f58831443c161d4b05e5859ac3c960d1b0f6d85e2c18761df30bf082604101217550b088f0ec4f5617349043c7e94740e15650bb288fc462b6178b047987bcc3c160a8b0ea582f2c2cd6081b0f8d85bcc41b60c71062885f846bb53a0786788294c3ffe3bfb19fd877442fa21eb104048a5843b1609950479859ac10361f1b19ad4efee62b6277912ad4cfee10020cf10fd28767414a6) (ReplayFast.packedGroup 6 0xcb9045c877141326080904ed85f6c11e60bf30b158562c3a7215d104385824619e21fa5228890c4416c642110b9287a4c11e615db055582bcc3ff2172b0ae8820242f224fe0a188c273c3a72162b0695823cc2be609db0ecd926828a230a532f08874e42c56092b047987bcc13b60c3b153c8264abc230a532108823cc3fb61d53059191846132615db057985cac94230a510fdc5c8462ca608170b8b96b0284230a8b04ed8264c3d2616b9067c821c2a8230a530ec585e2c3f1608f30f7982fcc13b6092b0b1d8264c3d261d3937f0c2c8cc6814fe1845187ee2efc325df0f0e8f692cfc31fa536d08239414ca096529f098704199d53e18400876742ffe436130e08253c169e3cdf0fb196b84132609db0bed823cc17e61f730f4d85b6cd68238770ac58757455f21f0317e2826042c821d410b3856b863b3a67613e70823cc3d366b41049187572f9c3080106788767414a60a8b042585c8c3aba099b0acd8ae5c15e61ef30b55830ec5d3e1d53040487b4c9ec30b910644821042ce167618ece8294c2f161f8b0f7982fcc2b36163b31b0c94c43ab943618400833c414a61e533f508273c129e54610b998558ce4c249a10f4d8266c2b360b9b047982bcc3de60bf3054582cac3c96178b0ef9856e42f22085122d082022e4c31d9d04ed8576c11e60af30f4d85cac3aba1f230edc5518610020cf10ece85ffc3d2609db0aed85f6c11e60af305f987dcc3b161e9b062d85cac2b161db90adc87c8c2f2208510eae8202413021f8304e8876f414420a70b6d0c294ced427ca10f299fa8413ad45a184c08274414e21fc10f24526863b3a09930f4987c8c2ac61d5cbf50c7e942e4a0b6318609ad02ed431fa51481830bc199e1d5b05ad823cc15e672210b95877142f2215b8be50c294cc94208f30fed8754c88821ed6b250c2a2c16560bab04ed8264c3d260d23067887e9414a61d53041d830ec2c760af30f7982fcc2d56092b0acd87e2c47e25a2104049d484129e66210ee285e44620216e4ba90c7e9463ea1fa506929a482f2431f230fb187572d2430cf10fd296884101266210fb1938842dca1ef91f91538863b3a7c2105a78d822cc431fa53ee087714129d5a21974f8275ad4430aed04995288616c61e92b910c33c43b160aab174f82022f8430cf10fd2821943b8a6b410404823cc2ba20a8b04ed8847410e148219a4885b1ae0430a530bff8762c3f1608f305f98756c13b6163b198c8270acf830a53366085ffaf78316992de0d470417396bc19b028270a97830cf104ed8981411e6179110275f7063f4a0a530ea987f6c107655c1847982bcc17561dab055285b92d3830b9d05438259c700551c18b548dcfac38308a305289c102fd830a530ec587e2c11e60bf304ed858ec132625490f4956b0610e60cd2b560c77ec100e08bb05dd87e9c3c2e5cc0be60c758c3aa55cc191118594ad9831d5b04ed8570c2da60992b260c30042ec215610bc05630611e668c18b418756c2b8570c1850b9430642862610b060c2bc43e7616bb045d87aec2d8e26112ba0c56241a2967418ae18264c3d260b331e785ad0614a60aab0fed877e4c6830b630ea950d0615e216530ac4878949a832a230b4e5d5063f4a0a5304718bafc13b608f3055587f6c673e1df8a8a0c7e943b221d5104878761490816e418aa885e029c830c010b29826b44bbe17810aa8823c45bbe0afb191082bb41176161d18895f1062e2215a0ae20c30042d761efb0bc085d4416e164418b128334a88830b233bc09810413256841859885e02908308a33820c264c2f7260418aed82bcc2e557f81860085a84194217d8a7c0c23cc165577818fd28761416460bc50edc5ee0614a60b8b0fc582bcc17e6082b0b1d8754cfb031fa50bff8590c5ac14d819c9c8754aeb03172d06475560618021f710478878c47b0159818ece8293411261e95106854606114615c505dc506062eb662810f798758c7b854e81865e87572ed031d9d052987a4c13260b33065e8348c3dba72818ea98af843ab9628185298756c2eb608f30f7987f6c3bb6238caa40c7b8c3b9964818ea98348c2d0617d2ac40c594c138e0c67068a878cc3d39608186008594c3a6e17d7056b824dc19a60c17050b82aec3d7609070b5d85e043c620b1105a458c062e4a2dd8a180d740479466100ae80c594c3d2e1d8f1d3f8334c569a0817050b822ec3d760afb04738291c6b7d61018a9b8594c3a6e0cd315a68205c182e0a17045d82aec3d760afb04438239c168e1ee705238d6fc1672217f3c008a40c103e0c2f0bad8cb445d7d78018bab8225cd0031fd72400c200419e21fa50bff87ffc2bae1ed7061b8275c3b0a08a304718bafc13b615db0eed82f6c11e60af30f79857cc3ee61d8b05558246c15361fdb0b9585d6c2ad609810404830c42eaa16510ee2857343b9a1fb905148b5fc2c1a0c1d0b9287fe42f52091896bfc294c2ffe09c30e9a822cc2d1a2f2290bfc2e7412621f050582825f412253a7f8400833c43f4a1d9d0ae485f24116e170f0487876141146099304ed8576c11e60af30ec585cac101216510bdc4f6fe13b624310eed4d6fe2ea20b71049885ce44c02265f0abc4fafe11460992975fc7e94130a08e30f494eafe3cc63210955fc7f5c1a5a0c36915fc2bc471221ebb0f7d87dc42a92094904ce8345414ce0bbb0ee34dcfe73a208991e9f82562567f0b9d0f5a8d0fc7a7f083d066e4b4fe52220c189a9fc7ffc3a6a166b04b5823cc3de61f0b048d82a6c2eb6394911e0830743d9a16cd0471828c2687f0b9d065a87ef43d69283f8f16833ba607f35d919d8480fe15e21f3b0b5d822ec3d760afb0fd385fec11e2398f0ace4b77e11e2245113084977e15e216530b5d8f6943d76161d0bfd8285c4c2221430b044ab7e7c460800996fc200414c23aee9e6fc7a4c13b608f30b1582aac2a721df8986fc300415e2278f0bc085d447fce08f1057d85bec11760abb0efd8311c128e0ce70b0485ce42af21f6d0576879e44cbf1da905314e97e15e216bb0f5d85fec142e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5b0acd8e6ac15855fa984cc82b0adf530cf10529823143a7157a9a3d4828c2cf530d23052651ea619e21fa50bc48dd62d7531fff0f24857343fd953a98ece8562c70120bf3065e85f6c3d254da98fff821d416d955a98ece8294c2ffe0a8b0f458562c11e61ef305f987a6c2eb617db39c887a4add5308010fd28767414a65431201482e5c3b6e156f044087974de521565047288fc43b160b8b0fc5823cc15e60bf304ed87d2c2c7609930f4997ca416c61d53059185914169d5f29953e87da2de53572906228273aee533467060c55ca63f4a7c293a948264c13b61ddb047987bcc2e9617ab0bf482da42c8a0d2538a482d3aea5317e90fd285914169e0b232d1483494fc521e930eed87bcc2f567148bf14c7e9414a60b6304fc8754c3fb608f3054582eacb6615a29852982da496621f4b0f4982bcc16c62488be14c7e9414a617ff041c828e416d24b310fa58591413261e93057982d3c16c6083b153c500a63f4a1d9d0bff9aa24132609db0aed8776c2fb608f3057987bcc17e61f7306858762c2e96162b05f587a6c3fb6153b0b958306c3f3617ab0bad8562c9d921e570abb85974520623f1041c828e496614ec9a7a49a324c9921d392d6491144a5915ac98fd285ffc10720a39271854b26100254c92098938c4e082085113ae9d32618420980aa64ddfc4f81164c98400833c419220a9104385a3263f4a15653fa495cc42d6e0845065b5fd263a7223f10edc94fc29e931fa53344971242ad2414925a4855949c9223f0a5a4c200419e21fa532a4826048c920c41043882be42ba23a790b72595263f4a0a5321e894524d2931d530b929c5262b8a16e4a8a4c81043ef24440a0a4c7e9411ca09653b2493926942243d0bb24c200413024a492324c33c44c0a0a7105c88cae29493080106208590410e21fd1044682932b8931fa50ece85ffc3aba5849041c828e411ca4b30ac24c20043f4a0a530bff85fa4eb1223f12598859a45c1a0d2513ae859042dca0c410fee821c43e06159904fc857443aa627c90b2188f04122208f50b595d62610020cf10fd28294c3dc209e1058090f4416d227c906928b7f43aa6204105e2876c43f7176898bff8320c10b166898400833c41922169137e85aa2610020cf10fd28294c79467c71308483244152216910abb9f424196e08450b5b831a4d61208710b3291c2411e609db0f4982d8c78121d9d061d87bcc2b363608a384c2aacbce20b6305fc5ac261516158b047982fccbce217db25105f4263f4a0a530591948c42b721565043882a2c2b1608f305f987a6c3fb617db3c2858426100243f12b048a40cace2175b06108980aac130801045194fc4efe27c0911f885e2c563e1ef30610821845dc57c09840095024184209211d5583062a81308013004823cc1996244104308ab7c13022c1f0fb45802610021f730ba5826043ed20861189e5dfc610021d9d04de8d76414d21e9304c082f6c10c23deea9f8c565c108a0996a1f8c21a418d2567104518200419e21fa52978859942aca08c90fa493bc411e60ccb12208218452c216e104f09cbc29de3162b0555979c42a720b630f4982fe417b609b11ef75cbc617961798a978c200419e21fa50ece8294cf6e216e104f0903c43d260b630b7c979c411e60bab0b728ade413a67280a078c767413b615db047982bcc3d3617cb0eae87b7410b17b718400975c43d2609db05ed823cc2be61f730b65989c2bae308010fd28294c13f20b630b7c979c411e60a8b05d5829c42dca086104e98260479e61d52af38c767414a61e9b0fed98d82ace308010f2b8a40c3ab6175b047987bcc3ee60acb3138c260410c22440be38c228c87a2413127e8991c42c8a0cceb238c767480e223f10ec5823cc13b61e9304de981c616c66760a038c20043b3a45b104de827e416c64bb11604859a4627a2e0d0620821c2976308010ece8294c9a6209230f6e8754c6a32083b061082bcc3e960b68a2d8c7e943b3a0a530bff87a4c13b615db0eed85f6c11e60af30f7982fcc3ee61d8b0b1582aac17d61fdb060d85eac2eb6158b0a9c992c42e4a0d250ea992cc42da616bd0561592c610020cf10fd285b9417f20bd10ae887f4413020809044683424111216710b2082132ae6308010678832442d2215b8ad98c5b943d720870a598c200413b617db047982fcc2e96158b251882da29a6308010ece826f413f21d5d0f4d8266c11e60af3054587d2cbc616131861082da282630c450b228253abc630b690610829c29c63080104ed85f6c11e60bf30ba58562c3ad24a3186108248414e15231852982cac2e5608f3057987a6c3fb615db3c28550c610020cf13be887a042d2215772fe893f44188a16b73f50989447f815fd1a22093f42dfa3704127e8c5914196d77d18400833c4ab220a810f2b85804160209f10ef891144fba243d18b228265afba31fa5302892144c4a245d1059182f148c2145d18fd28767414a617ff0fff8754c16c67ea10b9287a4c13b615db0eed82f6c2fb608f3057987bcc2be60bf3055582fac15361e9b0a9d85cac2f56175b0b058562c3ff21fd104469dd442aca08e50b5887ee43e461d5d0fc18a7e42d6609c30fba82072eea31fa50ece85ffcdca265512aa885b94117216712ea88220c13ba3278bea8c20742d655d518bff8bf142b860a3504b055546bca21fa4b2a8c7e943b3a17ff0fff875743f0629f90b59820743eea09c32f28c259494216e518ece85ffc3ffe1f230b5c875742ce21f8314fc85acc12c21555040e589463b3a1fdb061d823cc3de609db0acd8264cf2421e92a228c31142b2d7851a4d08754ab0a3099d11f0877ea90a31fa50bff828e43fd1605185298332c2d9608f30af987f6c17b6579184c99bf843d254791a7b082002f72309930f4990e443aa6739185998558c69920ac2a1c8c767414a617ff0b698248c9d020ac2aac8c767414a60c450b2299f843c6e729104a782d3c2a72162b0495834ac11e61ef30af98276c18761d9b04c987a4c3ec60b6331b05ca4619e21fa52a0888fc4c122) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9850e9a8224c14425a39059982604beb20c412cc05d91610021fa50ece8294c2f3a7045055e832f43a6a1e93044985904130a16d304c6826041552583904109cfe42b9a46f90bf05a116ba0a57053fc25c1163f4a17ff0ec285a0c83b17f85b0c2820043f4a0a530bff8b384188653d904e18756c11e60a9b062d854ec2d061d530ab1822942d6645850e9a876f42c8274c8a2c2c33c43b3a1fff0ade82d54c8d21649040e5861614a617ff374287e0c5bb16e858bff94f64c87209c30ead82d6c2eb608f3057987bcc13960c5b0be58776c19327085040087e943b3a0a210f5e826043d2608410520879942f31708584008294c2ffe1d350b208260418421dbd0ab18b762ae0b08010bff85554108653d904e1874d43ab61641047990d6416d62e60ae82c20043b3a17ff250294f64c87209c30ead82d6c2eb608f3057987bcc17d61e9b060d8776c3aba09dd0f6e874d411260a212d1c8260418820a4ca502c5ffc190608010ece875743d36099b0acd82e6c11e60af30f7982fcc1796166b040d8792c1a36178b0ae5877cc4f625df9041a8288413020841062082904e7f25bf9852985b4c2ba61e4cb9fcc7e949fd235050f32832642f315df98400833c43f4a0a530e9a85904192a09810fe08208472721d5327f482ccc196608b30bb2826143b0a1dcd0f24820248df31e09056b874dc126e08d7061b87b5c13ae08370586826b453056cf9b7ec9fde4b6f174f98ece8294c2ffe0abd065e87e0c3e6a1d530ab585b4c2be60bdb04495fde62ffe1fdb061d823cc3de6166b0ead8566cf6f3595904e156de63b3a0a530bff995e43e6a166b0ab594f6411e615f30f4d82f6cdd721d5cb2bcc20043b3a61790faa82af4a7b264391d7c822d2c2f31d9d0bff875743d3608f30b358756c13b608b51e558270c192a1fa53b4087e14130a1d37049b8235c186e09d7041b82c34410554798ece85ffcd47215c30ead82d6c2eb608f3057987bcc3b16164b05b582fac15361e9b062d87f6c2a760ceb060d8226c3f36093b04b58776cdb7208b5301c8ad42db7308010ece8294c2ffe78b90e9a83254132a1e9504da826043aba1fc1041083084cd726eb98fc1832f43aa60d23044959ae619e21fa5052987ffc3b7a43590ab185d8c3aa64f190ff68348c2eca0c650f3285f4c3c92156d04045e2e610020cf10fd28767414a61fff041a828841302084106208290479f21d5d055e8555416aa1ebd0ada822343d261675042699ea418ca0b6d0ea985bc4faa17539867887e942ffe7689052c832642aca08650be28590c101278d90b59968e464f22dc304aa878443bc61e4904fc991a2b4731f4d04465a8e62ffe1f730b79823cc3de61d5b1c8f8570ab8730cd30b318994298730cf10f84824243c9964398bff87dccb7b216f2ac1cc5ffc15060c950e9a9a364a7b1603984008d00c4a8a1f551d7c5bf663b3a17ff0f81827743dba08b533ac94f62b7b308f30f798756c187675d8a9ecc5ffc2cd6096b047987bcc3fb6175b3aeccd68c138555d9840085ffc11060a950b61874d419ea0a210b3a82104130141d98bff88964b1315ed98eae93fa4d7821e9abb6cc767414a61d5333e0823cc3d365e710eae8264c61a227c0b16cc76742ffe1fdb061d823cc3de61d5b04ed8566c599215c2bc6cc2fb42fda08d4b46cc767414a617ff055e87e0c3a6a20cb0ea957d663b3a17ff0f8187b747c4a0892b3acc294c2cd6156b0479857cc3fb60bdb0ea982ccc11254359840085ffc13861d5b047987dcc15d609810fe082bd2f2b31e490404565663b3a08b5185587cd2e2b31d5d0fc18754ac2b317ff04ed8776c11e61ef30f4d87f6c2eb6545904e1519663aba099b057987d2c2d56725985b487fe2a4b31d9d0bff87f6c187608f30f798756c2b363290aa2cc767414a617ff05218210c3aa627c10eae5c16615e255990b04877ec100e08bb05dd87e9c3c2e159d3dcc826728f33178304395ee66f5321652adccc2e7493321652a5ccc2bc42bce51991a4858e66173a1653062987e4c2f7a0c230ad985c4aab330c010b5d87bec3ee208f10f188970293330823061187e4aa3330af105f387f9c3d760bbb0633857ec133a15490fb859a6650420898a34cccd0411e17a998bb68553419a615b30fc95ca6619e20a530e9a859ac11e61d8b048d87f6c10121d53041885b8c3b997899984187a72b1334fe904e15a2663f4a1d9d052985ffc3b860bc30f4f85a4c3ce62df8a78cc7e942ffe1e7331408570a8e330abb065d5ec663cc61f92ad8cc99841a2d6b198ece90c6413261e930f918834286331d9d2c8c85ffaba330b630ae882a4c10e216b905fc594663b3a17ff24d09646619fa177d0eae52466c9921736b88cc7f4410e151198f7985e2c47e1411984008981414e24bc1042888a8aec331fa70ace558662ffe4fe93e0c823cc3ab609db05618264c2e061e23210cc7894d4417c19867887e943b3a0a530b298762c3d361fdb0a9d820243aba1d530652834cc2ac616b30669827b415da1e9ca7f4c767414a663e90ea987f6c187608f30f798276c2b364e810f4958fa63b3a0a530bff87e0c16661d5d223487a4aabd332df0694830628bd3092904c05e7a612da17d2acf4c58ac2e5617ab3b745c7a63f4a0a530bff87f2c3fb61d530b21822942db176e9867887e9447e216e5069287c943a7208090bc882ee2a5d33ebf0fd28294c13b61ddb047987bcc3b161fdb0bd588fc43aa608a538a45a3a614a61e9b0fed9e142a1d317ff0fff8776c3de615eb0bad91da29ed308010678832442d220bb8a3b4c2b0c686a09c2adb4c7e941146099304ed8576c11e60af30b1585cacead16d698bb18758ce50175698e9c8c692aad31d530b2188f228ad30a53172185ffab2d30b9d0bff85d0c94d171698ece82e742ffe17430f4d8316c3aba2ba10f9e82d543b7a17a9048c87c642c7a4a69866e8780c2cce08bb05b3509a63b3a1d5d15d082d543b9a1dbd04b495ea2c8d336e30529511a662a21e9abc34c76742ffe1fdb061d823cc3de6) (ReplayFast.packedGroup 6 0x99f339a85d8c2c5e0a1f0f9887dc415f608bb0b53828743f995975860082bc42bce1fe7045d82eec3e761dfb0afd823c43ee276e5050f87b8c9e6a162ebd3ac767414a65c750bff529d62f5a1fad30ca827bac4eb43b527da9a1d4f9695c758eae9b7943d367b6504799a3043aa544758ece8294ca96a17feb43ac767414a617ff0bd6826b43f5a40b530ca9ced419dd4fb58ece8294c2ffe1fff0f0f826b43f5a17ef0b8f9ced63ac6176331dad84543aa543b585788594c3ffe4ab50636829b43d1e1e1f0b4e8319c3d761efb05f387dc4b56a1fcf0f988de042fde08cf235a85c7cdbca1f3d3cd251ad63f4a1d852ed256ad6ce6a51150b8f52ad615ae62b4b95ac2024164a2040b15ad0654b96a7cb58fff858dab96b1d9d052985ffcf66a54b58eae87a6c11e61d5b0ae18270c16665734b85ac7aec138e0a171861502d6c32a15eebf9ad08943b9d5f35857685c344c214f35849882cc48dc95735a6c08294ace6b1fa504c290192f66b0c01057887674173a0a530b2985ffc3e7a0cbd04e18756c16b608f30579858ac2e56619530ea82b8c3dc61f630ea9857bc2c3e0ad3241a834c42e6263d529b2823c419a60afb0b7d87bec2c3a08bb055d87aec3e761dfb0b3387eec18ce17810b04833742d3a15a90fca8262417814835860082e742ca61f71057d827ec117615bb0f9d85a9c2cce08170b438337419a60a033fca82264a7ab15a90bc058f5618020af10b29834c42e6254d529b285e0419a61f3b0b5d8587411761ebb0fd385fecf8a961d58e9c8294cc32a57550af7878bc89aa08f10fb887cc41262161f06718754c15a67cd50f5d9535474817cd58b2985fec138e0a172e2a8334aa9ab0c0122aa82bc289ab0c0105ce82bec13f608bb0add87cec2cce1687066e8280c11321f190ad488c02aeab0b9d052985d8c2ac61d5305699ce54c8aa43553c2a87dc286ab0c01057897954d2aa17cf0598824c42f02455584e08554444a269c0b4aac3004edca17310bfd85e043d767e5584e09a702bcab0af10b2987cec2d7608bb0f5d85b1c3f4e17fb050b8334cb8aa17cf0b0e834c4f8ab398f0b4e5715615e2093104d2858242d120d14b22ac2e7411e27855857d827ec117615bb0f9d8599c2d0e6f95066e5fe562c3a09d506165be5618020a03044c87c64145215a904d49de042f0216e904a75ce562ca61dcf067787cc43ee20afb0f7d822ec3d7616a7040b8319c19a6161d04d282674185a1ef539085865617aa4224a0cac7c4c14a64c153db28754c15a67915370a942548e2a4a95290a87dc2952b0c01057885a843c6216090f4485a24892a1ebb05438259cc92b28210f8c512562ca609c706338285c1a2a21110b4e542563ffe77150f9e87b8c97ca77e52f0a87fbaee2b1d9d308a85fface2b1667141051c5618020b9d28b28214c3f260c3d0bfe8a08497ca16670bc0822ec11ce7614ba8ac200414c208b505a083062f22b1dfb0bfd822ec3d7615e7288ad3854f34961158eae963043d357e15847897856edca1f70b70ad485411e14e158bfe8214aec2b1f510ba88798acc2b0c0105788582419621551047d91c642f015215857d857ec11760bbb0b3387f9c7cc14c15b6f287cf4f34a1ebb0bfd92f94efca08f10fb89c056180240153ff285e02802b0b3104eb5ff9615e215510b04824c413ad77e585ce82bec2bf608bb05dd8599c3fce49a4a5f2c2e743e761dbb045d82eec2bce156724d25b7963b3a0a530bff875743d36099b047982bcc3ab61edb04e182ccc2bc561e58ece877ccc8720bf3065e8aa6a9dcb093138b25db9618020af10b989a5928dcb71650bc05eb962e1a60e4ad72c2bc42ca608f10fb887d442aa2160904a4855241a2a169d3a72c78cc3dd954e58ece85ffc3fb60c3b047987bcc3ab6159b27408270ac1cb0af11c2f95692fecb0b9d0f9d876ec11760bbb0af38559c734e0852bdb2c5b8c15c64a64b5b2c2f9cf34a0bfd042954d9618020af1040b8285c3c2e08bb0f5d82eec15f616bb0403823c43ee269658bc0834c4e2cb15510b0454596180215e70bf387f9c117615bb05dd87cec2cce16870afd85e04cd3209c10478529963b3a0a530bff8757490ca1e9b05999af02d8cb0cf10fd282f1440820aa3047c82c94177216510404521963b3a1d5d04f18e894133540658fb19f692ff4b0af10f9d85aec11761ebb057d85fec11e21f7105a8834c42c114ba58fd2826143b0a16b71bc0832dafb4b7b250529576962ec61d63366253696994a1fa4bad2c5cc42f0155a58478898443d123890bcd2c2e7412ce0be724d2c337410a60c3d0fc958696173a0cd5050e832d42d6a099d051e95a963f4e66a5866e91a9611761666bd52c5b542f015aa5850e96292d54b6725052952a96173a0a8704b382f9cfe4a2821066e8284c10a54ca58402831942ff154a5861687dc4894b16a73c52c22ec15f558a5ac2882bc4143a37030b98834c49c821608bf92c2e74cd322821059e8314aee4b1fa50f42857e2ce4b15d30b6983132f64b6cc50f299f712d64b0a5327129b3143ca67dc51dfc88f4414a617ff04ed8776c17b66159047987bcc2be6086b048d85d6c2ad609c30e9a822cc166609cd046a538963b3a0a530bce907643ca64f190b698574c132615db05798306c18994225857887e943b3a16530bff9f314158a16c50f628223c165e1eaf04d782ebc3f5e0d150f3985b1c138e08bb0f5d8751c2cce0a8736e29af142f3a41c4b5e2c294c2ffe6cc50f299f71446f22a02bee2c7674bdb217feb6e2c7e94173a1f8504c287614f58a15f70f678753c19ba3c430f7482cc4160941c585ce8294c2ffe1f3d066e9eb1483b21e530b4193c62f58b1fa50fc2826143b0a15f70f678753c67fa3c42be62c225cb98b17d73a625b316c5b276d8a662c30ec3aa574c58f1b820043f4a1d9d052985ffc166e1e732a3c9b3e4d08a1fdb041d830ec147608f3057987bcc2be61e0b0ea582f2c2cd6081b0ead8276c1a3616f30bf58566c3b9609c313d88cb7cec8a1d5d316c827743dba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x918bd1ec7e9416ca09850ec28553c196e094f30ca8e9043e9e1ebb2f9a91252e87b1fa5356e82c342e1a403d05b2876142a9e0cb70fa78265cb989403d8ece997743dae17570feb820dc11460c9504c98276c2bb60bdb047982bcc2be60beb0f4d8306c2ad61d5d0526874d416aa088cb2eec200419e23ca33f6e9077415221e910bf885c04d64941dd8aeb9f312fdbb17ff0fa7823bc3e4608831efc55b762ffe42250677823bc83022290b56ec3004173a16532396880fc2b3a26112d52834542f021fa7043387aecdd5a08bb055d833ec150e1fc706138259c15ce09e71d2087dc4130e17870fa38789c164e081705c38349c1a2e6acd065087a84983a515d372e82b7419ba166318f085e9419a61d4305ec87fd4153226510eda545763f4a0b6504c292e942d9e7f34b72ec575c173a729d270e85d5c844a0b5d3c8e85e5c16260a9937f65497610020c01067887e9414a60a0d2396880fc2b3a2611068a85e043f4e1ebb04929bab42f8208bb05438259c74821f710fa382c9c102e1ed10b9885a8419421ea13cce90054186e098504718bafc13b608f3055582fe4118a1691394e96272f33b1d9d05ce85e7415ba0cdd0fd290054186e098504718bafc13b608f30ba582aac3ff231e10bd282d642fd20b68b94ec7e942ca6096505b28d7443dae1da5048c8228c19a60a290569948c43f71589d844b833c43f4a1d9d052990054130a0c3704718bafc13b61ddb047987bcc3b16162b05558246c3d361fdb0bd58202417f21ff90eae854e42b7a1dcd0fc482fb440821d52bc8ec2e744fc216530b4c827643b4a1ff50669876d46fa2158305ba538763b3a0b9d0b2985ffc19ba16630f9e8c7843aba0cd30f4d82b4c843208f327f485c0c48194c1d85ce8594c196a16b537d6828f42caa0a990b4c87694b871501d8fee87ee410b615f3045557fb6be6a0cd2b7f6dd9b471221ebb0b5d85dec3df60a8706138259c11e21f7119658300415e25aa525769bbb4457e16092896877ec17f640b5045d82aec2d8e1f87046385c9c1a2a54d52f3685e02dddb0c01057898cb4d1da40b50b0495664ab027e550b6852bb618020af10f8998654eeda68ed0b0498934171255992ac085b443f0209c134e09a002d1db16530efd8201c11760bbb0fd38785c133a159d048e8f442eedb0c0105788594c457e16090efd82fec100e08bb055d82eec2d8e1fa70fc38231c2e4e1e17068a826742b3a091d066982b4c2eda55ad35d6939b46f0230df2f36c7a8419426faca736d53542da1766d860082bc41812692d2396880fc1a2a6ead047887dc42aa21e890ace898443f4e1ebb045d82a1c184e09670bc387d1c164e32cb0bc09aab43d420ca130ca87f5cdf5b0b9d065a85ad4147a0cdd18f082ef4f3595bad85018e9f2d75b1fa504c287614fe6a37810fa750eb62e1a1fd6bed6c7e04d0015dad8b298319c142e36110b4e556b683b27da4b2d6c5ffc3d060836bcd6c3004166216a105ec85e92e35b0c010f9d87dec2f020b31276685e92dd5b1653057d87bec644208bb0f5d87ecc102e50c0b556c300415e20b9d0b29823c43ee215510ea887a2416a217810ace8984416621fa70f5d822ec19f60ae705f39e6943bf617870fa38214cf39a0bbd276682d4c2f49472d85788271c3b8e1ebb05dd87bec14ce4698b196c3004d25a389125cc87aec2ef61efb3fe6823c4e19a1581382c85b42d25b0af10b44856245bbd512d85788594c2c12389125cc877ec47221ebb0fc9822ec3df61da70fd3823c42b3a08330aa687bb2c45b0af1241687aec892a1e890fb6823c42df615fb055d82eec19ce1fe73d8c520b63df60ae705f3823c4f49a1f92bfe6c3004173a16530b5d87bec15ce0be73cd285e0411e21f9305ae830ccec2953cd85788271c18ce0d150ea485a72db9b09c7058b8345412661ea5047682f3af39b0b9d38e687e4c16ba1e62b8e6c2bc4f34a77e50f5d823c43d124494b766c2a8cf3d14ecd8600823c43ee276e5330a9ab3419420bd8b566c30042d420cb0b966c5ffc138616b318d18756af99b0cf10bff85a0c2b861d5b05ad823cc15e61d8b049d82024919b156d0be95c33615e208f1053c87e4c2bce08bb37a6c7cec3bf655810b0455d3612c609452a72824dcd4995b4d857887dc415f608bb0efd87c9c2d4e16090646878743f994d4d860082bc42d8e1ec704e3822ec15761ebb0f9d877ec19ce1efb05f3823c43ee21f933b0a85e043c6216090ea89e93616a21e62ad26c7aa42f016a4da07a877943fca66f53e265893611e27c8d0fb85f13615e216530fff987949f1a0a6d0b368787c9f6a17730b8f99cd43f9e44750bb185fbc3e621f71225287f329f1b0c0105ce87ffcdb1a082906148263c2ee636010bc78305cce6a0abb058782d1c2e096d8d8ece8294c2ffe440d2e4685dcc6c020817050b8785c11761ebb05dd82bec2d760807047887dc4edca7c8d29468587c3c5e7b650f7198ed2951b55810ea885822a51b6735223a85d8c2f9d7c8db20682bc2b91b1d9d052985ffc3ffe410d054f99cd4105e54b5060082e7414a616530fff87cf42ec615630ff78754c3e620ad30fb882bec2df608bb055d87cec188e1d470f9385a9c2cce081704a387c14190a0cdd066982ce43d661fcd06168323413420c6304688834a821b0af10b2987ffc3e261d7304b98334c102e0a170f0b822ec3d760bbb057d85aec100e08f10fb89db943fde7a750f71820bcc81b4ee51d2051036d01a7cb50bb982cdad01b1d9d052985ffc88ea0cbd0f5e85d8c2ac609c329ec8754c3ab60b5b0bad823cc15e61ef30ec58592c16d60beb054d87a6c18b6153b06758306c11361f9b049d8776c83ea17ad04d6833bc10ae16832a3c507d63ffe16570ff7856b415de1f351a2e9b6e2cdeb0b9d05298594c2ffe1fff0b118755c193e177304cf99cd42c5e58f50bd6826b413de0a1f2a3c8758c5bb158f5a23a85d8c143e1f310fb88ca0c3e0940f58ece82e7414a616530bff87ffcc4ea08dd051187d4c193e4a752a5a965d4b732) (ReplayFast.packedGroup 6 0x17e3311687544bc057193b59187cf497461ed1275193a4abd2715a30bd19198a9d270801378982a043cae1557058085fa42ca617fd3c51856ec13f61ffb05638571c2fce16170478834549d060853066987544124a76e5050982b4c2f4a0b59058685c34ad856f13857887e943b3a0a532b0982f0c2f861fc31ef085ff4f14615bb04fd87fec2b8e17e70478834549d0608530ea887a24124a76e5050982b3c2d3a0c1f0517827b42d0a0bf904e6826ac17e6171aab09c3004f4260b313f315e84e84c64663056982bb43c6e1757067887e9414a657e30ba287d14118a16cf0aa785a142ffa78a30add827ec2fce08f137718214c3b221e2304b182ee4a7860bf8abf1c200418021d9d20f182c542e2a089504e79018c182617310bc087cecfeca08bb043782bec2bce1d3504789bb8c3cd61d910f1182bcc18360a4ca0f1c5fa4cec60bd527715bb8e68220b9ca771c3004161a4ae33371c5cc4143a17810b4e88f843e754ae386009c18c2f8216a10bfe9e28ce9c615bb04928e88ae9c73de10bfe87c64f146169d0443856ec13da08bb04fd87fec158e15c70f9d823c41a2a17a505ac9030acec71fa520b185f042e62170d31b18773c2d0a1f4eb1b1c7e9414a617ff058685c3411de0cef0ee7949647bc21d530b4e85c942dc609ed2da18590ce599416386009f98e2f025e638f9d876ec11760bbb04438579cf50546638b2991c0c19a60b51040b9e29411e152638576890cac4c71595280e5098e2ca61d51047882bec2df608bb055d8311c102e09470b9c8334c3b461578b831c30042f022ef906585018e10021d9d058a85c5414de31152bd1c294c3a6a72990b3594f64116620a4a5d1c30042ca61f71057d87bec11761ebb0f9d831ec3e8e081704e38319c2f020cd3068a82bb42d3a1dd50efa85684698615e90bd25ba8e3baa7c40a751c20043b3a15c90ee485f2495461ed1370187dc2954717fd3c51856ec13f615c70bf3823c43ee20d15042987644120a50a306875e28e180209bb0b4385e0413d21f18a851c7e9413f617e704788214c18a61d5104b18788c121e4da50b429bb0c15556b2384008300415e21fa50ece82e742ca60cdd2e818599c3cce09670ab382b4c15da08bb055d87aec17760afb0ec385b1c3f4e15e70fc38231c3dce17fb0ac3876ec11e21f71068a85a74f5ca76e50bc0876443aa20a890f68832841662092504f698e642bea17c10bd28788c3fa60b0d3cd682d6415321d590bf4828a4cb8663c30ee485f241a1e090f0b4285ee42bf253c39f2882caac78708010ece878dc9d860b150b8a82e5c3b6e68c2b2e1c7e943b3a0a5305e185f0c3f860a2f05678307c139a1685048d9bb0e9f0217b8a761d5b0c2eae54c2ab61c200419e21fa50b70857843fe21f970acb8265c2f2e08570b4283254b6864dbd05aa960e2a98708010ece9830c162a17153461c24bc139e086f394c829bac18715d72061c7b5c3f4a0c37380a87f5c106e1685064a96d0c16aa7298ada1c767414a617ff292c8754c2dc652830f7985d6c2b860883232c5d50e173a0b5d2bc19740c13460aed30218345484861f933bf29e6942bce1f710f5d822ec2ff6158704238331c18ce0b170b4e908642bea1583054c9c6b28487648319b0824cc4e660917068b82c5c11760abb0f5d877ec2dce16fb31269d20c11e160438f638271c15761ebb068b82f9c66c24218abc1c2bc42ca60b5338e6876cc2b660d1504e38771c3d760bbb0f7d8299c11e21e890b4e5d60e15e2472d068a9bab411e21e89130887aece3070a8704b39f20ac30716c704e3822ec3d761667214153a0e3e761dbb045d82eec110e7a838ab39280ab50709fb0afd856ec17765a02a941c232c3d567258a141c2a1cf9070be725015720e2d6a0ab5068685952e9071f713b7285c4ac9070c010af387f9c11760bbb0f9d85b9c2bf617810fb885cc416621712b781c2ff410a61d7d0af3822ec3acd470385ce8594c19a65d03040b8285c16ba08bb0f5d8239c757d5d0386008594c19a60817060b8285c11760abb0f5d82bec3dce16bb1d209e6943ee275a50b895780e11e26e03857d827ec2bf608bb0add82eec2cce5a038b4387f9c94070b9d14109fc9410a61f1904be83372b8071fa5215e823c415f616fb0f7d827ec11760abb0f5d856ec130e0c470b338205c12f60a0705c38251c19ce0d1704e385a1c1a2a617d05b287994fbfa7cb5375682834bbf97dfd85c79e1f2bbfb1fa50ece8294c2ffe09850ec29ddf43b121de12e7e9dbf43b860bc304498776c161a1ef305f785d6c4b0576fd8ece8335cd1fa155d0abb830bc199e61950b5282c34aafa16992de082842b9fb0cf1052985ffc198a0b0d0f9787a0c2b862a9d062c5a3f610021d9d0bff92df4162a17150f8a926f418de1e8326de5ddf62ca60aed0fb68334c134a173917618253a96fb1d89058685d5cc32a557d3d1e828442e1a7f350b529ef02aafb0c0105ce856042d82497d1c0187d3a92fb3ac30b9c830141231617d866b9e1f4f96a1fa50bff9bab4141a0c3904008767484fa0b150b8a87c54125e156f0eb79bef284fb17ff3a3e9a2643d060b0d05f75d1f62bae647caa3edede42b85647d8bab986548759787d8fff833dc2f5e1e9f054f85dbcdd5a0a0d1e5185c3481696fbd8b2985ffc937a0c6f25de82bb419a60d330f4193c62977b1d89224a877849b7a170304998788c8b7a0992a6dec5ffc2b861675142282d6a8b7b0bdb0af9855ac3a6a3114a4dec7c3419da086f0ec4912543a6a0975056990864a7b21e2333ac59af63b3a0a530f4d87f6c2a763f590eae5caf613261e930f9195d32857b0af10ec8855443aa21e8905a882a24f96a08010fd287674166e6e3d209e876143c6e673d331e82c54112a4f3d84518264c52a20a4cb39ec7e943b3a0a530bff87ffc3b8617c30fe18254c132615db0eed82bcc3de6172b060d8226c2eb60bb905268313412ca0b6d0fda831d42b85413d85678333c169e663cb71ec20043b3a15c90be494502cc7b525d3a1e518f61452)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d510f4485a24ea860cdd0f9e8575c18020a530b2985ffc9b561d530fed820ec187608f3057987bcc16561d5b0aad85bcc1256159b0f6b91eac3c463211377187aec2bce0cc704e382c5c892a08bb068a82d4c12661f3b2b2985c0c2f0217750b6182cc412860b590bd251eae10021d9d0fdc82ee42b926fa90bbc9df2c3aba0ca904c085f0494a54dab8ece8294c3ffe1dc30be187f0c159e425305dc87cac19561ef305f98326c3c360c4d05268325416d956ab857882e742ca67c0b3ec5982ac2aa21d510f4485a24ea860cdd0609988b416a662532b29552ae19e20a530ea9820ec2c760af305f98792c3f167958b055c594c11e20afb0f7d857ec11761ebb05dd855ec3c4e0b270b538319c3fce4341068a934ac15da0cd336a985cc4ef254d2ba93191252ea570c0105788594c2cce1e6704b38559caf6608bb055d87aec17760afb0ec385b1c3f4e15e70fc38231c3dce15870edd823c43ee21d910aa8875443d121689054487b442f02169d224a8345416620ca104f687eccc7321e230fe9857d4f35a0a990eac828a4e79663cabbe5c20043b3a0b150b8a824bc88a60a6f2bd18273ae7971eef21299970ac7971e372ee587ee43dad5dcb8595823cc3fb615d71ad15572e15e216530ac4878946786169cb4e5da4b4eb0549cb840087674abd232df0eae8206418320a6922f453b2e141a66cb3e5a55b2e3b460cd2b365da4b4eb060b36bd65c2bc42ca650cb0b44856243c4a08f1057d87bec11761ebb040b8319c19a67cb5048e85a72f1970a8f0677822bc183e0a7730ca5432e90a6557335c591e2cf6966f4baba58587c2e5a0ceeaba5d1d2c2c5a15eea3a5c34b4507d7b4b85789b52c3d1208f1057d87bec11761ebb040b8271cb2956d4b8b8691cb42b3a0d150fd3822ec102e694aaca5c3454d2970c01057899e2c11e21f710aa8875443d120b5137c59c18c3d420ca105ce9712c2e1a26110f5d87f1c184e624b8b5a832d4147a1654ae25c7c344c22159d0f5d87e9c10ce1fc706138259c15ce08bb055d8261c2f0e1f4705938345c98396f8b8b298e904134a1ebb2ff659e2e2e1a6eaca3c5c7ffc153e1e2d0ff75ae2eaf667c0b2cc585cc4f96a658b22c55f62e138e5d730f5d855443df608f0aac5c33541799658b8b86939028b170b370b9687f5ab31716530fb882bec2df61efb04fd822ec15761ebb0add8261c2f0e1f470f9385a9c2dce1fbb050382e1c154e0d1704e38319c2d0e0a27068a9022ce116608b0b2982d4c3f6644950fe687db41919708b8b29876ccc117526306695022e3ffe0a9f3ab999c2c19aa082d054683232ce1716530ed98334ca8161551350583234ac161d8905198335418020b9d0be69782c19ba1e130bde831f412fa17a5055a85ad43b821df50eac82a6417b15e0b85ce87e541782163d055a5582e180216c11ce8824643c0a0d12b505c2e742dda7cf30bca833743daa42f2be05c205ca6ca08bb0b989d02e15f61f70aa05c3004173a6ef30fb882bec2df609fb045d82aec2b761f3b063d87d1c3e4e16a70b7382a9c144e178104ea937cc2f9a0c8d05a885bb4f9e60cdd0f09825f4dd4617a4a6f9c2e74a3e617a50f098781419ba15a10efa832d4147a16b4a8f9c2e742d4a17110689825f42b416ef3860085cc43e6217810f9d832ec11760abb04438231c3dce17a536798344a85e717bd055a5f3ce6fa21fa30ea65b3ce15d22340a679c294c2ffe7f7306498276c3bb608f30f7987f6caee6175b0ea9822cc13857f73852982d8ca9ca1d52a7b9c5a7c2e5a16eeabb9c767414a617ff0f4d87f6c2a761d5d0ea987e0c2d6666bd3db2878babae70c010b638f504138d75738b9682bbaaae70c0105ce8594cb2a64f933ea998eccaf666873263982d4c3fc608530fc9830f419ba4d4d0fde834543f6672730bc085cc4a9497273865d826ecff4a0abb0add87a9c194e3432a639c2e74f8a65fb3042987e4c187a4e15066e5a1ce180215e70ff3822ec17761f3b0afd8e502bf670b9d06099920cb4660cdcabd9c599c12ce1567045d87aec17760afb0bfd876ecfc2963b3860082e743ffe1fef3be99f14c9a660b5d25598579c3bce17e70ff3822ec157615bb05dd87cec2f8e0a270afd85e0411e21f710f5082d442c5a0aef05fe9720a95670b9d0fff9bb8cbd26162d057782ff410a60a13063e879f412fa60b30b7d827ec157615bb0be38289cb90560b3860087dc4e0c60ca136999280cf14608870f43856ec11760bbb0bd38789c164e16270b8e85ad41a1a1db506065b4ce4d461666a699c3004173a1fff2519968cc19ba16670f338559c11760abb05dd82bec3dce1dbb0fb885e04166217130b168214c2c060aeead19c268c84861f92a519c3004173a1fff0af38779c2fce6483045d82aec2b7677e525f28599c1a2e0a270fb885e0419ba37d10f508268c1266162d041e82ad415dd77d3860082e742ca61fff05a993b4c2bce0be70bf387f9c11761ebb0add82eec3e76166704e385a1c2bf61781068a87dc42d421ea10ed985ecc2c5a0aef37818337410061f18a769d2d4c18020b9d0b2987ffccea608f10fb88754416a2162d05779c34c100608530629876cc10261d3d068a9c18c138e1ea10f5d8309c156970d385ce8594c19ba1667045d85b1c11ce0d150f31876cc3f2567538b2987becefca1ebb0ed98b44296a71fff0bf18214c17fa162d05775f54e15e21e892f015b54e173a16530ed987eccefca08530fde830b2b2a7758327c98594cea86459306009f14c15da565333719914c875976538b5e85acaaca70b9d0fb892e8ccd4a0afaad29c7674603e17fea529c30042f02516527415894ecdc60c00a129c58b4183d7c538b298334c8cc60a17213187aec748164538b16830da88a7086f0b16829bab0a71fb70b16829da90a71fa50bff9700cf96a0c3937c95fe4eaf0617e3270a5be4edb264f938aa89780aef270b9d0b2982d4caf0617e30fd985ecc3b4a44950429833b43f7a1db5044883032db2716533ac182834ea86719322c9c2d4caf06) (ReplayFast.packedGroup 6 0xd150f128334c102e7787050b51d1ef5f61f18bda3c2e6c53360bf325a3c77cc4f6173478b5990d1c4ef2153aa1a3c200419e216b30e9d82cec2e760af30f7982fcc19e60b8b0f1587aac2a9608090ae8879243ff217b13cc3878842a72085104c05991e14a20a4ca323c33a415d272faad23c29442ce16a47b8608594a948f08b90a9c5c91e2ffe1743054385d9c41457c478af387f9c11760bbb0f9d877ec2bf67e14a223c594c2ff608070f5d82eec64221e172b655811e3d765186a023c84842c117f87bdc3823c2bf0f0b0d041b5be1e3bf617fb3bc3c22ec3d7608870af394e1af70f4a8d057856e1e15e2559905a885822e70f0a8729c3c259c940563878b298de0453061d510f5d8b77c142e2142aac3c58e42dad6587b70199a1c3ee179878fd285c9417f169878b5282c12930f1efb061392c1aa30f0af10b2985fec18ce0a170b048850c2d3976878ece92a1c2b7166878578824c444a24aa4ad43c2fe49a627724a543c2f7417717287865182932a50f0c0105ce85aec150e0c2704b383374687e1ffd0b5a857542afa17810ee085c62910f1fa50fd885d9418e160878bff82a2c3d16098b047987bcc2be61e9b0bad855aca8f97b0785789dfec2ca56b078aea85e02960f7407047887dc416a2639aa183c2bc42ca617fb06338285c4c22099d0bb687db4cff57907ba039841ab20f0a530fff857343d9a1733060e5841e15e2385f11cf9101c11e21f710f5d85fec18ce261104ce87a242a921608a503c294c2ffe1e530b4198a0415857c078f6a8275419ba1f950bc05d01e18021d610fb085e02880f096705f390feab00f0af10b298599c12ce08bb0f5d87e9c2ff60a17130882674eff70ced047699fee6c221608a3fdc33743f2a7aa4adfdc20043ee609810628858a4ee5163fb9bd88956a87f70b9d22fd9ad9418a616b50f5a879f43a7a0cdca2fdce69c173979fb8ece87a4c132617631b045c7ee10020ba104308260283f70b9d0b298284c10264efb866e8268c19a556fb90a893692cdf71e2d045687fdaf5f70c0105ce87ba42dd272fba9ea83372a5f70b9d0f54826a4f1460cdcae7dc2bc43f4a17ff3fcd9b1ec141a38910f5d85aec2ef61efb0543823c43ee20b370f399a9ecb6f655990b04877ec117616c7347683452b6f73ca3057898dec1a2a22bf241058deeb54a0af137a59c5ec191e16ef043787bbc3f6e1797347685824c49a0b892b9d5c5ee15e21e370a9b82f5c112e1757066b9a3b42c12624d05c4956042da21f8124005a9ee15e217ff0f72825242c1223913e3dc7f5c3c1a0836b63dc2cdc98f71fa50bff879cc151a4bbaa23dc20043b3a0a530bff82c542e2a092f0ab7821bc3a6a53d90b35825ac2ad608f30f79857cc3fb6175b05ed99d02977717570a9b9a76c19ae1fa50bff830e4d3756dbb85298264c3d266b190591916ee3ac63104bcddc208418421ff8b4ddc20043b3a0a530bff8575c86766f4b265d82c542e2a156f0437829bc3a6a41810b35855ac2b8608f30af987f6c17b609930f4985b4cf9814cbb85789e32c8e761e3730ca85e5c161a6ac11c48858243d760b891c2885dec3df60a873126823c4ae7755813ed685b428e777cc50bff85bbc11de41812b6e8570cc6770a832ad650cee169a7c0b2d528200418020af10ece9976c11760afb0b638769c3f4e08f10fb8876441a621f310b98858242ff61ebb0b5d85e042ea2623b058a8225410de0b4f0b9693cf2c4776fdb27b985cb43e9e1dcf045187e942ffe0b0d050e9626c11de709b056983454124a4cf30ae287a0c3e526262b7edc5ffcc32a1f4f0b779caf413b615db0eed823cc15e61ef305f58306c2eb60b0d04468270c2b867edd355293fa2cbb70af10efd8781c92b61608b4edc2bc43f4a0b650ec28261419ae4adb0aa785b3c6f021ebb0bfd8271c174e38910b0487a948ab54adb840082bc43b3a7b5b058a85c54112a156f0440821bc169e09cf0b968de045b021d350f5d94f642ff60d071c4885e0c2c12495b05c487a9414de445b1a9f87e3af6b70af1252d87aec2ff60d0704e382e9c7122160924ad9bd2cfe6a7cc50f5287d3c8ab70d150b12976b4161a4f1aa4adc2e741a621e1d0fb896d3415f608bb0f9385a9c2dce0c8d0be6879f413ea0b4912b09826a94b70c010b5d87bec11e21f71322d9bd2c2e621f310bc085d44129d645bbe629aeb288b708e9048c8c5043d76158704238271c3bb22dd1068a5fe6e2e1a38910f5d85aec3df61fc706138259c13ce08f10fb898e6cb3364c9aa9cdc78b48301639b860082bc43ea255990bc0858243d421dfb065a822ec129a7618accdc300415e25aa5356085824c49a154904a4878c4457e099d0bc087e9c10ce0ac10ae08e94411760abb159f832d416260d270eba88b4417ea7210a64dc3004fcaa549b860082e742f021ea131255626e2ca61eed26a05226ede9a0af0b84dc769c3f4e6f1ab04dc7a941a25409b8ad2834741a2a6f1b8b4e93c6ee9ca1652bb8dc2bc43f4a17ff060487824f5960a730b39879cc3aca1f65067293b2cf96a0b3734e585c34ea561e372575907acfc36611b370d8555cced61eeeb08dc7a5cced60c8ebf0dc2e5cced6086eb70dc2bc43b3a0b9d0529987ac3e9e172f0bcb8754c3fb60c3b047987bcc165616f304958566c90361e233475823c42aa216893aa185a8ce3d5481b9410977ac80361d913db55006e10020bb90fdc874e414521779334c8221c2d0e08bb0add877ec13f608f10fb8998542f827deb8b9482602bbd70af13e059f62cc15615510f4485a24d0e67f93042997eccf8a571eb866e87cf43ab961eb844b99daa83d708010b4087a0416ee3fc1065b87f6c187608f30f7982cac2b3672eaa575c7544f6d572eb857887674173a573127b48788c17ba1d5d0f9e83374d1d608f10aa885a24ea8568eb857d85bec3df615fb045d82aec3d760bbb040b8345c18ce1fe72db559daead566d6b3db5d6a0c11e15b6b85ce8594cddc61f93066e9572c66c26753210c8334adad70af105ce876442aa2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4477a43b8f6fcafae68778f16830da90ef50773f6b859baa0ef40773f6b85a3a80ef73b727db878b42c720c4ea7dbc5ffcafae09db0eed823cc3de61e9b0fed85d6cb2ad73b7a95b85d24122a0c1504e499becafae09db05ed85f6c11e615f305f987dcc3d36156b0ac5924643bae56b70f5d874dce56e0c372e1b8235aad6f0af10b2985fec18ce39210636829b4193972b7849b9945aa56f1dd720eb828dc126e6b37379b97cdccdf654b784a292b5ac96f1d9d052985ffc13b61ddb047987bcc3d361fdb0bad99c9c13855f37bb9b85ffade6f17ff37a59dcdeafae1ddb0f7985d6c2b867037041b5acde2ffe6cd7274b87aec3df645d737a595f5c13b61ddb05ed823cc3de615f30fb987a6c2eb6156b04e185e0c2dae1757061b970dc11ae563704a292c5aac6f1de50ff28285416e615731b008305c3c2e0abb05dd87e1c100e4c36ae1bc7f5c4f622f2aa61bc300411e21f7131269fe04cc2a178105c487e0486017037a43385ffaa06f0d230fe29e7a2806f0c0105ce87ad4f80e16b4a7ebcf6fc115a57d784c98348c2e4655acbdebc2bc42ca675d70636829b4bbae6f57054e82854b9ad5dd7848a83054b9ae0c9cbaebd175c182a50d71c905175ed3ae0b9cbcebc2724128a1f70b4ebdb35c99ae1ebb0ffe8280c580541d7850f9fb5e2ffe539b0f168570cbb4a1e9304ed823cc3d361fdb34ab5ab5e143a558aa56bdee5c9c4d72d78f5d9b35aa5af0c67050b8d804b9817cd7868e8a07ab9af551706335b35e142e70d6a66bd665c9d2e3601040b8285c11761ebb04138259cc52d70d79b0091c5aa1af1dfb39cb85fea81af4e9726ab5fd5e2f16795718705bd5e15e216530636829b43d1e091f058f877bc2d3a1f0d0fd38319c11761ebb0f9d8599c8aad6d57b1e385ffa9aaf7b97238b9601c3d764557861392a5af2af3931218c5655e2b86695785299455c2ffd71579a9082672a2af565716ec5855e173a096705f39ad948bf60a1310d38314aacaf1d9d0bff8270c2b861f831ecd5a95e3d36159b05cd823cc3de60bf3054585e2c3be65fa6a62bc3004173a1efb0f8382a1c12ce0be739c39e6943ee20cdd0629858e4167a17190b508341417d177978b5d8569cc982086ca3cbc2854f72f1e151b008205c142e7397845d87aec104e4516a1cbc309c880d7d97857888e7c880e1ebb0bfd8319c133a45978b0e87874bd8d59978f869601c8e2e4e970f5d8309cc52d41978b29875cc12e60cd2b74bde45c9d2f16bb1ed287aec2ff60a173d8389842b52f0a4531265aa5e3c8a7f86a54bc2e74f22e5bad314bc3004173a1eb50b5a87654172a7497b58383372a92f0af10b5d8f6943d760d1d0bfd9385cbe6a1608a84bc7aec2d767916a04bc762ce04208f333e05bc5e19e21f09048482132ae2f0af10bfd92c9a8e2f17fb06338285c904e2610a58bd389ca64d73178fd285ffc3f0a1efd223d5f45e2f061ec2ae8bc5c34cc2e79173b0b9545e3d76651786139145ef24e69c0bc8bd845c180159178bf183372d22f1ef3050d5245e2ffe0a8304b6829d2c22f0b61047085e02fc2f1e830f615785e2d520c252df35385e74261652bb0bc319c4d7a6a16b30bc5aec7b4a1ebb048e9a85ed48e3890a50bc27245bde7906a90bdc7ec10320c190400829c42ce209210aa082602a82f08010fd2876742ffe47e7058a85c54125e08b50b35823cc3fb635a3061c85ffc3d063402abf3c2724c08e7cc6a3f3d379c2e1e6de6adf3c23a42d4a0d150b638271c11761ebb0b3382a1c5a416de79e518932a9bcf17e90aeb9979aabcf2b131b005979e2eae4067040087e942ffe4f6706728d68cc54e1fdb041d830ec147627b1047982bcc3de615f30b35823ac3ab616eb0acd87dacc9ce15b50f41832542cea1d35042082884e0cd64e78400876742ffe55d90eae8555410861d350b6185a542f6a70670fe096c9a9ecf08010fd28767414a617ff22338325418721e8331539229c2b861d350ead82d6c2eb60a21047982bcc3de670670ec58592c1396086b05b582fac15361e9b0b6d87f6c2a7617cb06758306c11361f9b0eed8310410820a413c5c89c049b7a1d530ada85554ea721d5ca633c30048c8e0b9caa33c294415167118a233c7e942ffe27b1061c98a9a90cf0883319d5c19e10021e6116d78260280cf3ca331d35fe9e3b5a5e26afd3c29c4ef4e1670a7d3c23a4d30d77a78400833c42f2208511dac5ee9ee74e0a70add3c200419e217d117cc5ce9e10027ea7067858e9e10021d9d31539069c6b461fdb061d823cc3de6166b0acd822d43e6a0a950b4a875743eaa0980a0d3d229cdd4d7ea78b38887ac4eb16ea7864a822d29d4f15e70ab39cc9aad4f166b04b594f6411e61ef30f4d87f6c2eb65458a953dd89cb94d62a78bff9a8e4150674a6ae53c7674844e5dc70eae5d29e14a617ff0b799694cc8721ef30fc193312914f1d9d052985ffc2cd6096b29ec823cc3de61e9b0fed85d6cce4f15c3044182a0ce2b15b27a09385ffad64f771b2e7d52c9ebb5a1608b993ca084d58d5327bb8d931eac64f0a152193c78546c020817050b822ec3d76082734e085c34f24f0b9d29438280c2e7a1eb4b893c7aec712260c735235049e10861555057a5789eb70e08f0b713c7514c20d4e27bb8d9fe6aec4f1d9d0bff9289c2b8625450bad85f744c054a278ece827742bba2d3f045a5089e3b3a4c27055e85af44a214c278ece85ffc138653d90bad87cd43de615bd19285209ef60e099cb813c33c43f4a1d9d052985ffc3aba1f830b5e8206419960acb047987bcc3fb617ab0ea985d143e8a16e4b1e3c570c13860c8315d05771e10021e9b05cd823cc17e60ccb0b35877cc10321f353a8a8b19ae38f0b0d2c039bb1ac38f099d048e83474bd8f6a470b045bb1e143a099d0fd38319c11761ebb040b82f9cd58f0853062982e742ca61fe3060993beaf98f16bb32609c60ad98f0cdd0bf18334ae98f0c95053a5531e19e21fa50f4d8566c11e61ef305d585e2c47e226f4b063c8e7c6ea64406bfa3c594cc306) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9d0b298214c18a60c3320fd8334cf73e5916a3cfc330416f17b9f85ce82d74167a0be9068c5ce7e16aa7e9ea9cfd065c1a29639fa83787e92873f1f19263382262bb3f16bb05438259cc92a7afb334c5967e2d4a2aa2a2cfc9ec4b51d799fbe8f8294ab33f0a9727f7831da933f2da1198d89ec4daae3a911e555fa7e19c61dbcaf4fdcb5c6f016e9f840087a6c173608f305f9859ac3be63af90b9a5aa7e11da529f2b5287a72a53f08ed0f4e96c6471857c9f852985ffc2e6a20030b35879ac158608f305798590c5e99689f85ce8594c2b26081305098d1e419a60983066e5bc7e18021f21045083212ae3f1fff0545859ac10361f1b0fd885cd416da08cd042658c7e3e421780a18fc75142ee17d1f8fb9877cc11e60bf304ed82e6c13266519153c5e47e173a17ff056e87a542e460c83066e957bc14522fc4af0fc757457424e1f8bb182d543b7a173504b48ebe2f43f08010bff85c8c3d2a0c830fee85cd4115222aabe0fd65a411315c1f8b2987c7411da2cb0ba0fcae842eb60ac2b20fc30ec6545441f85788594c123a0d1d29d78334ae03f0a5304c987a4cf3f60d2322dd57fbe19463cb0b7f7d6fbcefdd4fefaf3785ffaefdf1d9d0ef98d764753547ef8529955a42ffd5bef8ece87dcc3be608f305f98756c13b60b9b0f498264c87221edd1c4c557be128a39d0b2f7c294c2ca64fe90ea999af413da0d333c4c547be173a16670eb39c1bafddf1d5b23d7823cc3ee627b0bb77c93243d3956efac2789ec4607e5aeebd77dd63c2ffd5aef8fb98d76411e62d2904ed8264c85df1d9d0bce8ee62b9df17db19e85b3be18a2099504265d3be3f22156d0426593beb1de08090fc899dbab1df1fa50ece85ffc3ba21f25043885b944e6e4a473ab78320c2bf21e690eae59dbe3f4a0a530bff8e454146a4d6f04528754c2ada39390f2682b0c19462ba0a6b7cc7d43f49756f86788767414a617ff0fa18774c2b3216d90ea99f6042c9216b33f37c26f42ed15e6f8f069379adcdf1fa50f0582a2c3a960bcb0b359221c14e253770fc8829442aca178b0bf0921baf8df166b0ab5823cc2be61d8b04c594ddac8df1fa515339ed1af0df1ee9066e561be6fa2098305ba521be3de635dab837c75f419b9506f85728d68c3fb60c3b047987bcc15160ccb0b799485acf5f09a10b5a51ebe3ab6175b047987bcc3b161e8b29bb54ebe15a616090f0495862fb5f0c512ad7576be3ce66daf862889814bd5e49aeaad7de6bc47e21629158f5e6be2ce20a8b047996fea935f1d9d04c985c8c1a461d5d27f48bfe2bd5f1e9b0acd823cc3de60a8b0bc589fe28d5f08a915955eabe2ffe1e0d2a0b5aabe15e2159d35609c55aa55f5bcf3157d12bc3f4942af867885ffc77f62ba10b7882b0c2d062930b257c328cc8d144af846488fc43b16178b047987bcc1516166b040d87c6c2de617eb2a9753cbe10021fa504c09c4bc2fa21f4911f88762c1716178b047982bcc3de6166b068d85a6c7ea2494f2a27554be14a61fff06288265418e220db04468f56ae25f0801067887e942ffe502f0b38829c43f22642f2dfd8260452c208f30ef98312419960bab0ead82fcc2dca0c1905cd82e643f8a1e29381382b0ac85f080106788248413a2081904048fd2c1995502f8400876741516098b0479857cc3ee61e9b0b6582604183226c7040c56f3e10020a0106288265443d61671182282a2c2d161e8b04c5823cc15e61ef30af98342c13961fcb043582fac3d361fdb0be58306c11360adb0bad855ac2e6a0cf10ece8294c2ffe1fff326782354111a40cf055e82934109a0911056185b4c2de20b6cb267c7e943b3a17ff05aa8efec3aba17c505f0822a4520140cf86788767414a617ff046a822342f3a0abd0ade82934109a0ac30b69936a43d461f090b9488a02fa9f0cf1052887e44101217e11e1d5553e2d760a8704b399a6450424c670f8c5253e2ffe160d0eaa87cd2c29f0801062c825043f315e4f8fb985bcc11e61ef3054585e2ca6ed464f8400833c43f4a0ae51ad187f6c1876163b047987bcc17e60a8b0b7987e2c7851544f8baa9641c2b1a1734bc27c8f843d39584f8400833c4d71e099304ed85f6c4c0a08f305f9831443f221f730ec58562c1302080911f889d4ad71f080106788348c2e464fe916948d7645ff225f11a1489b62eb1f160d04aa95a9c3e69458faf478276c2fb62605047982fcc3ee61d8b0ac596e9c41b15e8f84c987a4c3ac6176333b08b4a447e2275d1dcc56a3e14a6708f352b8264c93420b230ea99a3a4b91f0c3b0b1d823cc3de60bf3054585bcc3f165fa6ac47c5ffc3c1a089726f35c23e3f4a09db0bed92f0411e60bf30fa487dcc2b164118ab87c294cc4a25791067887e9414a609db0aed8776c2fb608f3057987bcc17e61d8b0b1582aac127617ab0ac588fc4ec1e1d530b9282d8c2dca1dc504048574410e24a4705fc5d83e19e21fa50bff82c8c178a0a830be9875b4e569720f85299cfdc3aa5620f8fd294ba416460bc504c98276c2bb61ddb047982bcc3de61d8b2cf45a03e19e21fa50ece8294c2ffe1fff0ea9822942c860ac30ae28320c2dca1d5d335e8558c3f127169040e5cfde2ffe1643287458fdef8f617fea1fbd175ca96e65f7041b5b7de6f0263870f5d82d4c9c2d65f7852985ffcab0e65ad05618590cfdee1d5327f48ede43fb57ef784b695bdabdef1fa5052987f6c71a266bcab7bc7e941a461fc512665ebde2ea21d51244d822ec178e08272a4d58bde100e6ac105dd8785c6c016cf7844b913dce9ef7cb50b8682c34de6d44f78fff9a3dcfdae1feeb47bd31dc3b4259770bff9a1dcafae09db0eed82f6cc96e08f30f79857cc3d36175b0ab58270c2b86595931bb54dde47e263fab1bbc325c3eae1d370beb82b5c3bae0a37049b87f5cdd2e0836bcbbc33842d2d59778bff82454139266fb2beb8276c3bb60bdb047987bcc2be61e9b0bad855ac138615c32cac8775c3eae0c972b5b87aec2d7617d7056b9e45c3fad4c77b23b911dcfdae1676b23bdfb5c18ad) (ReplayFast.packedGroup 6 0x8f0f460c20043f4a17ff0f89879ccbebe09453ceb823c4d64e5aa50f6887644ab0e0c3778a08349411c609db0aed8228c2b8a08f3057982aac2e561ff90fdc859a4fbd5bb418fd285ffce80e6e27059b879cd8682094571a06cd06d5ae40370bde98693c6835aa544a0830db86831fa5054287614b6be08f10fb887b5c81ae7af6e6a0c7e94104a26d0faa0c7e94194a0bed0f246550618020b9d39c3878e450424c57042982d7412fa171904e082ea3928308ed2c3762506830243f6f8a0db6ec186db141e1c082a142a6e08010fd285ffd64820a3904728339414ca15d70bab8235c3c6e0c450aa28591413ae0b370f6bba604bebe6ea922cf96a3cd9be08210610821c48bbe09b904c96c9073f020a0d285f87aec2d760c2704b3a710411adbc4185299b195bf019c418f1b85d5c2bae17d7056bace0590820c450aa28591413ae0b370f6b9bfbc5bfa570f34af820dc952e1fd6e420c7684188a15450b228275c166e1ed737f795c3c4f62083722eb87f5bbf0316e30ea967e063c6e15d70bab85f5c15ae08d759c085514166e6fef204b88fc4188a164504eb87b5ddb02570f22cf87684106ea3810feb6ce063f4a17ff0f39b8e062a8a0b36d1c0c7c348badc381d740878dc2a6edd80dec0de6ec1001dd81a1d6a7606b11e5f86f6c0c200419e2e9810b38829c417a215d104c082e4410121d8b04798276c3d2609930fb1981c3d303158b05f985f6c3d26c40104c96c606100209210bb4646062e1a0b0d0feb9eabc106d81818af385f9c117615bb0b3385a1c873dae81856b8575d6d018e818600823048f3db6818babb1a03ad032def7c4065a063f4a1f8526ff821c38d039f0171408235bf5039a815d40c7aec2d76af00cd40c271c18ce261104ce82bc42ca66a171c4887eccae81e2818fd287e143d0a15850a9b85f5c3c6e0b3704eb87b5cdbbef8810feb9623c106e5807366b8a08589031ebb05f3a0203f103791721cb88e7c2c061eb50b5a87aec18ce0a171308826746f8615e7045d8599cf9bd808186298214c17461da314b967c062a6e1e3767806bc06f22e6516e780c235d28021da10fd285ffc2faeb201718082cdc3ce60c3937f789ec43fae50bf0f5d8309c12cefc0129439237c3f2a1eb4f180e74055a0235a3061d87bcc2de627b14a80674063fb25e6342806b4063f4ae501046487d2452c217a14a80ed0043fade5018bf49b77d52028501a81f9c60c3fae1ebb2c479b35c106da9018678858e4ab0e50bf0f5d8259c872e28210feb8b8ac4f6217a10fb9833cc2de609f30ef9823cc15e61ef30af982fccdd8e0a8b05d58206c3ab61f4b041585aac3a76178b061d834ac173664ef061b6c8063f020c610febb5005f801a2018fd285ffc3ce66e5efe00c30042d760a8706138259cf24e1781246f99ebc2e31b401a1cbb50063d7650beca00c7e942ffe0c394200710063ec66b08c200c7e942ffe62ff5400976bc166de8018f3982cdb500308010fd28767414a617ff059b879ccdfde098126ff92ffc47e21d8b0bc587e2c11e61ef305f98756c13b6159b0b1d9ee4297ff167105388274419e249ff0acd87bcc2f163ad0a6ffc2a2c2b1653a9047982fcc2fb609932ad4979c293ff1d9d3f7f8562ca7520bf32e775fbfe19e21d9d0b38829c43f2209d104048762c11e609db15bc87a4c3aba0cbd12f858bfe3f4a17d7373f8559447e21d8b0bc5823cc3de60a8b0595824ace6fe50bf0f5d9b77c184e096705f38a08418a61e233dbf87b5cfa7e791722035edfe14a20c7105dc8eddcdf51737f85ce942fc3d76096705f38a08418a608530f119f9fc3dae1da305d18a5cc19ba0c5104eb8304c18e21fd1061b5f9fe10a217290fdc5b9fe18021fa52a9f9b77cfe7e745f21ef8d68cb48e0a8b0b4587a2c11e60af30f7987dcc3b16174b0b1582aac1236172b049d85d6cdb7e1f81042885e04a97e1fa50b6b9561c19d2503f0feb9eabc106e50bf2c0387aec50420a8705f38346418a60a290f11857143f716dbf840094afc13025587281f87f5cf55e6087041b942fcb00e6aaf0f5d8a0843f4e0be738e3822ec18a60853061b8205c3c4609630be8907ecec7e09d6a95fc7e941516168b047982bcc3b16162b0b95952fea17e1ebb04b382f9c50420c530f1185714edd150bf857885fec18ce61c6bf9fc2bc43dae7d3f11cf9e45ca07e44073ecb9561c3d760c370bfd8319c64ce3bfb3e6b82672fa7f0b9d0b2987f5cf55e593f041b554fec73e080138979e4fe14027daeac9fd601cd9ae6aaf141087aec3f4e0be7045d8214c18a60817201f5d8fe3f4a0a530bff9a8fc3e8663012fef5a8fe10021d9d052985ffc1586643f102087fe43aa616bd05b4822ccd7bd643f867887e9414a60865059285c9497be0808a81fde45ce24e6516a01fc2e8c3b466cc6afefc33c43f4a0a530b72881043b8a1d53040482fb4e68d6bdf85908773297bf48cd0ea95cf7e2d0648cca9efd655c2ffd63df8b1c8213a87bf5c8f0fed5f77e3d6a7cdf0b5a5b77e3b76291f18c75d77e16861dd8aaefc7e94e8be7148a2efc276c2fb608f305f982aac2b1650df3b925877e188a1ef6a0efc25142a8a1e0eaf6fc7e942ffe0a8305e29bb32adbf1eb50b5a9ab7c3b82173d3a4b5ab7e180274df058c826842f0162df975f8238cadf57cdf86009c37c17396cdf840082904675d74df85ce9237c3d6a16b5058c87e542afa0cdca46fd6eb4173970df856a91feaa1bf0ab904385837e3f4a17ff041c9883abebf16f319f09e67a9ebf2f490ea95dd7e2d761ebb350b8e2443b4a60c0adafd0c1c3d7616bb24c35cd7e3e7616bb0edd822ec3d760bbb0af38285c2ace28210629907ec10a5795f8fcc9853c1551695fb8479167c132623f1217782c8c5a525e5fa7f4897c2dcbf64b72beb5397e199616cb0479857cc17b609930f4987d8c16c65e70b92fc30042dd217810ba8879e4140a0b70b62fc7e14addd4c5f93d89613ae8bf0bab0bd5823cc3de61f730ec587a2cbf4d485f8f5d9c17e2d760a8704b390e7a80bf))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33430669824ec123a1da505a1abc4381230ce10bd69ac9bfe230a530bff8790c940efe110ea96bc4615e608730aed8258c1125b7118b2987a941a3a58812d6069c46173a16bb0f7d82a1c2e8e09671e21bb4455d420b310b7485ef473a226f905b864c4615e216530bfd8285c162e0cd3210c85894db9a1608f688c2e742d760a8704b38f10d5d420cdd0b748d103ca230b9d05439c17c68827246fc88c294c2ca617ff250382b0c3aa60c8306999107ccbde0cd3049296203c22317ff0f7ea78442f5a1fd6ff08c7e943ac608a55d30678475c220ce10feb6b8478cc21fd6e708c300415e217510ea888ae3ac238c610bff658462eae9a10f308c7e9c18ce08bb0f5d8599c102e0be73993668472fc21ebb06338285d902215e7045d87cedf0221fd7044b854dc17ae1e37199587a6c2b3608f30f79823ac2ed617750ada82c34143a083732d685a743cda74c6fc08c225c3bae1f5705ebaca8511c21fd6e408c7d5c3fae0bd7044ba7f8416fa28210ab382eec3b76a8e0fff0c7cb411adbfe18578be9842c119fe184298314c3fc61dd70b298334c10662432ebf0f1784173597e18b5d87bec12ce0be705ceb0b8416fa085306298304c2c261e23066e82e8c17ae15370f1b8300415e21fa57cf0826442b220a970adb821dc3d6e0ab7218f8ccac2d0a1f3705cd87cb414a2c5e185f992d1cbd5df9e1867887e9414a61fd7199587a6c2b361d9b05cd823cc3de615f305f982cac1036178b0ff5877cc111aa6e105a285d14118a16cf0aa7ac3842d0a09f7052882ee34dc3aae10ed0854d42c6a9ae113d8bf38335c309973323bf38355c308977970b9885f9c1f2e191f887e9413ae1ed70f4287cb4d4adc2e1844bbb38305c317255ec07f3865042085306099315c11adece1860082bc531c209910ac885edc3aee1f77043b90c7d71c21f36c270c7cb48c9e52a6dc70c7cb4161a599ecc70c2f5c3faea8e18eebaca8511c31f2d046bac386c9829460e870c5cb43f6d90e1b26085aecefc21ebb050b8d805c0426f4aefb0e968565419f619ed28347474bdaf618f5d95adca17d8f61c4109e45beec36e97048ab5d86a12e56b6cbb0ce485cec31dfb0bfd8201c11761ebb05dd8579c12ce1e1735636ad87eb42b2a0e5b0c7e943d3655c104cd6cd8656261f3b0edd822ec17764ea6e1b0f1205ccc1836185ce8594c3dca16251dd3a9583dac30cdd05d1a3a039ac316a50474a95843d7617fb1c909785d0ac1a56184b3b2584bb3d85618b298561c108e09c7050b82a651b420d14e4b0c3004173a167b054385d1c1a320cc104d482b8419ba0a13378f6f98669820886ef30c2e742ca60a1304098337592820cd2fb30c2bc42ca656b75330a6a03ccc356b7366b6998618da159ce330c5c350cc37b977d407e9862f4a7f46dd30c57b42d65da618578833242d921608d530c2eac3f5608f30af987a6c3fb61f5b29ef789863b16178b0fc5823cc3de60bf30ead8566c2c76431929ef731862c72554ec630c7bf42e5ab2a0da30eca84c8a69461e43095ecc5041a461858694b5cdbbe211f4bd0b6186b00e1ebb0f7d82c1d8041c861be0595eccf88e6ac6d830c200419e20a530fff8324415221e910f78857c414ee58532c8387f547ab5cfa18bff82cdc3dfa4de7155f82cdb2f430af105f387f9c97321ebb05dd8319c2bf64698cdd0c225c3fae6453595072e8673a27c1ec5d0c767414a6174b0fed854ecc8d21d530bb4826f4eca5fda1ad529914b7b430af10bfd8271c174e0c67204d858231b4375df32207d6874b4263270b86b8e05ad020b36d2d0c5c35d342094545509ee5cb6be96a1343b7a68615e2a1a10f5d85fec18ce0a171b00826748b2e66fad0d0c5aec184e0967246f900dccdf5dea18ece89c0cfcde0cd8d750d1d1c1131cea185438259cd38248df23a375a86a06e1fa4cb50c2e74143a099d0fd38319c11761ebb0f9385a9c2cce0c270646acd03154316bb2af3b97036543cc210639828543c2a36010bb98205c142e1e17045d87aec17760afb044385aec100ea121050685f5c2eae1fa50bff830e415ae90a10f1b854dc166e15d7731087e943f0a6fef3c8bb848321431537059b8575c3c6e89210fd285ffc11ae08f10fb89f02cc49a6a970ec887b44186e09d70f6b85a14c4a24e5f04718bafcbebe08a329cd9fb0413b615db0eed90fdc11e60af30f7987f5c2e960aab048d82a6c3d36172b049d85eac2c1a49cb6290859942aca1ff90fdc85ea48c79c5218fd28294c2ffee921351f85a0cd291e9218fd2834944082680ec490c7e943f0a7b970aeb9bfbdc2434c5f0feb684862a6e17570f1b87e942ffe0c390aeb85f5c15ae86210ed09e45c3fae0b375310b9886c98208d6d310c7e943f0a584ec310e2884f8166a973fd387e94166e1ed70ec29b3db144308d7059b87e943f0a6fef26ff9025c47e2bc2113d89ee9b784343270feb77086d38248df0f8c9319c2dadcc21d8a082ac42a6ebac10beb82b5dc84384210f1bb76038843f0210ece610872d82a0210ed0878dda0421fd73d57a4084106d8821ea0085aebe04374f937ec87573a04354973a03640869d2e64c0f010db77cc981a02184a2a00838043abc10478600862baea3c10f1b87e943fae6e27059b9035c106ea20104c287615078197c18fb985bcc3be66a39047987bcc17e61d5b061d82e6cd2adabc194108314c10a69541262b82e8c2fc64447354b68f063c6eddc16ce060f062ca609d736fb87b5bbb830b9d74e087e94166e588f04c287614106e09d72f4f87b5bcb830af10f9d880fc7b4a08bb0aa49d02bb3830b9d7760ba706b11e08372c039b35c50421ebb108f9315c3df60b0705f39bb8c11e295410429859e46ca1eec1b59387e942ffe5587059b8f6fc3ce657d6cb60c7f646ba209454d409dd7c3d7682c0dd60c2834a17e1ebb0b5d87bec160e0a8704b382f9d79821fd90beb82b5c128a82c1b2609c60cd64dbcc18aeb85d5c2fae0ad70f1baed04c7ee62f7326087e94b52e6a9704eb87b5c2d0ae8c1059b875152a82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb70def8c2e7c19be16df0aef87d7c107e1d5f0a9f8567c117e1ec10b5f876fc18bdc5f18600856fc137e16bf062f822fc3d82153f0acf820fc3abe15df056f87d7b23e3179f04ef8777c187e0adf0e9f87d7c117e1d9f0b5f82a843b7e0c7f052f7dbc61802087f0fdf876fc14be16bf0550822fc3b3e1d3f0faf830fc2bbe0aded578cbf0c2ffdcaf185298594c2ffe0cd306998754c2d060d2319a1b5a441276096305798576c1125ecf1846b82725ee620a2d4870bf68369e383714ab88225c166eb0f104e487f5c2ffe1efd066b854dd91e2e3710efb723c63c6e172d47b88235b61e317ff0f1bbfdc42b1e0c8f0f7e9d605ee61ff718feb85ffc3dfa153705ebbddc4195a8f718babba943eee3d7716870bdcc3aee308d751b8b9dc62ffe74c5721087684135a0c371e55859ac12d653d9047987bcc3d361fdb0badb10842b85e37186569cc5b46e30a2d6b0870dc6665653dec1b8f3cc43d7617fb0ac38211c138e0c67050b8e4852ae21e370a9ba95c32ae31fa5740085ffb4ae30cf105788594d00e209c50f7283094144a1625054c8582419a60b89058e834cdc4e20cd705eb85d5c112e0b373fab82025f7621fa50fc288fc42e1a08017b3087a74145a16ad0f36830dc3f227ed7218c87a6c173608f305f982a2c10961df3043891e447e55e271866bb21c42eae089705eb82cdc3f4a1f857a3890c642b36511965b07d1c63f4a17ff0b6b823a43bb2e261553085e0c47e209c30b728756c154a08f30ad5721c7f7621e4f0f079967c11d20d110bd6824c419c23c82c038c2bc41a2aff31049285a943d4a0ad30b048782415da16d705eb85d5c112e0cd7059baeec5f763e9b1046b6eec63f4a1f8527eb8294c2ffe0cfd218c8d4143d36099b0acd9531c11e60af30f7985c343ab61f4b0415874ec18761e9d0f618754c13da15996f5085acbcb630a5305c587e2c15e60bf3068d858ecf98216ccf4d8f84458121a9b185d19e1bb936352fb334c626c614a617ff06998204c3aa608730b419f45b83631ebb063385c35ecc1beb1852985ffc3ee616f3047987bcc3ab6641efb58c5fec138e0a176d3094e7bcd637cc759b0ac3838d631fd7046b87cb49fddbab18ee282db3b56323f105968762c11e609db04c987a4c3ac6176333b064ac63baec2b10b0a9ef5b8563fcb137ab9175bf9631e153deb6f2c6153a0915064e672c7eec2e0b122eb6b2c619c21736e658c22ec3e767916fa58c200419e26daf0b3889d6414e1a4b18ece8762c2f1608f30f798756c13b6159b0f498264c2e4643912f2f87573a16309c9274b9d01bc16316153aeb682c618026f1f474085e03fe631653385ab3cc3be631d9d0bff85e74483daf3185069d3db9e6316bb3c8bb3a83ee630bd55ce8834cc19aee73185eb87ffc2c6e0937044b85f5c3f4a16530bff85d5c146e0ad75950aa94557a20a0d0f0698fddd4a208d704d6830dc3ac6de31054283194130a1d8504eb87b5d6d221ebb04e38319c142e36010669823b42c4a1e9d068a827b42d4a16d70b2185acc2a7608f30ead8276c158608930b818788d2621de3184008294c2ffe6fef380f94e6c13b615db05ed823cc15e615f3048d87a6c18b61fdb0fcd855adafa2d031051a830d4128a94311b00ad0c43d7617fb063382c5df2221f43045998fa43b9a17230fee8208411520980da18c7674150eb830ca18c7674102e0a17045d87aec110eb83184b39e47ce2d263e90eae85b5c3b7a1f3d0bd4b9443a06308010ece9e87cc7d21d5d04a287cf416aa29f90b9a85ea4132a098104b485b5d0fa2e510ebe8c76843ae27a1f31f49de5d0fa31ebb0bfd8319c142e0b171b00be44357a397c179e8bdd4411adf3d18fd28594c2ffe09ad061b9fb5c150a09850ec28275c3daeb6910f5d8271c142e36010669986542c4a1da1068a8f2ac2d4a53d90b2185b5b73a3093705eb8294ddca21d530fed820ec18760a3b047982bcc3de615f30ea582f2c2cd6179b0ead8276c11160d1b0b4d8296c2de6159b0ee58335c2eae1fff0b1b8200415e21fa50ece85ffc3ffe0a37044b82b5c2faeb2a15528add442e061e83064187575eea208d704d6830dc5d7e701f0bb182d5413ae0a850ec28224c3dae1e235b4887aec2ff609c7050b8d805262209a5068a828942c120b894fa887684c32a160d0fa1830743b7a1dcd0610828c33ea31fff3d7785cd4183a8f5184c685b33eea3eb510fd26dd463f4a17ff0ae182b0c141a63f70bc1aad44186e09ad046bbad463f0a4c5ed5a8c200418020af10fd282d345d7eb791380f8275c148a1e650bc2876143daeb6910f5d85fec2c0e0c67050b87c5c6c02de51056e9e87c2e461e950fee8768411260a2904548258d974209815b88b5a44110e17c10b04823b41176ce111fa18204464c1de519a82a79461932795ef728c7e942ffe0ad30b4187f14f96a0a37066b85d5c112eb2a175288235c135a0c3704a2bc943d4a36c5f0fd26a9463b5a0aad5bc8830dbe4a31fa5044b82b5c2faeb2a15bc8876b58f22360106918205c142e08bb0f5d8221c12cec451175f9c07c13ae1d855b4887b5b88a30b9d0bff8276c2bb61ddb05ed823cc15e61ef30af987dcc3d361f9b049d85d6c2ad6d6a10561a724457420add3d0f87a543fba0cdd0ed0828a473a1b7918fd28235c3f0a6fef13d89163b8f2317ff0ed68348dd522d99104ed8576c3bb60bdb1edf823cc15e61ef30af9828343ee61e9b0fcd824ec2eb6156b05618ae8415ba7a1f0f4a87f743b420a2965d08221c150e08bb0f5d8205c18ce3342ecc8c2bc43f4a1653175f9c07c112609d70ec28258c3daeb6910f5d85fec138e0a170669826941a2a0a250b0482e24f99a0a0d6b486da46ef2ea710eb48c594c2ffe0c67050b87c5c78460cd3056182474134a4798f548c7e942ffe16d77c4898654141a1e0d744887aed39222ebf380f8275c3b0aa7110f6b6724613b615db047982bcc1396090b0be5824ec193217d330a7831642ada17e0fc48c76852302e8910f5d9de5bd123165306338285c3e2e) (ReplayFast.packedGroup 6 0xc650bc28258c3ac6ecf104f282f942c7255876a048320df8d20ad304768754c8ad21e9d0fed820ec18760a290520827b41a3a08f3057987bcce0ce081b068d85bcc2f8208210fe0830843d9ace11764487824987216090efd82fec2ff608bb055d87aec15f608870f23875ec2d760967392f85c6416f208910bc08337410be1fbd0fe98767c14be095f05af877fc11be09ff0f6f87bfc2fbe0aff0f1f87dfc3e7e0b7f055f855fd8be21e7f0fdf831fc2cfe0bbf04bf87afc3afe0cbf0bbf82cfc19fe0a3f0b2f82f7c3d1abdf0fe34c3004173ad6910f5d85aec2a8e174704b382b9c19ba0a630f74832143ce20b312d2682de3f0d31fa50bff8276c2bb61ddb047982bcc3de61fdb049d85d6dd9e209e505f29561da81247ef0b4187f1555e217d3040b8285c3c2e1e6d045d87aec17761e9d057d8301c2d769808fdd4c20043f4a1d9d0bffbc6a43ee60cf30ef99bfbc11e60af305f982a142f0a09850ec28756c13b60a5b05cd8275c3dae1d5d767887cf42ec609e505f29561c11262ba10f1182b0d7d621dbd0b81834cc1842ec290fc09c19be3531fa5052985ffc128afac965e485d9418ca1e6504c287615d9e209d70f6b8279417ca1e396a04bd2a43ca60ad3069185a0d9552089304ed8776c11e61ef30f4d9d07b95531d9d04b185d8dad221d5d0f5d87a6c2d761efb04798276c3c7691495578879b4102e1e177c0487a73e9531d9d05298d414dad21d9d0529ac2a43aa60d33785487575c51209ed0f4e833b411da9e48f854c7cf55851b0a984008300419e20af10ece82e742ca617ff0fed820ec1876163b047982bcc3de60bf3042582f2c10361d5b04ed8296c2b361f8b05618224c3aba17030f1187cf43b7a17a90610826043f020841062082905d8521799048e85d643d3a1e6d0676821341912080905c4858243bf60bfb0bfd822ec15761ebb0f3d8221c168e16bb04b3830442f020cdd0acf82cc413521d5f064287e7c2e32175f04d9828f411be155f062f87b7c17fe1fdf0aff824fc13fe1f3f0f7f82afc15fe09bf0fbfbdbc416fe167f0abf825fc3cfe1d7f053f85dfc2f7e08ff0f5f85bfc197e1e5f0b9f85d342c7e91f0f614cd1e56051ac29840085ffc1a66fbc904798756c13b60ac3044985c0c3c463479581487e0413021fc106109ce7c550292890b2d6c0a615e20b9d77e4858241a3a6081047694a7c12660cdd23528245bdf930c010676875444e661781059885ba416e20afb045d8751c2dce3222fde4c33c4173a1d8b2f7b827b417dac1c8e5e4c200419e21d9d05ce8294c2ffe539b380f9fb0413b615db047982bcc3d360c5b0fed8306c3aba2ba10f9e85d8c15861dbd0610879a4130209d7062082904b7f25b690ea997bdc3dae0d33739882fb413da09e505f2b072610121e09354fa79237d93094571649bfbce03e09db0aed82f6c11e60af30af987a6c18b61f9b0ab5acb25f59355877b986eb263f4a1fff0f28832a43c9abab10fdc62b2614a61e536f986cb26f43e08012f0f87673c5931fa50bb2831943cca09850ec28275c3daeecf104f282f94ab0e1e394a64b5025169194c9867885ffc3ee60cf30ef9823cc15e60bf30b85859ac1036179b04ed8222c1a360a5b0e9d82e6d6e921e950b918320c3fba17350449822a43e9a1f8d1b0182c2412a1b7498ece875745742176305aa876f57d6208930b9a825a42d66098d05f6828c42b998b49852985ffd58921e6d0f8e833b411da9e490699a352413b615db047982bcc3fb6093b324063526100217ff44a487a542e460c833e4f8224c2eaa1f4d04c087e341152161b1e7c857cc10b589498529a45243aa635055924645263b3a17ff069185a0c2fa608930f1d85d8c69a19e4985788594c19a60817060b8285c3c2e08bb055d87aec17760afb0f238239c120e0a4704038582412620b49304082c446b7db2498400876743fb6083b061d823cc15e61ef30b358296c2b364e1f0eae6b12618021d9d05ce8294c2ca61e9d04f6824741a3abd890efd82fec2ff60807045d82aec3d760bbb057d8791c178e0917053d82d1c3dce16bb04b38785dd0120cd305b882b4c71860b31066e85e043e7a1f810f5482de43c46d38904498758c3aa61fdb061d823cc3de6166b0bcd8566cf43e1d5ce9c4c276c3bb608f30f7987f6c432e175b23f76f62615e216530b04878250b120ad306698205c142e08bb0f5d82bec180e16bb79f86162614a617ff64c48276c11e61fdb0a9d93d7b93131d9d052985ffd9d12179d0f4a85c8c1906ec890449915a43ac60acd0ea985cd4ceb27868e744c200419e21d9d1a8297bdc11e6166b7144875742ec60b55044985cd4131a09950b66b96c413020b1b04048df6d25131ef3061578a2614a6099b0acd82bcc3de61d3b061d8dd243aa5ec898400833c414a617ff0f4a85c8c1906089322b48758c11521d532a5582604f0d21f590b0887884f7020808c444c7e943b3a16530ed0825c42ae21d7132609de5c3e760cbb0f5d822ec157617fb06838319c142e0b170f2382d1c3dce36015284826143b0a09d70f6bbb3c413ca0be50b0c8286416f20c850f118258c112609db0aed82f6c11e60af30af987dcc3d361fdb0fcd855ad95e27a1f05a9875743e7a0912d284c200419e20af10fd28767414a616530fff9bfbce03e7ec104ed8576c3bb60bdb047982bcc3de615f30f858246c15361e9b062d87f6c3f3617ab0ab59e87c883e1d5d0f4e85d8c16aa0ced047685cd42c120cd304ca82e24b83e0d3304c0820243e221d53060e85b5c104a1dcd0618909a3781309376b0877026141a08970e9b824ddac2209ad0586b3e84106dd4098fd38319c11761ebb0f9d87bedefe1f809845d82eec180e98098403bcfc3d0130af105ce875443ce2ce110b0485ba43bf60c85045d8244c3cf6092705ae85d443ce2ce11060882954edde34c2fbf8c2bc43f4e0867045d82aec3bf61e070503bcfc597e21609049882d2416225c40e5f8c300419daa3f0f9f8c300415e20d1d0f8e8582547e31d510ec482044d082)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xedb98ea29285b5b73d2390a9ba36e619ae0bd70fd285ffc1872e5b98aeb85f5c15aea9b92e8b87f5b73730b9d201f8594b33731fa50fb29193b53730bd5689c878dc112e1757615c87685797217ff05be857f466561e9b0acd82e6c11e61ef305f9878ec18761df31ad189ec411ae718337c39860d0a725e6337019e75c11e21ebb3dc3b4864198e0ba7063387b5dee72a461041b70ae62fd285396e5caf2e71a32b2a0ee5cc5ffc16fa0afd199587a6c2b360b9b047987bcc17e60a8b04758756c3c76178b0bb5830ec3be635a3519c9f31c3d7617fb06638271c174e0c67050ba6a05f6725e633701823c43ee26a97690c87b5cbf0ef739852982ed4bdbe5ae50ea99294c1a661e315ff07ece62ca664c10ab087cec19761dbb39af822ec15760bbb04438579c2e0ef938d19cc235c47e2cd190b6ba7465d23209d70f6ba94e59a730c954a9c856d4922e3505589c654e62ffe1e43589c694e6106e0b0d61b0614e616b28c38fc9cc559c10a60c53202f834543b6617a50669820cca799b139bf0b85ffba27317ff0506878342c1a9a810f5d8259d147208970f1bb28e565420b7d199587a6c133608f305798206c3e360d1b0b4d9bb1d60c27183041bb808500b208d6e51cdf31dffc18a39849a878d4112eb2a0e91cc2b5d44720b36f11cc5fa55871a239c11c82f5d787182398beb9745bf8730b375e1cfb0e43faddc3986138259cfbbdec3985eabb0635873e381059ba30e63ffec5d90ba4824542bca16370fd285ffc13923921056482fec2ff60abb0f5d82d1c148e096766308a0843b42ea190bab878dc2a6e0897046b8275c3e5a1e852327b1f64186ec1d93e378ccac5e56160d061ca1f638fb31ead73b061f663f4a1fd160ec91ebcf8de8859053882a2c2d161e8b047982bcc3de61d8b0ba5858ac1556091b054d8256c3fb6172b049d85eadd2b216e542aca956513b195d98fd287a142b0a094ee2ecdf2d42ee608975cecc78dc2a6e17570fd285ffc1872fed8c4ecc767470ee15392d4385e743d2a398305b470767afc21f913da37fb663f4a1d9d052985ffdd7320a0d0b0687834c7eedb99046b87cb5aeb21da1049a89ec42f42cc61595087dcc19e616f304f9877cc3d761ead047982bcc3de615f305f98271c186e0a8b059582eac3ab61f4b0b558346c2d360a5b0aad85e2c18760d2b05cd88fc46b469f5904eb9bea43ad216a5510c834543dae09c50ac2829442dca768705dc8757415461d5306599ce7b3eb31fa50f4287f45d2b208710b729291d0ab1d7598fd2a01643d5a0c37442cb59643d0a1fd132379fbbc8c9e7c6f40ac829c41516168b0f45823cc15e61ef30ec585d2c2c560aab048d82a6c12b61fdb0b95824ec2f56e9590b72a15642a72a559de20832e4ec7d8559852982fe4b50e16e36f988754bd2b31fa50ece8294c3ffe0b250b92830743aa68ac90eae82d54a90181598fd288fc411921f493157a49641716296105798346c2d36544eeb2cc7e9413ae16a5510c87b5c2b0a0a5132379193cf8de9259412c82715e2320d15141091a942d8d925991f898abc2f161ef31fa8609663f4a1d9d052990f7c2ce2745f054585a2c2dca08f30579858ac1236172b37d49da1c17721d5d055182d543aa617350f9982acd1ea188598fd282df46656646f0f428561413aecd610f6b601663f4ab2a1285f9aabcb00e0b7d199587aec3f4ee61105f3822ec186e085306298205cc8de41fb0f428275bb7331fad6a009f31bd7330801067882bc43f4a16530bffb34652d3208d70fd682a34f98ee6b1595087aec186e0b7d0fbe8ccac2ff60c67050ba6a05f432099b0acd8214c18a60af30f798258c3e9616ab068d85e2d123209d7630cbdac4124a1da50ad28334c2c1257e70ed18782413da1ed7040485a1410621ff90ee682c8416d196998558bc2643d5a0c375d4cb54644f61ba998fd2aca6479567c6f0f428561413aea2190f6b6ca663f4a165305be8ccac3d36159b3237823cc3de61f650f42856143ab60c3b04eb87b5c11d216a54e0cbc464bc2e1ebb0b128561c108e0a170f8b8334c15321dd905d9a26c3e133b2a105be8ccac3d36159b05cd823cc3de60bf305458756c2f160c3b0ef988fc46b4627b1748c87b5dd6320a8d4e8c8275c2d4a9c19788c87aec144abda0f58cc594d3a3209d70b52a7065e232c3610f5d85894144a0a170f8b95c5c19a6089d44d8674663f4a1e85400c97abb9a330a2d468cc7cb411aee6b13229754663ee616f30ef9823cc3de60bf30ead830ec173635a361b87a4663f4a15852fd372466169a9610c48cc5a951c31f119860083454b7ce16c704e3822ec3d761f3b06238751d98c29c19059c83304c63e4fa6c70cc7eb5f432735f04299930410267f4732c371866ab960b0d5ed07e8662bce08bb0f9d993050301ea198600a706411d20b39058287c847065d21986009961c16626e40d10cf358411d216a52f0b8a08474e68560ce0cc23a54ac1ec198fd285ffc3e261e730f7e8335c2a6e1e377c0c828dc3ffee7e90b1b7e0663f4a1f85065685d5c112ea019067887e955fd208c90fa48575d49620808d00cc7e9411cabfe8c00cc29c418a23b76dff4c7e942ffe0c390febabfa62bae4dff37f785d5c112ea4b113d8bd2c3cfd31fd743f4b1fa6139208d6c3f4c775c3f4a17ff061c8235c192e1f576e04874dc112e15d70bab85f5dbbd2172d04a282b5c126e85e973b8777a62ffe160d0f06af024145a1dad04d6824dc106e0ad7061ba2225f3d285e98f0abdcc3f3d31d9d5f64828d4186afba90bce82b742e4609450fd2aaba43dae1d8536dd9bfbca73609db0aed8cb7c11e60af305558256c3fb6172b060d8226d4dd21f292db469ba63f4a0a530471a53a51592bac90ea9a0b84e0cdaae9840087e943e72e8e904eb826145d7e08e337f794e6c13b632df047985d2c2c560aab04ad87f6c2a7294e94564984c4ea8194e9840087e942ffe0d2523f7af6043e06706705208bf13d1d30801060082bc43f4a0b9d05298594c2ffef869380f8224c2eca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16091d4f877ec17f617fb040387d0411760abb0f5d82eec124e0917047d82d1c12ce1e170458b79841909f5c5867885ffd7d8a08090fc89221c1516168b04c5823cc15e615f30fe58246c15360c4b0ab59641c2e6a168d0f4a8322457420ac30ecc89c0b7d8b1d8b05c5823cc15e60a8b0b358346c2d36b6c5aa279221bad8b080160ec9fbbd558a99b92f279f1bca55e9b4504c085f4502b1aac593d8831842f421f73067985bcc13e608f3057987bcc2be60a8b05d58206c3e96082b0b55874ec2f160c3b069588fc46b46c4c4f262c5b5cab0efed8e262d93bc19e184c58ba4857942fca16151c90a14e4569a1dfb05fd85fec3ff608070b6b822ec15761ebb0add82eec110e0b470b5d8259c3c2e282141a2b0764fdde9b450ed089ec4bb3ec9b10fb98275c3dae08f32a3366d16100299b92f279f1bca55e09810be885d54dcde1735047987a54855d83458fd282e743d0a158504eb87b5cd13e5d9f52b0aa6c54161b545dca2ba514182a1615429c8b8ac2dae99b924cf6e5163f4a166105c2a1383d28b0b370bb987ab43f5a08d7061b85515dc8a99b91e55859ac12d608f30f7987a6c3fb6d9f8f722c9ec45c562ce10b1cae763ec8b17e946c26d9162e1a8a44eb22c2eb5af099645840785eb5af09a6458bd68235b8c8bd7b94322c74dc3ffe9f85792282d143b2e15b7762282abb148b154550c27c9163ffec24505ab87ddc3b5eec45044f709163ffecc4504ab875dc3d5e1f1f7622d1e5d5ec2f844e622e211479460c9774229f2d43eaeb8455a42a1984142a99f8fc22c5aede089b84584db87c3c1a5ed784f422c7ffc152eef850b2b621163fb2d044f822c309c12ce9784e822c7ffc3eae0c9777c2858db808b1ebb0add8259cd38248df297d67e162e1a7cb4f7c2c335c17ae08970bab854dc3c6ed785851baee132f0b48df48fc87ad4102afc010fca94a1b770b1dd7408290eb5670a0ab10feb85fa5830ae884d9c2e8e14182a09c96c4285fdb470bdd850febaf61525620836dec2f8ee4106ddd858febb3614142a8f617ac273617f10ad484c6c2d077dc309f585852982a1483be094530ef8591556c2e9a10b7b90c6411461e9b0acd823cc3de609db0f1d830ec15265edf31a078616166ea1858bb9a03e3830b1537051b8775de90a08377d428775d1d0a170d6c4263a162e1ad6854fb09e45bad0b7b975342aebe4166da685efb082df563f250befd42c7e942ffe0a85060a855142c8a0c45664287abc3f5e1d4f0f67879cc1a4aec850ab282324a98e4319045695c3bd90b08ad51fc9837b990b1e375502b5813e90b1f0d4e586d216182ad884ea42d42fc3d76549706138259cf22ef1f8fc42cd80537727b96ec42c58557502ec04f442c7e954a0a0a8505b2856143d0a1f857582bbc143b5e0d1f0b2787a7c2c7217737d82ab6e3de0b165353828234dd40a171f046787f3c2ee6c1b130ab69c163bae0b370bb9a53e3f60b16151c9085feca12e6f86f582c3004165e096f05b782e04c7be084f0ba78573c3ede16a5047485dcc2c06b7b972dcaa3e43bf617fb0564822ec3d7638330af3831e418a5a5058beb854dc3baeaa050f1b828dc7946de05060a8585472421dfb0bfd822ec3d7608870b5d8259db84181058fd285ffc3ce6a1f8ef02d561dac0aadb90b6b8d80556c20a1705be9217bac0b1fa50bff85514188a0b370f39b7d85580a09d6ed02d7abc3f22299af502c58e4149daa05bc8b87cec2d7608bb0f5d87e9c142e170d7602bf0146c0250befe02c2bc42ca60c6d0536af2c3d80b09152b5b6b017180a08ad059b6301610020cf10fd282cdc86321e9b0acd8766c173608f30f79857cc17e60a8b042582eac103609db0bc5830ec3fd61df311f8b6fe417a21fd10ae882604111a080905c897abc2c82d7f9155c85b93aff31fa50529821942e4a1ef923c88754c3da60a92edfcc200419e21fa50538821c4188209810610b8fe4164a3ad0f1fccae5d47f30cf10fd28294c86321e9b04cd8566c11e60af30f7982a2c175609db0b5585e2c187616e51020877143aa65d190404767e62eb653deccfcd525ca17e1ebb06138259de3f348df3eef6c7e6a92e1ebb6e1c647e61802cef905ce687e63f4a0c730fb28d68c18761ef30b798566d6df20b36e77cc2a1c184e09672b6f6dbe6126e1d375a7cbcbe41562caf94d7c90eb575f317d70aa2b95e335f30c150b0aa93e47241caf993d887cb48c9df2f9de7c82f558fd2b2a120ef85f5d64f20a0d648c9914b79f31545667c858541392f8f91c90733e62fae1fd70b86abde369f3359b1995b93e329f3170d407c793e62a8a98f8d27cc5f5c3faed7b937c37e3e62fee0bf779dc9be1b31f343ad0beba03e351f30d195f30adee311f308010fe8a5a0418a20a5104c0854e4184262dec07cc325d5ef209c963f48575c112e9778d7bcf7ee4ab0e15d7044bac9e41562c578cbbcc7e95caf217490b0aa7ee4724256b70f1b8335c17ae17570403a0ee43d760bbb0ed0b2ee412ce0be70f0b87f5d0a722821042987cb5737216d720fda66e43dae95d904eb83494abbde579efdc9561d8af31e37066b82f5c2eaef27905eab25e4c7eed678e4bcd601c50421f2d66108ccac3d36159b05cd823cc3de60bf3054585e2c3be623f113d8a7465d23209d761b087b5bacf308370bffb1ac415fa332b0f4d8566c11e61ef304758756c2ed60c3b1ad1b34e3e4f3d6810feb6c9e78fd20c97046b8335c17aeedb90feb82f55e8f20c9731fb8235cb00ee0211410a9183e8f30c970bffa36e4dbbe5587046b878dcc982b4614bd082df415fa332b108f87a6c2b3608f30f79823ac3ab6176b061d8d68d9a7208376c30b9983bf730c9746dc67ee615e20c150f6482b24192e1f5720236dee672428db8ebdcc325c2ca61fff75dc85dcc3ae609730b578334d37735097050b7aee6f96a1dd745dc72ee7aec293b8c5dcf4ee5e7733921284b85feba773170d49dccb7bcf22de3b98f86b42c411adc3b986708303b0773080737c382eec3c2e4196cedcc30552ec1) (ReplayFast.packedGroup 6 0xdd54c9aac594c3ffe17530eab85ddc2b5eb555064f775579aaa0a570f3b832bd74a9cd558fffa19142f5a1636daaac235c2f5a17d758aaa19143cde8e54c2aade5dd14aace5578aaa2555d4aa17d75322b5e1312ab0ce10efb7c55619c20a0ed8aac2bc4141216970bd6a191342ab0cf10fd28294c2dca17c50fe2820243aa60bed71447395619c2160ec72ac2c7d74a9f6558ece8757413360af30fa5820ac2ed21ed8c32ac78551d2a3600dd2ac7ffc12ee96450f0f7a9563ffec3b8d52ac7e943f0a9054c52ac33843e6df255d12a82f543eae7cb50e9baca5344ab0b9d0b2987ffc15ae1fd76c2a87d7410460c230ba987d4c11ee0c9f04cf8580c2a8a177305d685e4d0c8accb10af376156146e1f570beb824dc166e1545632282eb4f969d0558bebb5e1320ab1fa50bff87c4c3ce6ec3926ff9bfbcf96aaf9504f7aca535f2b1d370bebaee142d5a0c370eebb6ac54962539b380fbd2c55e6209db0aed8776c11e60af30f79858ac2b561e9b0fed854ec127617ab0af5a23e413ae0c4556cab3cc4674a9594d6cac5ffc3ffe55871ab0bfc456d2a090ccacac2bc43f4a1653679887aec2ff609c706338285c6c029e950b6b85a941a2a09c5694a85b943dae162505128334c2c120d3305c482a933d2b1fff1ab0bfc452d2a090cc74ac285d808a1616db4ac7a0dad42720ecb4ac7e9414a616530bff87a0c1586164315d08754c4b920ad30fe28334c528624ccd94ae52543fadd29585288228c132609db0aed85f6c11e60af305f9858ac2e56158b05dc87ee410e26fa905e89b37b292bec390beb8775c15ae0897049b828dd3b021fa50bffa025565421615484a820e5c47235d0c84ac5fa5012ab2a1060ab8613012b0a2d0aeb87e942ffe0c39738a87f5b5e2b0c010b5d8259cbb3e1781141085ba592c1e715f61c878dc2eae0897040087e942ffe0ad70beb82cdc2ee61ead0fd68235c3bae0c375aa2878342c1a63f7668a85984170a639f2f279e4fc9e5dcd158fd285515098ae4c505acb5b142eca1f650632879943d0a158504eb87b5dd3ca1da113d8831842f420a35061a82ec42b621f73067985bcc3be608f3057987bcc17e61e0b04258752c1796081b0ead8336c16161e4b0fa5820ac1a360a5b0bc5830ec17360cf10ece8294c2ffec0150b7885f85502a1d5d056e8320c15860a59062c85e0c2c861f5905ee8754c3c921e4d0569827b43cda29730f4e87e9c18ce08bb0f5d9c84413ca5d9ed40ac76742ffe179d062182aa57d6217997aa085d64e73dc01586788767414a616530bff8244410121e0976f282f9517ca4c390f26b35043cda1d5306998aa042c86176904de82b0c3b9a170304f6b8a9317cb1d9d052985ffd07ca179d062187a8c3ca6beb0c1f2c767414a617690eae8aa051f89ede585788594cbb3e1ebb0bfd8285c3e2e16090f5283474b1020cd306998204c10e617835f587a79610020cf10529a3e9565ca1e9b04cd8566c173608f3057987bcc17e61e0b05458212c3a960bcb0b3582c2c3c961f4b04158346c2d361edb0bc5830ec3be6ab2504c09ba7c18a20b551e1585da42de2db24d972c33c42ffe8d650be887ac43ba2e36562728202452c21d8b04ca823ccae3e166b040d96fe42e6a0ac304669ca1c5741c4e58400876742ca617ff45b2826043ee60cf30b79823cc15e61ef3042582f2c2cd6081b058587d2c10561d3b0bc582445dd4a9ca50b1285cd43d2a1d5d15d0afac4158616d906998338c3b320cd30b5983224102e09ed0f369e13b16cb09957112823cc2fe6166b725278d963ab60b5b0bad823cc15e61ef30fb98342c2e960c1b0f45a64931acb0cf16f329221c3f22da650be0be5941712bec504047e59615e238470676823b42c123abd0efd85fec100e08bb0f5d82eec2d8e15e704b38785c1a2a282141b07799610020a8b0f458262c11e61ef30af987dcc3f96175b0ab5ae994130217551bedbd71374cb099574127699610021f9106288260452c21f73067985bcc171208f3057987bcc3c161d4b05e5859ac3ab61e3b0f258346c2f160c3b0bf08767414a617ff3ea78757415ba1e95064185cd415860a59062c879542f06164305ee87d643aa61e49056985f4c13da29730f3687a7453761fa70b74822ecce2a51eec7d2c33c43b3a0a530bff8279417cab8a50fb9833cc2de61df3047982bcc3de60bf30f0582a2c10961d4b05e5859ac10361d5b0f1d82c2c3c961f4b04158346c2d361edb0e9d85e2c18760b9b5592bba94910e1f9106289f53c101217e10eae82b7419060ac3052c831642f06164305ee87d643aa61e49056985f4c13da29730f369e13ce421eea58678876742ca617ff0f5887744101209114e5285cd43d2a1d5d15d0afac4158616d906998338c2e061d990b598322413da1e6d7152c7a743f4e0867045d82aec102e0d171f63672963b3a17d505aa823342ed21d5d05269bc5c17ba3d00f252c7674132a0be10b9a91abc2e81b8a584008294d7a4a1e9b04cd8566c11e60af30f798782c1516084b0ea582f2c2cd60b0b0f2587d2c10560d1b0b4d87b6c2f160c3b559282604dd3e0c5105aa9221c785617690ee8b6c9617c2cd4104888eb8b564b0801050085f442eaa48870b9a9513cfa9e158d0b0885735ea8215e2de92ef8943ab60b5b0bad823cc15e61ef3068585d2c3f96091b054d8306c3d16096b4c9285f446fb6b6c4cc92c20043b3a098104ca831444006488705aa823343ba2b1810eae82934122264aedf12c200419e21d9d0fffbdf14130209950628ba094910e1dd17112823cc2fe6166b040d87c6c2e6a0b55046687574149a6cef04548328c16da1f090ba07889619e217ff06858762c1222080905f0b10942e6a1e6b057987fcc1896174166a0822a4e3d22ba12fd471096119a0ccd45d0b3504e9de691705257a0963b3a0a530bff82a2c2d16098b047982bcc2be61fdb0fcd855ac2e6a0b550eae822a419060ac32ff787f731f8b0ca30ea97df1618020cf1057885f042fa217557ae282e242de2345f1c238286419da))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x158d0f4687634166a0cc30be9628d610020cf15c1a87a0419220a9105db878042e021fb7701ab30d42e6e17ad5658a1913986b17e9521a823cc3d364319067b82eb56c89a435850582a2d33aa0a2d77c26e0d62fae88350feb660d6173aa561578a87ba5dac1883585ebb59159baa95714aea82cdbc06b0c970fab8335c126e1fff0b1b828dc2eae8bd5044bb2f5417aaec39059b85dcc3a6eb2950eeb85f5c3e5a08d763f487515ec8a0a0d648ca6e8397ab1d37682a62f56145a0897792a87e942ffe1e7361ea68f56141a9610e1eac7c4c17aeec390beb824dc3fae1f574aeaa37539bab85555aaa637563ffe85555aaaacd54181d95d58fd287e14146e1e37066b9f2d42fd2089774ea6675612c24886f4eac74dc3bae17d70fd285ffd770a0a2d552abdd5419faac050f4d8566c3b360b9b047987bcc2be60bf3054582cac17561e3b0bc5830ec1a561df311f89bea5e5aa8ad52ac3bf0e42d5ab755061b62b5745aab2d4f96ae2d548261b2d58f6bbf0e5d2321da14e6a68b562c8afc390b56a7354186e1da16d026735617ae1fa50bffaa955eeaa0cfd0f4d8566c3b3608f30f79857cc3a960bcb059582eac3c76178b0ae5830ec1a5623f13e5a85ab5580a6fa9061b8275d16aa1ed7432aad3c411860cc350aa821954eaa9e50fbaad0c6554a9b755cbaabad542dc997558fd2821954eab1fa5052985ffca98e08a50ea98348ce7bdeb558fd287f146a0aa154c5aac7e9414a25180d9aae4d54126e) (ReplayFast.packedGroup 3 0xa1850fd68235bd96b08d704e4b931411ae1fad4522b34e4bf0d94b5855882f5c2ffee035761c82df4665615fd057e87df43d36099b0acd82e6c11e60af30f7982fcc1516084b0b358206c19b61e3b05858792c1a36169b0f6d85e2c18761df311f88d68c4f6217d7059b85dcd566a1f2d04008f0a419e1ab358fd282a1418ca1e650ac287a143e5a1ed704ebb38d56a6a15e50bf28585472422b4d0bfd87aec12ce98352ecf6d4d62ffee4c56c9a85f443ba291350461858341222f654ec9ac200419e24887062887e44130208090b0885d55ac699135840087ac42fa23c2b04c08265417c20b3566a0823343d460a4ce71ac30dc3d5a9db951eaa8613ac6b0a530bffbd5043c921d530af1877b4d752)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa37066b854dc112e1e370eeb85ffd146a0bd50baba52d417aee035761c8ccac2bfa0afd0f4d8566c83be08f30f79823ac3ab6176b061d8d68c2fae0b370bb9bb2d4141a) (ReplayFast.packedGroup 0 0xaeb87e942ffe0c39056b824dc3a6e1f570fff858dc192e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 24 (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scIncC 3 1 (by decide))⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scIncC 3 2 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 4 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 4 2 (by decide))⟩⟩, ⟨(sz.scPropC 4 2 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scIncC 5 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scIncC 5 3 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scIncC 6 3 (by decide)), ⟨(sz.scPropC 6 3 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 7 3 (by decide))⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scIncC 9 4 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 10 4 (by decide))⟩, ⟨(sz.scPropC 10 4 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨(sz.scCapC 19 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 85, 90, 144, 169, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h85, h90, h144, h169, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b42 b45 b72 b84 b96 b103
