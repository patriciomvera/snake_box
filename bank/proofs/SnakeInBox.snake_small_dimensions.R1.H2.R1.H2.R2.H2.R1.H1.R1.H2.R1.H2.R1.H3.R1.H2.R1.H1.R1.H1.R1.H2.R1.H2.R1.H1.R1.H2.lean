import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 20342374506501))) (.fork (leaf 37935634358277) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79791760605869319544422404) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 122713866717087114120544390) (leaf 48929945346069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846101)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 125736550106432867944038544))))) (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127548389367904913555996806))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402121) (leaf 128104984289417))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64325255864341) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 34638307680279)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))) (.fork (.fork (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57730333745221)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 137826103698209809360273604))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 51132458639373))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087))) (.fork (leaf 61029271330891) (.fork (leaf 52232104501263) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 53331750395921) (leaf 53331750363153))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))))) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))))) (.fork (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704738771093))) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699514015)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153))) (.fork (leaf 70925010313297) (.fork (leaf 70925010280529) (leaf 106389051217826615441096736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15772475619))) (.fork (leaf 15772442819) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 64328208785445))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)))))) (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 141303419363561)) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554777) (.fork (leaf 136905775554745) (leaf 136905775325369)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))))) (.fork (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4440461) (leaf 4424081))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))))) (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13690953804))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16809854c7e943c3a1fe3060e871b411261e830a5285ce4570216d30f1e8718a6a5338410ea3494a666e21ed69c94c300417c209e10520484a6645208649f14c21cc38e615330f99873cc3ee627909914c2ae42f721fb90a878ba24121d24299ca48561a70531d090ff1821b428da35c90f448b52439e608d30a9982dcc143615090fa68238a6b931d090ff18572415da0909044989c8416e52ec984008742414d61e6b04b5854cc3e6614b30499873cc3ee60a730484854242b921e890bd8825244561274985a382e1c59012b498bc68d22266931fa70bcb8ca227a9316dd0fce4b5263a1230490ff1495262f361cba9ca4c766c2ff5294999308ebc412b121498fd2826442b720b309b24c24c43a6215b90bc84a926130a0a629924c25742c052249846085a0278931e9105984b12659120b869a24c7ff42e8524498400878743e2a0a4c9824c21b428da2ce09fc4c23ec39f61d9b042d82d1c170e3b0899c4c26d47ac20b5505204b6262a660b729ac4c23ec39f61d9b042d82d1c170e34409f44c216c39f52e898e9882cc42ea216910e488bc026513086519848f22610f2168e9644c216c127534899cb08766c2ff60b471a2082e1c10b6093b0e7d8e8224e1315b90e984ec262e862a4105a14cc262f1a3909140882d1c3b3639610b474e4262b0e0b870ecd8216c2ff6093b0e7d85a3c7413091d1930825646fe235f10f9e82ad43dba1f9c9c04c7e942b7235e09804c21942e520c5104584bfc63caa09b49bf8c300464c209591af882ad4291a1fc10ad0829026be30c01048e82f542faa31f18fce887c63ed20a409f78c7e943fc61fd304198224a75e30c01048e875a42ad23cf18fce87c64148134f18439829cc2a6614b30e8d825ac7b22161c97b8c300464c20959058c82da414813371860085f842bc20a4096b8c2c2410ca081304f685314398a1d890bc487ca41229367184568f7824ce308010598874c43a8215210b404f1c6180208650fa18239c3eae0c0f0b8f8257c3afe0aff05ff85e3c297e15450bf085784115a3de105204d6c610e60b7319884e6c63c3a1fff061585bac2e6a1535052e87ef24d631e1d0ff182274293a08929158c5a047963152104984b2c6291e1f7d0eef492c610021fa50f0e85e143b7237d11fe8854cc12662e310fb9823cc3e6614b30e398222c3a620b310fcc821643a420b411d684b8c610021d090f0e85424121239510ae4871cc3d121f330bd887c2c3f321ca90b9085a027fa3087305b98e5426fa308010f0e873cc2de615330f99821cc16e60b0b0b99874c416621509048487e6410b214a10e608eb46395216809568c7f2c145615330a59873cc11e627909268c3004148208111868c566c3b361e5a9fa8c85442c3a1e6b04b587ccc29661f7305398e5427aa31fa50b04854243d0a0bf09ca8c7e942f0a1db91988485463f4a17850edc89e446bc23a519c9087dca54a31fa50fe5830ac145615330f99852cc39e61c730f35823cc2c3a27910eb28d7824f231d090a84824243a9223918ae487a227b231d090ff1873b429da1e890b368224a6323159b0fcd8716c3b36085b052d8561c3e8e08871f008a04279231fa50ff187f4c1066176504728224c41231d1b044d854cc1566087305b9827cc662315091708824227a23159b0fcd8716c3b36085b052d8561c3e8e08871a204b8463a121d31059887b2412921e889908c25f438fa1f9c9e08c800414812c118edc87c3a682308d10b4887a22702314ed15704a0462f1a34409808c2b4c39c920118fe5830ac5fc315330f99873cc77c31c730f358cf862c3a23e19af0828727bc31c5b16808a7826bc31d090e9889b84166129e18acd87e6c3b36085b0f2387d1c524126e185e482d243d112ae18e8487f8c14da1c6d1670c7a24112609f305598226a51c31f910b244c3863a521fa49070c71b411253f6186008247464c217a10f8c894842d693361862988d8611a608929eb0c24743d6a09b50fea8948272c3091d0b1d8561c7cc121618e7087c3a7cc3174305a18c98412b21cdd0f9e87e7264c30865043c8796278c31eb504da82d0c2e86173d0a6e87e7260c31d9b0ac3481862b0e0b870ecd8216c160e0b470aa38c08267431d090ff187f2c185615330f99873cc3a361e6b195085874143a36a18a36821b475431e8905768224a65431d090fd2878a412521e889a50c53b4112524a18fd6826442c3a37210b3a482863f5a161d053a8dc865c82166a9390c54cc3a353b218a598246a564309ab0599859aa464317a5048a4f486166609aa9690c7ccc3cd535218ecd82d1a4a431d550fce4e4863e661c729490c2474102617e305f185c8c1146262193a085e4a744308130b918754c14592221848e85f8c17c608a312604908639ca3821845287a2250431da5048a4c086758208129010c204c160e1f070ecd8216c2b0e1e470fa38250c2fc60be30b918cb024b8308130ac382e1c3b36085b058382d1c2a8e38c09360c540c3f393ac185f188b0465831ed30bc948b06123a17e305f182c8c49830b3d0fce4e3062fc620c104a985e4a4183091d0bf182f8c11ba27418b3187e7276830adb0b6d8766c10b615870f838a1042e8525418fce82554156929418599826ac399921418a36873327c83153305354b9061666152a9b20c54cc10e526418599851ca74831d830fce4a906123a08130a8182c0c41012c418b468203268831743142082d0a7083145b057d4a1063b06091d040987e74120617830bc949e062f060b030bc94ae063f4a0b250ef485ce27b03091d040982e0c3f061f9d048185e4a63031fa504e282ea43bb12e81848e85d0c16861d031540c2e0c3f393281848e855f414fa1f9c9640c24741026174305a18740c2e0620818fce8560c2f252f018400874243e1e1e8f1a804ac061802091d0ab4875a470012d01852d8221a6a0316810f4485ccc52031f330b794c406395a147f1f00c219410260a330b1985e4a74030c01048e825643cb215690eb4854643a3238018fce8a006148208871000c296c38b5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32609bdac224c4e420a6a9ddac593410592bb58fd2877a4164a26b49edac7e943fc608730539854cc29661d1b0b658fbc411261f250e7249ad63f4a09c505d487664456b0b0b0f85854cc3e661d1b05658a2d67de21ce4985ac7ffc6e6a0b8f0bbe8523a6e6b1fff0fbe853f43dbd2b35858c85c6463e12335842d87c1a7a6b1ee105204b4d6394617e29a9ac20043a121fa50f0e87f8c12661eb30ab9873cc1016150b05c587cac3ad614eb040d8746c3d3637950b35855ac16660ab30ef987a2c2a5617eb0a4d87b2c64aa3b550f4482f143e9238d50449853b4294a1e830b6987394141a17390b1e8228417f2159d0b0c85a04100626e49c6ac787418061dd90eba8794c16f2175d04668548a76ab08010fd2878743fc61ced0452893e454aa08930be28300c3bb21d750a6085d742d021f211cbc4a956410a1e1c992ac74243c3a1fe30e36829b449b23d91044987a243d0616d31782893e26f2b2379124a8ee563a121fe30fd68307439da14ed0f448224c75b20c031e4a852cc16561d750aa6825343e921e530ff982acc2d353c958bf982a6c60321f48924ac20043a121fa50ff18c39461521ced0a768f6443d1208931d6c8300c4dca168105f48c854165a1e610b6a8b51439420b330ef88732c2d0a0b250e724c856614a38f919f2854ac3a560b2b0b9582ccc3e6614b305598732c3fd617f3054d8762c5a0933e58f0e875d412ea39a50efa8794c39421d5d0ff8829543e921dcb0f9982fca4dcb08010bd4877642b161d8b0a5982acc2fe6172b0fa4823043ae930e58400874243f4a1fe31a128229428ca1c6505928529449b21e890a318224c183a0c031692875d412ea1df505fa8bc94614a3065050085ec42a820bf10fa4828243be62865859985dca60cb08010f0e87ffc2d022aa51cd28794c3aba159d052a854f42b96147d12d2c2ccc15d539a58f0e8726c15361f330a598772c2b160a550bae87762554b1e1d051c828642bb2159d0ac58757429660a9b0f294c2965a8a1f2d0599876aa5e4b08010f0e878d43d2a09950ace85a041432153c9692c20043c3a1d2b059585cac3e6614b305598242c2fe60a9b0ec587d243ca61dd905ae82de4618934258400874243f4a1e1d0ff18f2143d120a6d05e28307429da089306018e9145a8a0b330e65876ac39ca1f2d1062874ac1656172b0f99852cc1566090b0bf982a6c3b161f490f298776416ba15791862c7d042cd120c58400878743aea09750f4a8265417ea159d0b40828642e712d458f39877cc3d16152b0a4d87d243bb21d750f2982b0416f20b709d22c7e946b0a1f490ef982fcc2fe61ff3059987ccc29660ab30e6587fac2b160b2b0b4d873943bb21d750f29876143eba15229ac2c7e943c3a0c090bd887ec439ca1ccb05998782c3d16149b0eec8794c16ba16689e42c78743fc61ced127c8307438da08931042c7a0c2da62f058b9c828342c0a093d0e314ac163f720879048748c162c761c5b17b84b4163f4a0a6d11f482f1418121f489882c20043a121fa50439856ac3a6215310f968202415221e91043085a043a661733059987ccc181616f3167c87a226ff308010fd2859947de21d1b058d85c6c3e361533059987ccc296608730bc585ccc15161d310a9882644152215590b408788412712cf98e76822943f9124f98e7687f2271f30801053082d842d0120f993bc821927ef31fa50ef482c943c0927798b81824943fb12b798b4082fa412712379850e873b46af12d798ede89b626af3161d1c088287272f31fe3113c883843c3a22791f788307414d615330f95875ac60f122798f0e82c6c2e360b330f99822ac2ed6307993548283240f308010e84823442ea21681049985ccc2a661f33043985bcc16621e910f444e6e6123a0be3145c85f8a437309ed0eaa8228c2fc61e4704a38766c2f36080705038541c2c9a1f6d0be64e2e62f1a0b42945cc228c12c61f9c905cc2c243aaa1d030451827742f9a082d0e74853a4399214f0969cc598c17a535398ac382e1c3b36085b05a38551c52413e39849b85cb43f7d36398b96858da4c73174305a18540c748132398432858543fca1fa7121c4d0e639321cbc921cc7afc2fde2ce8941cc516c3a8d30398f0e87f8c2a6208730a39854cc16660b8b0b15875ac2a561db50b3a825d412ba0c030ace8224c2fd20a83056985ce24db31ebd0ace4eb663a121fa50ff182f142f8a2ce0966cc766c2d8d34d98b5182d4a49b31fa504528529455c130d9840087f8c2bda09750b3a8300c10060893052a82bb414022f9896acc20043a121fa50ff1823442ea23b6917cc854cc10e614cb10a4855842d021d330b9982ccc3e661c6b0b7985bb43d120ad31fccc2f1439c92f998400874243f4a1fe30499873cc28d616810f4485bb42ac20bc505698852439ca0a730a5985b2a6d331473059987a2a7533179b056382d4a65331fa50f0e87f8c15fa16fd04fe8733c132215310439851cc2a660b3305c587a2c167214650aec48c66181a1ff5061e857526a3308010535825ac2a6614b30499829cc2a621d310548851842d012a198e8487e943fc60b450ba28739268331ce5120cc5f143cd938198fd485672503317a9052a4c0663a9a1e52900ccdfa42e5a152d055f4dfa63c6e092d0e5b4efa62b1a163695f4c56342a7d33e98f9987dca47d30b910fd2878743fc60bc50536873943e9214a50fd88224c18061e530eec82d742a4532e98bd485a0245d30bc50b488576259d317971874893a62e5a09369c74c5e3451d333a9048e4c3a618021fbf049b854b46b521d3e93b4c21345fe13b6984008742411a217511d34854cc12661cf30b4087a242ac20a6d10a4830746cd30a730a59825aa74d308010e84821cc14d60b31060e8558414da35009c34c20043a36171b0a9987ccc10e617330a9882cc42ea228a899d4c26d43d6a1d5516d4c2f543f3935a994f085e34671229a9847d82bec3b36145b05a38751c524126a98b4185672755308010e7985bcc2a661f33043985ccc3a6238a98a308a2a62ac2) (ReplayFast.packedGroup 6 0x17850e5b4cc8e3c3a1f990ecc859743cd1352384e0829024a471fa50edc87a3a52471fa50edc82ada4247156b055987b2a5c471d310fa889ef24c4708010f0e852a43b320ab69111c73d42dea156d0aa84d08e10860b8d0aa14e08e1376179b0ba34c08e3f060b831fe1c5e4c5f871f9d119a87d1a4f87313d0b7a4ef0e3b36159a95e1c2904678708431ade48f0e10ca1f830ed28250c122a17870a2d875ea63870b8d04fa4870e3b360b071fc44bb0e16b21f389b61c23ec3b360b0705a38f8047f1122c384218250a79873a990ec34b30e10020b310510854c2718717030bc94a30e10ca0813058385c1c3e0e1d9b0bcd8216c297609bb0fa3883e42f261f8318ba4950e3ffe1dbe9ca1c55a41481294385a887a2262871fff0f6b828dc11fa1f369b21c566c148126438ecd87aea74871fff0e758286c10fa1f629e21c20042d0216e10499854cc136528438a99873ca60871e1d0aae89dd27f07080105488e20a6f07257d12fe49e0e10021d090fa8853442d0230fd0f44821a43f2a16710b604a60e52ea3cfc98c1c74243f4a09c505d48e5f4429215310a308f3f43a662df505998772449071fb30b684e20e3d222c031b8187d442d0226dd13de4dc0e10021d090ff18d46475521d310f44821cc39da1533060e824cc10161f2b0e8d821d438da1681060687fd411261f210e69893e258071d090f0e8518479fa0a310e998d46475520b330f4485f2c11561ced060e821d446313dfd8598885d410b135fd842d856ea4bfb1dbd0ace4e7f62f1e34fd127e4c7f639a237f91882854cc6a6936fd8b0785cb415ad3afd8bbf85cb42a6d32fd8eaf85cb4106d3cfd9c548200259fb16790f7c4d3f643ba16ce927ec78bc6c5a1de905b74c3f610021e1d13de821cc38e615330f99824cc3ad61f0b0b408567410d2257d983e8787272fb08730a39854cc1666148b0f458a1f26cfb1e1d0fff823843a621c730f9987c2c2dd608590ecc87f742f79287d8eac85b6260fb08590fee876627f7b171b1f784bef65072153a9bdec79c43e9127bd84008742416621d31054887a4429a235009adec300415421ea10e5c4a6f61802086504098210c2f0617590bc9825b4124a20f91a6c82f643d821ee89a5ec2384126d24bd8ecd82c1a717b35211f004a2f63d921608985ec7e942eca20911f784bcf610021d090535825ac2a6614b30499873cc14e616810f44852441661293d84fa8c4f62e86213d8afd85e6c3b0d2e3d850e858244c7b33e90f354e8f6100209330e8d85a047de20a910b0e8d9a41661383d9a908791a507b1e910fa44c0f616621d310548881e25fbb15330e8d8fbc24fbb08431c5c4ef7614e63e290a5988f7612d60a1c9eeec7f24394a08929aeec7e943b7215b904874a7762b1e0ba90ad7487762f1e0ba90bd74bb765a42161c9b6ecd904171526dd94ba821ca75bb3e410b0e4ab76123a0813045185c8c41012cdd8e8487e94123a1fe31cce8b8743a8a0b450ba287d14118a1fef0e8f8584c4f3a1e470ea38766c28b617d70583854ec12b232610ed4857a416321f3d0a8c821bc3f3a1dcf0f42821742ed21539059782e2c2a66164b05f58de763c461f7893cec204c2fc60be3111085c8c3da61f070bc98967610b61f469ccec24741026389d150e82f8c44421ed3059e82c1c2e0e1d9b0bcd858ec2c8e3261058c8558a713b3d1d0ea38516c2a7632610a8c8dc763f4a15b90f5c8313a563b16c10a848a1942d653d1d8bf188884394608a305838766c1076163b04f4825625c3b081306188c074483a2a1d8f238751c3b36145b0acd82c1c5c19241d85f1888843da6360c980ec8fb4160e1d9b041d858ec3c8e09590bf18728c75e923ed848e888843c8e09470aa38751c3b36179b042d8516c15b6167b05a38236c140e17db0abd82e1c2a760afb04ac8c9847ec21da90af482c643e7a15190fce8228c2ed21cdd0f6e85d0c391a178314868d8b45b5a08010e8487e9410262d710bc987e4c5f5a2aad0b0887844138e0c270b338749c124e15310f42827147b692fad8fd285a5c132e1657040b85b9c122e312d0b0b4b6b63a121fe3055685ab4119e14df0fef854dc165a14e10ff68d9a442912aad8f0e8204c5ae217930fc98ccb4153a169d056f82cdc187e162f194c856bc29c220790a3888832665b1fa513e6825dc3aee0ad705db87edc3d6e312d8a7087a14138a3db510a44d8b63f4a1e1d0ff18230c29860ac30f1782dbc2f5e16cf059282a14138a09050fbc8552c2a66164a93e6c7e9410263acd0a778727c2d3e1c6f0f978553c2f260a8504e2826443f2608371eda8538416613acd858487e9410262d710bc987e4c461a0a2d0bd6875b42c9216c910a6872bc3bae1d2f0527852bc165a14e10f428852414e63db50a5985594629b096b0b0e485363a121fa51ac68593c2cde0a6f0ae782f5c13221d850a7082cc410e614730539854cc166614b30e798746c3be61e8b0bf58526c2d961e891f7888fa26b1b08010e8487e94150a388d0b408d234791a0b3104398f6d42a6615c50e7987a22791b0a910e4882d3a691b1d6104b0828da711b1d090fd287f8c2e661f330b7985c6c3d1208930ae287c945be9230d85848219429e209890a64823244641290d85848204c135a1dad0be64b8362a7629489b06c2c1c3b36163b193082c6465e9220d8548826543ac20b311206c5b0428e60b330b594c0363a121cf30405893e43d1137f584418737412b13bf585398f6d4296608330b65873925beb1fa5049985ccc2a661f330a6585c6c51693ef58b8c8258c110936f58583824ec52913af58451827a255eb1f0305ec4cbd6123a0b070b838766c2f361e470b2382f8c61eb0b3d0ab1483d67d120b869fbac3004297215a10f9c49dd62eba1e749dbac2c2c2e16153305998212c3c963575853c87de24aeb15330a654e5d62d0229758a99824ca62eb1da50a5c485d638e61f330f854b9d616a617929b3ac746c70d215330548821cc40f21d309e3ac24742fc60be314908228c168e1f9d0ecd852f42c76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x321b0fe5830ac145615330f99852cc39e61e6b04798cc6a5ab709330b998956e2a661f330b798ec6a62b70c2b152887ccc3cd60a1c9b2dc20043a121f73047987ccc29661e6b0515828747ed617350f9a87b542d02174104988de6e179216d093cdc2dcc13961fcb0535854243e6a161d0ba68c3aa4b370865048e8204c3a0617030fce82c1c3e0e1d9b042d879ec3e8e3e01141085e4a593724b11ca88926e4c7a0a1c9c4dc24743a8615431f00875f45f852f1b84218750a6e370a510f81820e276370b7305358cc6e4f56161c918dc30042b360b3b0f5d8290416b23f74948dc2cec3d760b590a5c4f86e16120865059485ca42c913a1b8bac87f62543717b10f444c86e1002098d19c54f06e10ca1d5b05ad8766c28b60b470ebd8c7aa403717b11ff5c57c42d012feb8a9982dcc2a1127eb91f58efae3f4a09b905d4895f247d70b0b0445854cc296609331cf5c73cc11e638ea98f5cf804122921eb8ecd8756a7dd73f6b0b764bbae14d6212b1375c54cc3ad53aeb853c85de255d70a1b0a8d854cc156609330e79853cc71d715091db18242261d708010460859527ed7168d056a85cd26ed71fa5042287e143dad2b6b85f88242266d708010fd282dcc2c160b0b0a8487e642f321f411bd5485ae10021fa50e8d85c6c113615330f9982acc16e6160b058585ccc13e61509048487e642f321f411db18deae13721e6893d5c9e4414393bab850d88cac3c3533ab8ff187eb42c3a0a6b0f35854cc3e661d1b0f0d886ae29c61ce31755c2e8c6d570bc3044949aae7c0234409d55c2c1c110e1d9b052d88c127957091d0409857f43bfa15429c55c30043bc23d349855c566c3f361c5b0ecd8216c14b615870fa38221c5901232b8a9987ccc3cd6352b8b0e8287472570a6d0e368bb2a62570b850e91484ae10021e1d0535879ac2a661f330499830ac4f15222b8e848b72c2c3a0a6b0f35825ac2a661f330a59873cc17960c2b053985cd43baa1ced0bfa8ea8c3d112dcb8536871b45d961533043987f2c55961c750f9a4bb2e3a121fe30e798746c75412acb8e8487e94166209310f5c82f243d122ae10579853b4166624829fa5c742416621d310f4882f243d112b4b8bd387ddc7a95234b8f298224a7a970b9710858567c4a971fa50f0e8812c3aca268b0ace85af4649617350f9a826544495324b90f987f8a449708010f0e87b542c7a16811c25c538c509709330a998286a409708010f0e8e62c4022278b9ac5856742d7a338b8b9a87cd43daa09950b404d62e3d2a15bd0f9a4e62e1266173318c5c54cc3e660873053585bcc67c1268b8f4a8d7ca751708010f0e87eb42d2a20a10b0e85c5449171db50535854cc2c55308b8fd287ebc108a1dd69785c300410261f831ec085e4c160e08870ea98254c3b360a5b06038716c4ae60a409085c74243fc61d6b0bb5854cc3e660a6b0b7985c6c7817161d050e829b438da3aa09c05c200416e61fcb0535824242a6a23790b0e828743e4227910eea82bcc166617ca9af9c7e943fc60c330ade87cd443e71fcb0615828ac2a661f330a598746c3cd6091b0b0e8287429c61c6d11b04e3ce41e60b2d0e96872da41e71ddf0b96828da5ee73573046f4ddce68261fa493b9c76e43f493b738fff82c2c39d61d990fcc851a42f7935738596824da4ae70c0104e087704145931738f0e8746c2e3615330f9982c2c2ed634730ace4c9ce3b1a158d0baf4f1ce17a61705054c4d1ce177a35e29239c2644630538738ac687f7a50e7158d0e474c1ce4c8615869039c7e94186608e50e5b8227c17fe16ff185e4cece77a6237891d9c2474168e1f470ecd8216c2b0e1f07154082d0a43671f9b1f59c96747c012eb38b328559411ca3ab39f788b7d43a36089b0a9982acc16e624b384f989cca71670a6b0f35854cc3e6609331799c73cc3ee627338400874242a1209090438871c47ac52d338fd2890cc3fa608330b32855942eca3ef10e8d8226c2a660ab3043982dcc13e60b311f9187a4445c524338b0e829ac45a635190a9982d4474792fd38611879a26fa708dd0fce49f4e2b4a1cb89de9c20043a120a6b04b5854cc296609330e79829cc16621d31054887a4429a21f510f44821dc11de16809969cbb743ee522d38e8487e9414d6096b0ab5854cc29660ab30e79829cc3d960b310f4887a242fae0b0f0bc28a8627aa7172d1d314b54e18020865040987a84154235bd045c8769471860b589b29c804c3c39265385398ef742966314c9929c5eb4159122538400874243ad6176b0475854cc3e660ab3043985bcc39661d310f4482d442d012b938600824742f1a1cb504d08934413820bd50b2687e7411ba082c9f49c73b429a20c1d1b34824c275271f950b604aa4e3b361e469949c2b443de2300c9e49c7fa42d012c938fd288a8c3dae1d850e874a24e16161ceb12be85ef410b12f138e84878743d661cf30eb587a242b3a0ad10f788275418321ca09c89c5c843f3129138ace85ef442271d6b0a99873aa5c271fa50ae287ec439ca0a090bbc87fe414f13c138bb982ccc3c95341384e287b6248271e8904498209460271ca50e724804e7d460a549ff1c742410e614730a9982ccc39e6152b0f44879d416920a749af1c51a410b125e38fd88a0f273c714691371876642ff20a789f71c21942a8a367119b849b8e3c3a14690fbc8717410b122e38400874243fc6089316fa8746c113616810a9982acc10e609f314a1874c276c708010e84851c43f623d638b4087bc43d1135638f0e8de0c10b139638400874242d0217710b9085524129215d919914e98e3a2e08ef0beb8a86429960acb0b65854cc3e6614b3049987dcc14e62fa38a84899c4121127a39b1c854fa774709c70b968739a67471d090fd287f8c7b220a6d0e3687a2411261ca50f7887f227d47175d052e821626d47093104a485dc275471e9104984aa8e76461fa49951c2d1c7b0122a38fd2856142f0a1dd69a51c766c160e38a385a38a042514708010f0e872a44c453f23840087804152239510b1b4ec8e3f0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151b0b0e8287414da3f4b10a887a243aca1ced0eea85c04535e1fbd1f1b826fc4a9535af86088c344148139af8e8c8966a535f1e1d0e8e82c74525d3eaf840087e943c3a28af0f8e8d2bc3aca398b0e9882c842d0134af84008b56c787609089457c20045c5e2d5b048487c842d021ef70ffb8a4bc14d61e6b0a9987ccc39e616eb1ca88cd3a525f161d050e8e4ac2a66380a9717c20043f4a1fff0eb2821142f0a398b0e9882cc43f7a0b210f48873ac2d023f0f0a9987bdc3fee352a93e7c20043f4a1e1d052e858d4746e338f0b4a82654729e0a6b0b35879ac2a660b330f99824cc39e61e730fb985bac72a2334f0b408fd3c3aca1d31059887a447e1d3f4f8400874242a1209091c75854846d45334f8f0e87ffc3dee1ff70e4e8ad2c3f79394f8400874243f4a161d050e871d414da0b310498875943d720bc916ad87a2439e60af30a9982ccc16e61fb30484854842d0216d10f7b87fdc46f1338f8400874243f4a3eb71d07856e473161d31059885a447e1e161d050e8d78417921cf30579854cc16660b7304e5875cc2caa174d0b04854847aa13f0f8400874243f4a1e1d0fff829ac3cd615330f99873cc3ee616eb0f448e54416a21ec90b4082424393a08450fde4e83e10021d090fd28787461ee1d65042285e1473161d3105988ebdc73ee166b0f3582ccc3e661db31cd885e44393a09490b40854842c1139f78e8485874143a0b491af085e4439e615330ad94ebde2ee61f73059987ccc3b6615cb0f3585e442caa146d0b0e4c3de10022d5b133b854cc39e62c770b4087bdc3fee2e770bb987dcc16661f330ae5879ac2caa21778b0e8db5c14392e778a8489c1c1211267785b98272c14d615090b2a85d342c392c778400874246f6e1509048487bc42a421e8904a4824c26f6f1d090bb987dcc16661f330ed98572c3cd616550b0e851b43d12179105a8824c27d6f08010e8487e94140208c10ba082cc412621d650f5c8542416e61f730a9987ccc2f661e6b050e82f242bea16d09d9bc2c2410ca091d0acd82b6c3d760b070b248ebc43f3a15a505c1872e27c6f1e1d0ff18230c298608e29d1bc20043a121fa50f0e821cc28e61c7305398994c2a660b330f99852cc108a1e850bc2855cc2b961f7304b58e6c42c3a0a1d044e852746dae392b0b2a8c3ac14023c169b6bc51b410da2eca9d6bc20043a121fa50b9a87cd439aa0a9519b38b15c612e159505ca8e95c10e614730e39829cc4ca61533059987ccc29661d850499879cc3ee6096b0b40858743e4216090ea485dc274af1fa51e73875942b722d5b181d4b15e10021fa50b4a826545b2e3ce70eb28b56c517616810fb982c843e6609310f358f65e38ea161c96cbc20043f4a08730a39871cc14e626530a9982ccc3e6614b30ec2824cc3ce61f7304b585a042c3a1f21053685dc42c113097840087e9469ce34170439871cc14e626530a9987ccc29661d650f42824cc2ae61f7304b582874742e16811b9387c842c113a17840087424140208c11e0bc58242b920bf09a0bc20043f4a3ce70eb2856e43d722d5b13cd8876c517615330bb987dcc17960b330f99876cc2b961e6b0b0e82874587636e70500877526dcf08010b40859541642146d0bc8824c279cf08011cc58ed9a69cf08010fd2873cc2de615330f99821cc4f3617330eb28ed9e3a622dbb05984cd9e10021d090fd2878743ffe08a90e5482aa42f8e1de70a3b859dc39ee1ef704fb82fdc3fee080f048085c043e3a1c9d1f438a71c3aca1e850ec28e09c5d4e1cf30579854cc1666087304e5829ac3ae61d310b2a85874143a174d05e48f5425d4f1d0916938dc9c14d6166b04b5854cc166614b305e58572c14e630eb0e98821c43d1214d10eea4dc9e2c3a0a1d0ba68d7842caa147305998572a5a4f1d090b048989c2c3a0a1d1af08572410e63d510a99855ca4c4f1d090535825ac2a6614b30ab9829cc3a621ec905f84e09e3a121695153d829ac2cd6096b0a9982ccc29661cf30f39829cc3a620b310f4887a242ee228bc94e3c7e9410ca26530a8482424618e1eb71f8387ee44e8e2a7b1243829ac2b6e15330f5c873cc5c2130c78fd2885242b72279b14218b8424e8f0c010fd2821943eb21fb91f838ad2c54f6160f0535878cc38fa15330e798552c59362e11055b829943d7215450adb82e0c3a3231870e5e8721c150e16870ecd85e6c10b6163b0ac382e6c2e7617470add8e80414b209430ab48b54c148131878ed18258c74f53e8785b987dcc2a661f330e7982f2c3a361e6b0b0e82874690f3d910eea4921e2a12090911fd8c41c2f6a3f0793cd854cc39e62707998382ccc2cd6331a9983c74243b6615cb0b2a821c43d1217910f64824c2620f08650ebb8ad2c2d2a2a7b0b0785ddc14d61e330a99873cc59360ab70fbe88b0c123a15870ec38766c2f360b070a4387e743ad233fb84518277247f71fa50432824743fc608130ffe8740c3e0617030fce875dc160e1f0715a58766c10b6160f0f2387d1c3c6617930ba98a9ec14d6166b0a9982ccc39e6154b0e8d8526c59362e11044982adc14ca09650e3687df42a8a1e530ae18778c3b461e631d3dc24143f6d2a7b91158287264f71d8d143d8f1ee126617330a9987ccc2de635b0943dc20046b761f73047987ccc29661c730515874c4166217350f9a8b6ee1642283a9addc5424121226710e3987ccc185630ba9f5dc561c3b0e0b870ecd85e6c10b61dbb0bdd8551c3df21de304b1859e271772d3b0fce4a2ee7e7630bb8b9a8e8ec3e693f3b8fe5830ac2a661f330e79879ac6635333b8474820e246771fd10a4c872e25a770b070f838766c10b615870fa38f8043a853e3b8474879441071363b8e5c898ee3fa20a409d1dc20042a12090904608f0ee3e421680961dc20042fea16d504988a0ee2e821680981dc20043a120b950f4a85a043e420b210484824c42ee61f73059987ccc3b661e6b0bc88c76e1692161c90edca36c3b1a265316ad89e6c2a6617b304008c56c6cb617350f9a854243daa2248946dc26345ab6) (ReplayFast.packedGroup 6 0xb070e5d9c982bbc30865048e8204c2d8609c33d70830542dca44810ac38761c170e1d9b0bcd8216c16761ebb0e5d873ec3fb217d50bac8cf0c15697ae1b4709e3843b360b3b2a7087be499421cbb0b5d85e6c14b614fb05fd9dd82a9c31fbb26508216c157578e185dd9bd843df168e18ec382e1c2f36085b0bdd857ec39f677610f7c5bd8611f609fb3bb0daa842b9a09f4b3b0c54248ec30b730479854cc29661d6b04458d58aa6c30865281094a843c2a1ee522408c2ac2b0e1d8705c38766c2f36085b056d82cec2ff60807058382d1c2d8e08db061d872ec140e0ac7049d873ecd9425461055794984e4c3732135605498618020b090f2882544148216492630c20a418527fa0aa30c300416121e5537d08794412a20a410b24820a4185265a13fd0d1b042faa148cb7d0c30041612091d040987f64107260810bac825b42ada17930b248210c3dda08290a4699d042faa1f9d0e7482902cb430c0105848204c3ca209510520853c42c9208290614859342faa148d055a85c34537a17830a7a85e4c15460c2cb550c30044ed209a10e5a54a86e94216aeb150c204cc1027e4104b685e4ad943337114a453286b8821fd8ba50d4c843a7e1e5521e0830041026448118558561c3b0e0b870ecd85e6c10b60b470563873ece50227690e5a85e4c13427e410f2882902e6434321048e54c86f04243c1269050c863fb208390bac853a455014d2184f691204170e6521842d8781c2959792184a882b22b24308130e788254410727e410e7c8b9d2824374210e7892882bc430c0105848c70c3ca209510520859248d8217d105148523294430b0904328204c13da74210b2485db43d4a1553167e5d0861026095105b69f9042f257821858482194102643c13ea091202a0430b090409826b4175a173f04d787954ef831cf504fd857ec17f61d9b0bcd8296c16760b070ec385aecd38143c19f0082d1c3e8e08c70ecd8216c28b614bb0ac387c1c117669c1a3608550a93831d9b042d82d1c170e41c19f0091202fd8329010bb557b0629d21ea304ee53b06123a08130bc18760c7f8546c1848e8760c10867340b560c30043fb20839366085d6411d2263abe60c75ac4ab6176ab660c3004123a09430ac38761c3b36179b0acd82cec3d760b070e5d87f64107217590a74823a439721f9d0a4c82902ce830b09048e820a41852148d045e82f4ae68317590fce853a417b143418e968237afa8315870ec385e1c3b36179b0a2d82b6c168e0ac70ebd9ca04122a179305d29f90412a21648bf20c8f0ccc82179b0b9d872ec743556418fb085a02cc8308650409825ec3b0e09150ee98250ae4833b210445549061802091d044a872542de95c419a1185d62d8832d5b145d85dcc3ee608f30a7982ccc3e6614b3055985fac3cd60a2b0a8d858743e6a1ce30629875743a455781a3c087e72cf0314b3044551e06171a1d830aa156e06402217351e7387cd2e7030c010584874442e220a490a739b6063fb23e013ac0cd4842975558185a38766c8b030c010f2d858ec29760a5904ac8dc6c10721ea10f2883042bd0374810b1b5ba0610e60a730a99852cc39e6096b1a7882872b5032cd90ac35aa063f425480a540c5384c901728184b68d362a5030bbb0bdd8766c2f36159b0f1d8e2ac12b174818a70952063b1a648198ad9ec0289031f03042685d0ab1031d090fd282cc412621eb91bcd58206109a40818f2a87c0c52795f018f0e87f8c39860a4cbb80c20042a1229ff0ea0824c2f60308010fd2878743ffe3ad713e7854d42fba357f050089bfccc0208730e39829cc4ca615330f99852cc108a178505e58746c2dd6096b0fde85874143a1d1d058e8d21acc0308010e8487e94d8021d650e9882cc43a8214910f4487b2417922e3cb600cec6c2a6617b305e59a004126229ff15ff8cb4ad00308010e8487504292215090f4487dcc3e661e6b050e873b43ba92bff8fd28a7fc3ee61f330f358cfbc143a1eb91b7f4a7fe3a121509048485ec43d921e889b7fcfa7c3a1126ff8400874243f4a1cf30579854cc1666087305b9829ac3f6617cb050e8f5fc3aca1eb90a84824243a8215c9174f824c27aff1d310bfa877526aff2aef18bf873cc53be3adc98bfc20043f4a1e1d0fff8e4fc2c3a0a6b0b35879ac12d61533059987ccc296609330ab98552c3a361db30af58526c3ee616eb05398e544637e1d650422874c43f7a0b210f8e85a02637f08010e8487e943c3a1fe30fff8d2bc2a1209090e5482aa43dee1ff70b8087c745c221fbd0532825942b721e031a9f824c43d920bf1048282d8c2f46234a9a9fc7424129217909c9fc20043a121e1d162f8f57c4ca62d5b1d8d830e44e3e15330f7b87fdc2e021f1d0bd98746c493e33df049882d242f221db3059985dcc2cd627aa99efc742454be17090ea485b442a123d91124d4a77e10021fa50f0e87ffc39e60af30b798917c2a660b330f9987ae42b66087305b9829ac39d617cb0b99874c4143a0b211b4f85a04108a17850f8e87ef27abf1d090fd28787458be265316ad89c7c3e3a15b70f5c874c416620b49152fc74247e1e1e8905e48287258bf1fa50bc28f47a48bf08010e8487e9439e60af30b79854cc16661f330ad9821cc16e60a6b0fd985f2c2e660a1d1b4f875943a620b211f4fc2f245d3f17f50b684da7e10021d090fd289c7c2a1217010ea4877542fea3648924fc74243f4a15b91c04874c416620a1d05a48fc3a4e3f08010fd285a044bde0b2113844f47e10021d090fd2878743ffe1d65042287614731633ef0f99825cc3ee616eb0fde87474163a1f1d0b4087c84164216090e988752410e60a730bb8854cc296636d711ee4cfbe38e61e6b11f04f7be1612164905e88ecda4bdf08010e848d2bc2d021773059082ccc12621db305a485e4255df1fa50f0e87ffc5ade08730e39829cc4ca615330f99852cc108a17850b75825ac3f7a161d050e87474163a392a96b7c20043a121fa50fff8fabc16e61f730479853cc2a661f330a5982acc39e60bcb0eb5879ac3dd6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f298400821cc16e61509043898ca42d0227330ba882bcc3c620b330a6c85e2c3a7163298e8487e943a661733059987ccc2f1616f30f4482344114a1738ac94c5bcc39662732a494dfb043d1171298f0e824cc39e61d6b13998567429e63e3705598546aac53146b0e35854cc16660b730e9982bcc4e6572298e388ac72a4531e1d2564854cc12661cf30eb589ccc2b3a08f333c0895f2885338bb048e5e0a610021e1d0a54872a410ee14f70f7b87fdc15ae160f0bbb85e6416161f0b0445854cc3e6614b30f35823cc123615090e71821c417861f4d36e4cbb2c10394dc990089ec02eb93168114258738acb9308710a84517263a121fa50e7982e2c3d1208a5046882ce2c39314f31399507263fc61d1b0f4d85b4c11254ec98b5b87f9c4a5156c98f9985ccacd931fa50b4785e14126d5ac98599877cad59314a5044952b263ffe2892b964c210c117152c98ec18258c397942c98a9982ccc16e61d7315b5533265546376b0427553261436161b0a9982ccc39561e7304d597c043ae20accb064c74243c3a15c905768242429e60ab30a8d8f8dc11c61ce305ee8298ad69317d5052052d262c920b6d0bc954d261802091d0574857048ba21f9cb6a4c300439ea09f50f6082ad4121a160d0bf8858a2d2930c010432824743f720c25332485aa4135216f70efb8283cdf220bd8b324c2c2410265ab12cd890924135a0bad042f82dfcef814249860082474901245890a4a87254152e155f0ec092c44c6120a5104a89c8c487121d9b05a38f80489021d8705c385e6c10b608db0afd8541c12b61cfb29d882ad410221cf1271850e2610ca09ed04fd8241c2b0e1cf52240858cc2ed94589860082c2410ca09ed3e8487ac42b6208d704c085624c6127c89060a87914128a5e91224082944170e085b04ad873ec3c0e08110a56826d2f91308650f7c82be429d2096938448766c2b0e08472240878cc2c6609a2b844c2474160e0b470fce8f80489023f890ec382e1c2f36085b0afd8541c12b665b104fa82f5414a27430b184c2eecef2217babe84c300410ca091d04099302489021e33060a8806487821f430b618270c101e1e5f0e7f85ffca6e2460905dd9e5c43b361e511b2151826180242090b7c823a414821cf10acd8766c3eb54209848e8204c2d8609c30f7c53026180215870ec38766c2f36159b0e5d8f8ec14814809860082194170217810f4092fc4182a0945224082e1c10b61cfb0f03827b42faa14ad0e5a52fc610ca417122408550c3c6609e50f0a858ccd3e23e0105a38766c11f617d52990872d2d3e31fa5048e8204c3e8616c304e18203c3cbe1cff0e5f85ffc125a53710e9494bc43bf66b71042d87eec3df152f1860082c2413da4f7105dd85eec3f761d9b0bcd8216c15b61ddb0a7d8741c2c92176d0e7a85f542fa2150d055a85a842c514f718fd285be412d21f8f0fc2876e48ae214b6b5b8c77ec10b614db0e7854dc63f4a09513cb885be412d214b71bb587e3c2a521db922b8c238492e1797185dd953843b360b3aa4b8c7be42df20bb10ed499d8282e30b09048e8204c2b0e1d8705c385e1c3b36179b042d8516c2b360adb059d876ec2ff60b0705a38236c397617bb0afd8541c39f61d7b203885b0c13861ef90e7882544399209f4a038c300410ca3e0136d887b942faa0ab5055082c248d826cc10a468254418521648a9d8c204c13da16f50e7a82544f3616db1843282454824217d52f10596c6102609ed3cd8c554c2ed959b1848e8204c13da0bfd0bfe8564c39263cab0ec385e6c397615fb0a8387f6439ea09510bb656ac618020b09048e8204c3c9a573105ce877f417fa17fd0ac98255c795615870ec38766c2f36159b056d85fec39761fd90f2882544148216490bea85f443e195731860082474e4a20a510f2882544d4a254310a4a872542abe17813918954c411f649c10e7d554c6156a1cb53b188766c168e3e0122408761c170e179b042d85eec2bf6095b2318538c612d215f8bb18c796c177609fb2318c204439ea096904e6857342bf172318432830543c8a448105c38216c12b61cfb3a18c204415695431843299b44102a0c150b7287914890215870ec382e1c3b36179b042d8566c15b61ddb05838721c168e148705638256c39f672812f6085efc1802091d040985e4c3f3a79d105c0820448ba30bd5055a5e74618020b09052085924180208130ac187f54156a16a1055087a842c5209d30e5e59b462f7e0c0105848204ce2a215870ec385e1c3b36179b0a2d8566c15b60a3b059d85fec160e1c8705a3872ec2f760ac70fed875ec7c0272810bc995d441482164926309e082aea30c0105848247413da1eb10ad882e0417120af90a74825a43f3a15830f949d5429aa30bd50e5a5d54610ca0813048a88f0c2ba609a50e4c82f5439797151a2408550c7c020b470fa38231c3b36085b0a2d852ec3e0e08bb23605e9463f3a173d0e5a5a94610be0b7f28105c94616120865040991144135a0a57042f82dfc81021e33060a94d8288a30c01058492c44c1221eb10ad88235c13020b812f489ee44df2314bb0e5d9de463b36179b05a38761c83817b91841c853a4bb221d9b05dd8561c3df215430b5193b02bb23091d059d82c1c168e73210fce8f8042a8660811fc48761c2f360bd50bdd872d4139a1ef8af48c2194123a0815060a87914890215870ec382e1c3f0e1d9b0bcd8216c14b60b3b0583872ec12b61cfb0bad87f64107217590a7487e7417aa0ab50408877442e616091860082194f8226d11060a912042b0e1d870ecd85e6c2b361cbb199d8290296230c01048e872542abe524113e18e2f413f56d11860094444107208e905208566c3f361d9b042d8561c3e764ca0a888c3004123a08130a5d872ec15761d9b0bcd8216c2b360b470ec387eec148244810478823a47c0216c30afc5f046180217812ef095f84878244810ec38952410ca15870ecd8566c15b60b3b0bfd82c1c168e16c71f0098a843dca6fa0abf0c2194182a16e522408c2ac2b0e1d870ecd85e6c1676) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8504e796414161208650ac385e1c3b36145b056d875ec2c920ba5048a83094bb0b1faf1c75872da9b0b08ad318282d0c29061f8313ce8791c3b360b0705a38b2049c0a0c4f0b27877a42a716e85840987d64f90a1fbf04568d9c4c60a0b430ee993212950b2ae105c882a343aea26e51b295f216168e1d9b0ac396412990b0865048e87efc115a4e05318282d0c2b06279d0f238251c2a8e1d9b0bcd8216c3b760b070bdd829ec2af61679156e87e74122a085d0a9296be49591630592e08d4e440c22d3aae82c78743bd22bb50ecc871e42cba09053c82c2f742b3959058bc182d0ad20b1ed7040087424a20b09090a8485ec4129216810a90878c29c0b1e6305f18791c128e15470ecd85e6c10b60b0704c382e1c761217433e02c86e411055c05848e82d1c3e8e1d9b042d8561c3e0e26c10ba15601610021d090b08824442bb150058fd287f8c3996161b2dbc87392dff31e1d0e8d85c6c2a661f33058585dac9df21f99042c8589c2fd23818b1fcc7ea410b143f98f0e87f8c18a61dc33754537e63fc608930e8d854cc17d60a1b0e918738ad3f308590fd4820043c3a08590fcc85ea42fd20be92c7c53be62e661f0b0bb5821643f5248f8bd7cc22b452415af98400830043b5217a904fc85a0411e20c210520573e610021e1d042c87e642f521fa9040c87fa4b1f35fa90ace5a3e6456a1fa4a47cc7874e8d2159ca87cc7934877242692bdc9dde43b8e09e73c145dde6172e7b78abbcc787414d643a90f355ede62b3e6d78adbcc534c29c56b799fcc87a2296f31d090fd287f8c2f921ca51bda82072baf30b0305a95b5e610021d090f0e9b9e4c4321f99260c878f42c221e112d1c8538aa2f31fa50ff18224c154a17c50e725b9e610021d090f0e87f8c8cd2159d042c87e643ad60b6b0bb582ea42a660b330f9982dcc14361d0b0bc585c6c29c61ce33f0c82f0c3e9a08930a848534c3ea617a334f48784412221d01059c87862af731e1d0f4e826742ece0b570a4e919a4ad52085905d49a7a2877308010f0e87f8cd1b274b90f4e8230c3986176705ab82c74293a3e3723348286c2c361e1b042c87e642a660b330f99824cc39e61db30f05826ac38e60acb0f359c664b332146d0fd685a042f221d210f185d2e610021d090fd2878743fc66e390e40852c4156216b10f009c8e41436161b048d854cc166614b30eb58746c3d361e0b0f258572c1356088b0515821643f324a390b6682b342eba086d0fd6856743cd20893062a824f43c7a0a3d047c85cd428ca1ded0b695b8e610021d09311c858443c221601391c968e63c361f332054528e63f862fd2b91cc738c3f867c58b11cc787486b244390a9982c2c14361f990a71878f4f53144398ff1824cc39e61cab0eb58746ca3b25fd90e719e3646d555fd98400878742c361e1b048d82ccc3e6614b30ed9826ac38e6088b042c87e64b3b21681060c87484a132159d0fe185d743d9a353f0f185676610021f410a6082934399951d98400874243f4a1e1d0ff1851b410da1e89044987294f1b2161b0f0d8246c16661f330a5985d2c1596088b0e72821643f3208250a349936610d263a90ace5e36629c60ba33d4c5a3663f4a1fe30ffb8a28c1616170b0f858222c2a660b330f99852cc3a36174b0565879ac123614e30e7182f0c18464398a1acc20043a121fa50f0e87f8c3a2a1f150b2f854042e3a7c59050d8586c3c36091b0a9982ccc3e6614b30e798746c3c1609ab05658222c10b21e69061185b34299a1d490ebc821b491317c598fd287f8c29c61ce305e18308c9f321e69042c82c2c2e161f0b0a9982ccc3e661d1b0ba582b2c3cd64398a7ccc7e943fc6160b0f058242c2a660b330f998746c3996166b0fa590e66112614d3046987394103a146d0412556662eba1c69059a822842d015999840087d04298216ccb8ccc20043a121fa5040e82b34299a08c10f34825c43af21e890be487392f5331d090fd2878743fc61ce33f0c87f0c17860c230a36856743ad6176b0a9987ccc169614cb0b7985c6c482548998f448c04c112550998e84878743f5a7e19050d8586c1236151b1dd5854cc166614b3055982a3412661cf30b15875ac3ce6152b04d58222c29e627330eda8567410b214690fe185d742aba1c690f66855d412921d70bf0cc78743fc614e30e7187f0c1786159d0eb585dac2a661f33053585c6c46c2081cb10cc222c883214b305e18246c39c54c198f0e87e64e8d21e3d1c25510663fc60b0b0445854cc29661d1b048d8224c174614e2bff4c21443da20a40b7f4c7634b7014fe9856d8c1842db61edb042d8296c3e0e14c73ef452fa6298e3b08b9f4c5634429153e98fd6826342c3943e98ec68e62afbd332811d84577a616761ebb1761537a62b361c5b0ecd8296c2b0e0887194085d0ad3d308010e8487e943c3a1fe32334821643f3217a92fb4854cc29960a6b050d8f8dc29c61ce30ace82f0c16d6176b047582ccc3e660ab3060585bcc2e361cb3044985a0429a608d30b908748439ca081d0fe485d243d115f698400878743fc609330a35875ac2d02159d04508230c39861e131f1b8586c3c36091b059987ccc29661e730ae5826ac3cd60a2b3b34945a418aa1d8d0b9a545a63a121fad0b0e82074a9920a8d0b8485bb2ecd314cd0b66851b43ae146698f0e82c2c111615330a59875ac12363e370ace509a63f861fa90e719c90410b14c698be28224ae8d34ba90400551a610021e1d05b982c2c66d661a904848542410b2159d0b9087d04bf5308eb0b4082acc396577a985858222c2a6614b3049996ea639e608f3139952ea610b21f990bd498ea618321680a1d4c54cc3e661d6b0f858786c2b3a5ea90fcc596a63f861ce33cd4c286c2a3615330559824cc39e661c8b0d4c78741436336b2f54c78f429c56ea9840e85674ed5326eb053555aa63c3a71290a9982dcc14363e370ace85dac11d61f330559964a2f9531e1d0fff8a44ad95308013f94854cc12661cf305c585a044e6617510fb9874e43e6614d92054c71cc3c61) (ReplayFast.packedGroup 6 0x168b0f45854cc166609330e7985dcc71d574f5848e8204c55ba15e30f698c3d2b1eb0b433a1285d0a91eb1fff14ee821643db217bd12d287a2abeeb08010e849cdd429621cb105ab8fbc43a36153305b9878242dcd7375ba9a87e8492ea1ce70b0782ffc5bea1cb73abac200410c24d34b2bac566c38b61d9b052d8221c72c149758409822b4a8ea146705338295c39ee1d7f05499f4d45bea0b430ba1971d4a4ea1d9b24da8f3f4131d52758acd82c1c4442352923b2571d610ca15450e9b8e3e4131d5475840087424cf6a0a110f08824443d8e17270bb39f4d47de21d1b058d854cc1666168b0bc59ec52cf6b086504099ead4114e1f170a3b85c7c2d262df53e9a9d6d42a8a1fd71c7c85c3aeb6b65b51e7e85c3acb6b0b430ba1926d43b36159b2aca526d61802091d0b1d823ec3d0e09590f2c89da43d6a1cdd0f9e85e8456020882bd5ade25410ca1e1d0ff1859142a8a09452f9a82674118614c30561822dc2f1e17af05b78e3e412661d330a9982ccc2c961d4b0fbc8266412095f358400878747de22df50e8d854cc2c960beb319a852a415521f1d1bce82edac66b6d351e7e87b5afa6b15871de195452da6b38f90b47534d612c21680ba9ac3004161208653fea87ac43b621f89042487b1c3bce1f570ac48735c7de22df504568746c11361533055982dcc13e6623504a287b9c71d61e16b11ac204c13da630505a185d0c4f3a1e4704a38766c2f360b0705a38281c2a0e3b09156e87f343aa61f6cbfeac78743fc6659504ce8230c29860ac30bb38239c2e3e1d7f058e8527417fe08ad216a82dcc2ee61f730a9982ccc3e6609330e798552c3c961c73236a98c141686279d0f238766c160e0b471d848b2043c7e73e90b6751b5610ca164504a2822dc16de17af0a828ed8c11f142d5843292d54116e09090a849a3542a8a09450bc785ebcf0aa4f54b46ad8c141686279d0f238751c3b36145b058382bec51d14f558e84821942c8a08b705b79ed5612121fb104f887a2296ab3c711f71822dc10021d090fff824242a127855362a824cc2e6615330f99856cc10e616730b0582c2c2d161ceb25648722c2f7a1f410fcc989542f5e21dd0fd887a243d9235b10f18856346a7d6255843282514af2a63051a245b15610ca38eb0bd782514c60a539505a15e15610021fff0e7985bcc2a661f330585873ac959217330bde87d0472261680abcac74243cf217710f34825242bb21d590b1c878c2a72b08651c7585ebc128a367113ce8791c3b365595858390d92cb2b0b091f789a3e45bea1d1b058d85c6c3e36089b0a9982ccc3e6614b30559821cc16e6168b04e5824ac2f161d4b062585dac15161e2b04f993c5414220c49052485f1c15ce08ad244a9e256c60a0b43204a89e72912b086504a28571c71d61526a04ac791c3b360b0705a38d1029e2b08010e84924542c221e110f185ec5610260b430ba18520c3ffa0b392c028589c184e1f830b818740cea2b23b30bc9554562b0e0b870ecd8216c160e1cfb23b25245610ca44e52f0a873dc3efe09452ad257856f82a160f0e5b820043a1208651c75824242a121faf062287dbc2be209f1150d85a02f82b08650b2285514128a08ad145190a947a225be5040083004cfca1e551fc49aa84148216410b40824dc71d609090af8874bacfcb79e50f6b94794e5c95be58e8482c1c3e0e1d9b042d823ec2b0e1f4705a185d0c99ca41e50f4491f14a3ca79e59c75824242a121caf0ac68b842a3cb16370ac68f12283cb1d090b849f39417ae1ed7397287954d542448117858275c2bae5d05277c5cb962c6e158d11718fc8c16617ce59c758242413e21d2ea672c3004136a1eb505aa9ad2289cb1d093a3285c24c2ca676505838766c2b0e1e4705a187efc115a279d0bf1851dcc5496765bdb287efa8ecb338906005ed96115a636505a190d9444422a930acd58d962fde6304a1b2c2d0c44421e470aa38751c3b36085b0a2d82d1c2fb6157b057d8a3a472522d711a205859639ee1f7f04569f694168617432032888843c8e1d470ecd8516c2b360afb3e92820fc51d253a50e9b82fb445c629ff0e985d1963a121e890f249169439ee1f7f04569f6941686174337d290196160e1d9b0f2393692df4b22210f238751c3b36145b0acd82becfa4a083f15708a3a4a74b337104c7856345a657da585c38216c2a8e4da58bf18728cab4b09af1c75874da8b4b0b09040994b148a4a08ad269287314158a14770b4995a94170e085b0aa394a92ad4b0b430ba18520c3ffa5ca505838766c3c8e52a58bf198a96394642a58b978e3ac3fad5ca591108791c128e1d470ecd85e6c28b6159b043d8261c2a760afb3e92827bc55c24f250b879b284f8094f25848e99094129e15590e818ba043f3a0bcf059e87cf42a7208850ef4851bafa4b091d0f2a8540cf4a14d25b18282d0c4f3a34a30f23514961026149f0b0796f14168617430ffe918943e0e085b0fa385e4c160617030a9f9cfa4139d4625940882d1c3e8e1d9b042d87e6ccf8a69053012854fc55c2642504e79d0962e061d032760590963c3a4a85277c82e443b6a1dd90aba85974503160258f0e97014890215dd04e7856743f5216910eec59f1666e23960a3e2c2c0c2a064ec0ade2c2c2410ca08130ac38761c2f0e1d9b0bcd8516c15b61dbb05a385eec158e1d7b0b2485e4cdd8a0be50e5b881cc71d62be90fd782c0ce5016ec58432872dc71d615090fd782ec42c4a16a3048a87be43d4a1678a962c204c1326149326a293d142c1e59050ac382e1c3b36085b0acd82c1c127633710f2c82564bb0a40c586008247416d217691e7853d16123a08ad31828fb8c168617430ac189e743c8e1d470ecd8516c160e0afb0fce8537413694d45860082194123a09ed14519a414ff0a0be52822822b4c60a0b430ba18560c4f3a1e4704a38751c3b36179b0a2d876ec160e0b47046d85eec140e1507057d8ab74fbd21f9d1640938143eda14dd0e6e859e4145a09b50b7c8270429e15045840087424a20a1cb6bfc2dba142ab2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64dd8e84824cc2e6615330f99821cc2de60b311a08874c281bb08010f85830ac3f3208a10b9a5dd763a120b310e98852448f597b5d981e8ca6440f208d104ca8ff8aa6bb751d0b4085cccfcba43e8aeaec787414d61e6b0a9987ccc12660c2b3caecc86c3e6a1e950ace525763a121fe31f788f02ac2bb176b10859f9763e663fbcaf2ec74246d421fe2a72ec20043a121fa50f0e87f8c3e6a17350f6a822843f320b990bb285d74143a161d0ace85dac42161f330b2a85c6c6d41785d857687a22b0bb08010f0e873cc2de615330f9982c2c3f9617330bb585a04b6da1f350b9a87b541142781cadcecfbc4e73a161ca5cec2e543e69739d9f788f6441439639d8f0e96db4f6d97d9d8e8487f8c155a16ad0ff65d67629821f33061587cd28b3b4e9d2b0e96db43ad6176b0a9987ccc14d616f30b8d8fbc467de161ca74ec20043a121fe3364e82ab42d5a1fed0f35825ac3e6614b30615829cc3e6a174105985b27610021fa50f0e95c742eca6fe91008821cc38e67e6d0b9a854cc3e660b950a60875ac3e16159d049e82e62ae3b0801358e9f9b42e8214c11efe5ac7610021fa505989bfa4168216650ab29a3e410b16d1d84398bf74dd01751dac8e9a0742a661d6b0e8d9c872b23b1d092db6875ac2ed622530a9987ccc10e60a6b0b8d82cc47de231daab0ec74243fc60aad0b56821fc3fda76a92db65c87610021e1d1f789bfa440221c733f3685cd43e6608a10f6a87c2cf03b159d0bae82e62d03b0801043987f2ca03b1d31059085cd2803b08650bdc87ee43b9e45ed0f275dfb63c3a09330e99872cc2a660b33055987f2c2f560a6b0e35823ac2c3a0a1d2db6879b43e6a15951f75856728bdb080130f685a04b0da1c910f4589904166161ed85f485d443a6236dd049c5bbb610025b6d0ec6875ac11d615330559821cc2d161cb30e98961b4aed962edb18291f341686416d1d845b3b63f4a0c3333b6873944aea1d6aa276c870c11f578ed8e2d8b404ee5968edb5e685d0a91db09090a8485c843e821680a076c787416161fcb042c85d743e69776d85a085a02aedb17510b4059db65af21e1ca3b6d6db43e697b6d9fb585672b6db7a6d0f0e5adb63b6a1674a5b6dd4343c39736d8fd2873944246161ca1b6c5d6441f17d6d8f238551c3b36085b058390f32aadb0801043982c2c3a621d210fcc5a5b63f5a14cca4b6d1f34c60a0b431640905b6707a279cbf36c787410e61c730a9987ccc3ad60c2b0f9a9e9b6177a09bd0ace5a9b6123a15870ec38766c2f360b070a439cab43f396c6d8f0e87ea410b2145d0f6c591b63f3a15030a5182772b0db17a90e4885b6290db4fe928568756c2eb61d9b052d82c1c168e1f871d845deb6ec5a09bf35d659eb612461ecca3d6c53443d117bad85f485a02b75b4bad1cb05aeb6177e59aca5d6c766c714573ad8ac382e1c3b36085b0583824ecf3596dad8e7587bac2a6614b32dd4596b6180276ad05845e6b666e2652cacd6cb7d47de21d1b044d854cc15660b7304f987ddc126e27330e9f5dab67c3608b10f98827442ba228e105205aab666461fa90ecc5cab612aa15030a51978b2855b1c910eec5f2b616120865040987c0c184a09152090964847d7679210f9185924174a1792a856c300416123e1b1804822c43e627fe90b245dcb62b361f9b0ecd8216c2b0e1f471d845acb6f25a632d19b8964b42b35632db2ba8e5843b360b471d8482e1c10b6093b3296cc984818a0958bc96c2c1cb25b1d9b0ac39d0b2925b0c0104aa87da4a59a0ab4a096c3004566a091caf16c217413ba1da925645d8b610021d090a588595c16ae3ef10e8d8bfac2dcd722d848e8204c2a060b030fce8568c2f2616630af15d0b6168647c50ba1590b61802091d0ac382e1c3b36085b0acd82c1c39f609b50f5a825542aaa1f9d0fea82902af9b0b4313c085d0a8f9b7ccd04095ef364b82150335e6c2c0c9d820b42b9e6c2cc439221691117150f36168e0b87140857736782608f8b6e6d9b3412394dcd848e8566c38b64de90ecd8296c2b0e1e47044382d0c2fc67acd05f150736123a17e305f19cd3439f6085b05c399b36168617433d66c2cf46fa55acd86008c98412b20b692966c5e84148162cd84099c334f99b0b070f838766c10b615870f2387d1c168617430bf182f8c12a632c0b866c24749a9a1d9b05a391d342a8e1d47042d8516c170e0afb1e3051d362fc60be318109cd3441ea0b42b9a6c2474136a694d0f5a50d36123a08130bf19c53417c54d4d848e823ec3c8e09b50f5a85f8c17c6694d856e822f43f39714d8a5187c8c4c41614d8a7c87fa42ae21680af26c787417522bb525648756428ba3772a326c21943ffe1e4d22c6827fc3ace15570eab82fdc123e1c5f0f3f823fc3bfe3ef116fa822b43a36089b0a9982acc16e609f32ac693e34128a1f371c7582eba9f1b1fff0f9b8d6c42a1238eb0ac682ec4175e163f0e51879542fc61e4704a38766c2f36080705038eed2ab1b1fff3aba87cda8b1b159f24c65e63610ca3ee30aa29a352931b1d09043287f8cf81a1d450fa282314164e1d17043b87fbc183e1d1f044f822b4d41a628d0aa298234161d628db18282d0c2e86279d0ffe8791c3b360b0705a38ec2459021eef0f2782644e7d2508d9b4c85762c11b08650f0e85914128a17d7043782cbcd21a650d05b985dcc11e615330599852cc2a961d6b0f258222c4dc67af50ace9d43617ba1fdd048259436100215090484851c47fd5690d8f0e824cc3a661cb30a9982ccc15660b0b0b258752c11d626e30ace820643f320bdd04825a83610ca1fa1346a855142fae08e105875f03610ca1e1d0ff197dd42d3a0afd04fe8599c12ce16570f2b8587c38fe1d1d044e85bfc115a53f5346a9f4d42a8a0945059b8563c2b5e08e111f5923d4b1ea1ccea9fac742410ca1fa11f718563cf12a164504a282cdc3ade15af11f597bd4126617330a9987ccc16e616f33daa85422bdeb1fff3d7a85ef439d61eeb0a99852cc73d57af5840087e6410b21fe9043485a02a5eb) (ReplayFast.packedGroup 6 0xab305b985ccc49657ce38ff19658c55d616bd0a718738cfec60ba30be18224c3a36171b0a9987ccc16e617331c755fd8e3c3a1fe30e7985bcc13e615330f9982acc1436176b044d8538c39c653638be19998ac6c756a90ade996a2fac708650b1287c8c3df14d638fd287f8c2f8a0bc50449879b4b20559638f0e96ff455d65a630ace8208c39c54163a63198cb2fcc744232de19318c4d560b4710f59ff0accc708232331c224c1746159cad31c78742b7a16bd0ace5c98e3f8209e8a931c27ecb84615faa131c716c7a220a5b04439318e123a167d2ae15518e18020b0904328210c9f4615870ecd8566c15b61ebb0520859242fa2151913e953e8e2a86167d1c4d55e8edb4667c32ee18750c2e861d9b0f838210c3afa14bb042d93b043e76436cb6d1c300410ca091d04098561c3b0e1d9b0bcd8566c15b60b3b0f5d87dec2ff60b0705a38576c3976177b0afd82b1c8c46592335918210ca14608390ab4875a475e20a410fce8f7bc3972167d0b7287694e842179304fa82d4cf2420bcd046a5428e16120865040982b943c4a09250e5c859242f2615190e8c87bb4186a148cb591c3004123a08130bac9190c41f217d90bc9855a43ad217830f76829043f3a08350a465648e180241230bac9190c2fb217d11ca15048e18020b09043287f4410620a410b24855a4e88546238600821943dca0be50fec820e42eb215691d788210c6c755c238ecd85e6c3b0e67c2ba11c231c2eb2145b045d5108e160e1f0704438766c10b60a5b0ead85b6c38b67dc2bfe1c7d1c298e085b052d87e6c3db67dc2b3e1c2c1c168e3e012ee156f0e2b0e1f870ecd8296c2b360adb0bad9f70e715665acaee1c24743a8617430e9e9570e3afa1f9cb2e1c21942fca6d80bce1c300416120865040987894124a16490bc99800c3dda78030ed08f1caed871fe305858222c2a6614b30e8d8246c39c614e30bd187e8c11261dc323345730e161208650409856943b4a1649056d87b6c3b360a5b0ac38531c71861d42b061c20043c3a08a905e38579c38ee1e77057b857dc181e5b42bda1c78f42b395b439950873cc2de61ef30a9987ccc29660b0b0fe585ccc2ed65b6d042c87e649f06159d3e7e98ea2d2870bd30bc95250e50860a6ab8a1d050c3a11514385868743417a541438e798202c3f921e88b721c200412660b8b0b4082fa43a7146438584821942b0e1d870ecd85e6c15b60b3b0e5d859242eb21e250fec5310eaef26e7cba21c7894107154438a5d872ec3b36179b05838761cf1fa1d830ea15410e3c3a4ef92bc193e0c2b3a7cfd0f3453e0e100255990f0e55e0e10023173043498ea2f7071fa50ff19a60c15da4c690e7254e0eb0061648b1c1c5dacb6da4ef8bec1c2dcc16166d838fcc911f410b175838e8487e942a92146d0fe285714cf5969838e84827243b9217c9247e8207283071d090ff1827243d121d49040e95a0e15a616ecb341d6df4c7f14683848e8204c2a060b031fe152a0e3a121fa50ff187ffc175209c515da9780c2e125f0305de96db43ad61f6b0a99852cc2c9609eb36818292c140608531aba57c0e3a121fe3277c9a7e4e3fa1f33058585c2c76ea098b0a9982ccc10a61dd904258792c12923aeab681c7e941616168b0a658766495ba0a390e725640e3a121d6b0bb5854cc3e660a6b0b799e17410395e038e8487e94f4065b6d277c9a7e43e6669fcbd01c74243f4a1d6b0bb5854cc3e6614cb0b7989082f80709510fec5700e161208650409828942c4a16490bc99e00e3dda2d38ac01c5e4c16061f2305b682d4aa0074ec122145800e10261ddb05a3858a43dda1792a7fec79ec3af61d9b0a2d82c1c2f0e78fcadfec75ac2ed608eb0a9987ccc15660b730b79872cc71d56dfd85e2937f628da1f48bafecd10416860b071da08766c3ab665acb4fec5bcc704268f8b8fec74243f4a1fe3277c9bfe43e6608930b7982b2c294a6b78b37ec24742b361c5b0ecd8296c2b0e08870fce825f42a061742be7ec20043c3a088b051587e6410b2093d0a6082cd2f1fb091d3a16825f43f3948fd8e8487e943fc61ded0a36821b47bba1e88b7bec74243f4a1fe30449879b429a617490e7256df63a121fa50ff182c2c2e161f0b0445854cc16661f330a598746c3f560acb0f358246c39c614e30ee18224c11a614d3040e873942e921e6cb73ec74243f4a1fe3058587c2c111646690a9987ccc296644190a3582b2c12360c130e719b1f614a60c530e7282074c8fb17c90b76511f691da0800bc3ec2e5cbb79587da9f487eb42d2a29410b35541f610e60a6b1ecb82cc2ff7b1fa50f0e85e142a120b730479854cc29661d6b0445828acb6da08590fcc87cd42e6a175d311e576f610021e1d30de87454162a0b9f0a2f8597cb37b15350fe5854cc3a363ef11008586f63eee41bd85df90af2fd7b34af0a9a57af6a7d22b21356e53af63f625dcd0a8455af63a921e6cb35ec71c42a1216cd2d5ecf4842ee56abd8a36821c4159972bd8400876543a8216cca15ec26fcd3b97cbd8bb290cf2b97b17e336e682f8a997b1fa50bc29cf74dc7a433d0b0e8287455a25f3d211e854cc16165a3d3f608ec6abe7b08012c2e85a04763627910a9985dcc11e61d6b0599852ccb6da15cb044593972867b1fa50b32855947de268f90e8d85c6c2a661f330fe585dacb479693d849985ccc2a661f330535904f62e36161d2f2e82872dc7b09330e59854cc15660b0b0fe5823acb47b1e1d2db6903b43f321735311ec24f42b39423d8400874243f4a1fe30e79875ac3a365b6d1f7885874143a7fdd0f44859b42e92089305699ef72ffbb08010e8487e943fc617090be48bb2c2ca67bdd8e729a3e41596759d042c5cf7610020a6b0f35854cc3e6609330eb587c2c18565b6d0f9a9037410b214c10b405a7761002459d2d6e95874fb3a0a6b0f35825ac2a661f330a59824cc18560a73280e85a02b5bb535d04005ab762d2a696ca56ec2ea46ee572dd847687fb2a5bb153305e58775285bb08650fdc8733c2f521c9105988da6413b1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8d2bd1825443ca25462bbe5d9f2c3b7243cab3e5c7eb42d2a16750495854ac2a660b330eb5820ac8ed943cbb2658fbc4cb960930b6e5c7f8c2c3a0a1d04368d282cb971fa50f0e87ffc10e614730e39829ccfcda1533059987ccc296615950eb58782c3d1615eb0f85830ac12d6159d2db685cd42c3a093d043687e6417320a030f3285614b00a1e68b265c746c2a66087304985632e2f1e08b705708277ae1970b0f0beb82b8415dd40cb860082474ac961d9b05838a6a478ea09470ea385e6c28b60a0704c3854ec12b23f610e6e82904110617c105aa8e882ea970c0110108a6a46a723c7504a18251c3a8e78730bcd8516c3aaa08a30a43854ec13ba3f6110f85592e3c8e788b0b9185f8af4971ebf0bf79e252d4970bdb0f3d8b5c2e49709b505aa9db4ac4970b090fd28204c81161cad04d682eb428ce08570ff785e7c38fe1d7f054987a4c131e1d2923c587e84bf66174305a19222caf171cdf0a70874da8f17438b23d98cdc43a6e1cdf05968763479226a80a1c5c7e94299e15b933459162c66e2708b0ec68737a8b170c012fd985d0c168615033c3982c1c3b36163b04fd8791c12b23d1d05e087d5415e9668b841f85634e7d208730539854cc29661cf30e8d825ac92ba708b2fd985d0c1686488b0e6f82cb43a6d788b848e858ec3d0e37f4a445daccc9369708b99b8874dc80e61cdea045dfdcc3f4244b319b88c384ac161d090fd287f8c8a164ff30ea282d14118a496d317698c143c9e1eef0ba1856e4132273e90ffe942328a1708010e84852c439620b170b4b85b9c92da62ed05968205c132e16091d289cfa2ac1708010e8487e943e0216110f08824442a2217270b0085a9c92da62ed318287634184e09a70ba1824c42b721ffd0a3982ccc3c161e8b0a959601413b209c51821859a29fe71fa50f0e87f8cc3e678f3054e85a7415fa1efd05898587c15be496d23e698bb4c60a1d8d0e67830fc2e860b430adc89e74f6ba1e470b178766c654561f38fd2878743fc61fff0f4e826742a26171f058e85274116e09df24b698bb43b1a0b2d0b67878fc2b7273e926e4871cc2eca1f33193d85bac3f7978f3bc4a853bc103e16ef0feb87634165a40f39e4899202fee77895040082c243f4a08130ea287314158a1727058b851dc29de081f0b0f85c7c1326170f34d9874a4d9661d8d23d98253c138a15b92fd985d0c16861ffd0a41911cc3ac21c610b40824cc2e6615330f9985a2c391642730b1d854ec3b36145b05838751c444142738f2c825642bd21da90eec87b642d2263290eac511ce80e61fd6bc39c247444421f9d0ea387cf428b6153b0f2c501ce165a30bd26e457ece2b0e0b870ecd8216c160e0a47205951ece123a2a1d0bf182f8cce660b070ecd858ec2b0e1e5904ac85d0c16861f3d0ab487c0c29062b0106108b372d3670c01048e85bbca166436505a182c1c2e0e1d9b0bcd823ec3c8e147b0b23826d43d6a0be305aa85cf4148217a105d096ccaf9670c4b04a58d5d2d96778b30b978728cca5a2fbd0bf1512ce2e1e7894bc59c2c1c8f9a1d9b0b978791c5a6950b3b182954542ddd40b3848e824ec2a8e1e5905f18e6e4297a1562b399db73458922948bd99c54cc72555b338f828558ad6671d9b293a52cce10021e1d2db68d1cc10b264d90fcc574ce17225e02b699c29acabc61e6aba99c7e942cca15651f788b7d43a36089b0a9982acc16e6613384f98e3aa82671d8d34ee5f8ce10ca1fb924b65b8ce1802091d044a85254115e1cb50e5182bec507217e2a519c763499797233aef187e92a46714d50bcd85dea846708010a848806c12116c339c9492f4a9867443304b5852cc14e67fd2a219d40cc2b1a367524ae5a0ce2c3a0a1d0e368d722a0671cf30a99821ccffa7158d181e57f4e3a1215090484821c4472157d38ac69ef4c607947d384b592572f7a736690b0e56f4e2ed61e1b2ce952f4e8ba663d338e9996b2c7a70adb0b6d87b6c3b36085b052d8561c3e0e14c713555174e3f363eb31e885674eceda1ce2b4e9c7e6c7d6630aab8e9c756c2eb61d9b052d8566c168e1f871f009d7f2eda70c010f5a8e3a42faa2800bd69dab4c16ed5ad38f3095902d5a74b53047085b5ae5a760d30ace54b4e3fc609330b99854cc3e6614cb0bd5829ac1436171b0e718538c3b861fc304499bdf411a6081cb069c78743fc617e905d1820f44d626329052982f0c2f860c530b4882dc43e914b538400874243f4a0865252982ae43f7217b904db876dc3a52709325f195f8c3e66676d0f5e871cc2de6098b0475919a415661cb3280982f143d1208d10f1882b6439227bad0ecc5294e3f4a54930fac87c0c9d261db70b5c9fe4c3a5208653bc982af4ceda17430ec385e6c39760bd9061285edcb7fa16d6bfc9c21942fca3e013ac082f62ef2708010f0e87f8ce9725e932bbc9b9f410b21f990bf482fa42b3a1d6b0475854cc156615f305f58286c39661ce30b40821a43e820b410e918294c18a61f493d0157a4e100242930f0e53a4e10ca08433f898750c2b0e1d870ecd85e6c3d761cbb0f9c82b9417b14293adbe821643f320b5d0e3482fa4eb9154938fd2826dc137270930f9985bcc65426092b849c5dacceda4ef8b049d2f8cfc2616d6bf89c219413ca3e011c1187ce2ee271d090fd2878743fc64ef92bbc9b9f4b9f26d790f999306411960acb043585c6c2b3a4d630eb582dac39ca153305998286ca00a1ce30449945e42f9243f8bf09c7874d4265779373e9306410b2159d05d4875ac2a665468b509d9db43d7a1d6b05b585dacad521533059987ccc16e617ab0535871ac2de6171b0a84824249ac6418336765404e10026ced3d0185a443c6217510f1c961b42d0157e3a77c87ccc2de632a125f19310cd3f14be38ede909a4cd0553e38e84854244e6656bcbef1d5f3410255de38e728b7d429960acb2af1c54cc3e661cf30fb98e3aab3c71d7b27fe8516c38fa17873a165878e3f4a17c505e2879b4db916ee38f0e87f8c2a3a0ba30449937e43a36171b044d854cc3e66) (ReplayFast.packedGroup 6 0x17b90fdc98bec3fc61f130a7b82e7cacf562fb8e8487e943fc64f7b05a285d14118a0877047787c241112161304898793c3b9e0b0f200e9bbb4dc7a1765265d9dfb29ef7577b2dbd5ddeed3ba098eabbdc20043c3a1d15058a966f2b6f7537b30de82ada96f70b0b17f087c2aa6f769dd0b4758deef97a1fa4a1bdc2564818a1e58aebdc7874c2ba16951d45854d428ba76daa2bdc73cc3a365b9cacbdc3134a159697b843287f8c157208790bdc87ee4ccf61f130a7b82e7c10fe567bb4ee87a3accf76a7b04778517c792261dab53ddc9ec10ee673ab93dc7e943c3a1fe32c3d827f42e2664810e67858bc2b1e64dd0b32855948bd9587b85f7932f4bbb5487b8fd2830cc108a47bb229d9beeaff7752810b7c57eee2d7e5bbab7ddc7e943c3a1fe304229f38cd88147bb8fd282114fd755bbb8400878749d761d15058a823bc28be15350fe5854cc3a363ef130ed556ee2c3a0a1d0a769e4eaf3771d6b0bb5854cc3e660a6b0b8d9b72ac377173314809a4f2fd771fa506199f304b4c54ebb85f79bceaed770801255d87cd43ad61d950a999a0742d014abb8400878743e6a17350eca856542d021ed50ace532ee12661d330e59854cc16660ab30fe5829ac38d608eb0f9a828743d2a639d0b7657cee9cb61fa4b79ddba6c9e771d633ded91cecc7b5673b8f7b903ca8e771e99359d903cab67717190fce5acee3f4a1e1d0fff85a743a3a089d0f9f974eec902176504728f1ec64f66dad0fde514eefc76593abc9dc73b45a91593b9c5991f6c2a1233a10b0e871c42e9a7ebcbf1dc2dcc3ee615330f998746c3cd63ef110bb518ee847665c8bd1dc73cc13e615330559829ac11363ef1050e508ee3a120b730bb9854cc16661cf30e55826ac3d120a4d355e560ee3a120a710a8482dcc2ee615330599873cc395609ab0f4482934428157db8b0e8b56cda6547db975987e92f7b71e4d31ed87a6481e61e1d0e8e9726ac7b71fa52eed876e4f0f95ddb8fd29716c9bb708e532405d76e3c8e154732edc766c10b60b4705c39f78ad3b70a1d3d9982dcae3b717610b3085a02c3b708010f0e87454162a08ef18ad854d2edb717dd0ace55b6e3f4a09b90ecc51b6e161672db0f8556b6e2b1a265310a452b6e8c5626aab96dc54cc3e661cf30e8d879ac92b95cdb8ff18224c29da41c8ba6dcc86c2b3954db8fd28300c2f8a1ed8bc6dc20043f2e14f705cf9f67429be0a6b0bb08598472e95f5b8b5385384138d4f5b8b73853842d2d575b840090d6c166e08b7056b820dc146e16371a4687184b2b5435baead85384393d5d5b840085384691a086104bb8277c15be175f2cadc5a04d2b709330b99854cc3e660a6b0b7985c6c92b95e5b8577853842fad4e5b84229f66aecb724bd0b1d5596e14361e1b0a8d854cc3e660ab30e79879ac29e64b9b13c896e6af8b70b9f32cd5716e291e178f0ac787a3c3e1e17e720395116e10021d09058587c2c111615330f99852cc39e61e6b04799f67497365b9b0a84852c44f21479b8b73854dcd2355b9b8fd294e6c14394b9b8fd285874a7377d9d06198535c40e57d9bbf4d8777abb371e1d0a718238c7c6e1c5d0e915966e3f2e14f7043f825fc2efe7d9d0a6f8bbac3fbd619b9ad78300283372b4b2f405fa6e29ae1cb7374dc81ccc9014e9b8bc69a74aed3708ad1f718d9c4c59a084d20659d52ad5371fa50fe9820cc2cca15650bb2914ace7995c9b840087e943c3a1fff324085d9411ca3c911e3d85a74113a4b1b193d5426e10021fa50f0e87ffc133a17670a4e822dc13be64810bb28239464f63c7b258dc7ef439d60aeb0b7587bac2a660b330f99852cc39e61e730e39823ccf23777011fa785a02d2370b37045b8275c138e1637208dc8524fc3708730539854cc29661cf30e8d91f4acc370977056f85d7c2f9e57eb181e5286e2a0633fab90dc7e943f4275750b1898cb452926c2b0f2c82564295e1d4f0be7904b43b0a09c5053782c945be9501b849985ccc2a661f33053585bcc2e3673eabbf5c2c94c7d557eb8439829cc2a6614b30e798746c12d673eb85c6925742ebd63eb96fa9d5d287d708650f1987efabbd71d610e3085a029bd708730539854cc29662ecb04b583072b3d715911bde5a7ae3a120b310e988b88cd9d61dc90f44873cc15e615330599829ac38d616ed060e5ebae3a1208730539914ac2a6614b30e79825ac3d1217c9060e5b3ae10021d090fd2873945bea14cb0565854cc3e661cf30fb987a243d920b510504875042d016f6b85988f124152222e2abb5c76447525676b851c875628ed71e1d33b68d58cb7a614e30fcc94dae16ba7b42b1b5c2004ceda76c3042c87e643e823c92bab5c2dcc5fc21f72b2b5c20043f4a412b347c8b7d4e4d6153305b98592c29967fab0e72851c47de21681058d87fa416661d991db98752c12f24b6cb935c20043f4a154b0e8d8fbc4e4661ce50e6582b2c16661f330f2587dccff5614710ff885a043fd21d9904bc87812ff5708010504857c42d0208690ecc820142ef147ab84008787439e60af30b79854cc16661f3305b982c2c2c961d4b0b998312cbd5639e33e5492b243fba0bdd043485a042be20a0904bc87412fd57712b15e157aae3c3a08590fcc9ebd428d27a2ab355c74243f4a1fe30592877a4576a412b0fcc857143b8a0b0b0a99873cc29160b8b0aa58746c3d1215590449827c42a721f530582542aea4527ca90bd4856643bba6ca8b795c210c3e714f2b8fd287f8cc656161d050e821b46dae35c90a998b52429963010b195c7e942cca3ab2be95c5634e85a175eb695c7e94175209c529148588c29f1452baf1587e92f25708010598874c43922576cb895c30042b821ec1041c504aed1f22df53d7a578ae10e60a730a99852cc3a3616cb145a518ae6422091cbd15c72cc10320ab3047585672e4573bf50fd2548ae180215c10b74508ae12da17232ebc570ae10ba159cb615c3004123a1e5904ac874642a3231f0bc15c5f8c17c614bd1ea4520ae2a6a1f350bee87752c0571f8d3f31500ae3e06))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60030b245675e1802091d0409990b4a1ae722d296b872d42aaa0955052087e7415421ea10ec187c34397a0b750b718598c5ce952d786008247410260bd50a5a85f543f3a24d10f60857044f8609dd0b0687834164616e334a15435e1802655704095035e38fe1d7f2d2b874dadeaf162d1f1c87afcaeaf44ed3a168561c3b0e1d9b0bcd8201c160e0b4705038521c158e179706008204cc85a729732abc795484561cb535508ae4c2f260bd5126885e0c885215c1250d5795e3efe6a570e9b5395e3d7e6256bb2bd681c96f656672cf387ccca3cd5a579e489495ad4af1fa5061985cb4a4af756b24935895e10ca48970b169f25cc52e5a970bdc87ee47c721797242b82efcd5361f4ea42bdca5c3caa36712fcb9015e11f624bd14d457e5e10020c010e8487e943fc61cb5355087354148216410b40824dc2d1e0bbf0fa799b24185e0be93c9585d4410e6147305398eaa42a660b330a5987acc3a361df30b65872843fe21ef10f4485a44178a1f490e72859b4d5915a97ba168f8e4c60a72978e9f94a5e2a5a0936b14bc21943c663e38be4bc21948e2e64970f1985bfc2e5a0b36b24bc2cdc2e5a152d0b7f9e92c3e7d48978fd29285c2fa61fd30419830cc2cca15650bb29ec5c8e2e464d3bd651c5ef02e0864bd8bc21943c3a1fff350b85ee43f726617058e852742f1e16cf0f179e4ac116e08730a39871cc14e61533059987ccc29661cf30fd587dcc2dd6096b29f185ef449621fecb30bdaa6c792209d6bd0bc2ffcd53609ceb50bd1934d7594a17843288044b40e756b25bd9599cb3ce1f332a339e19cdfce68170f199079af02f17b90fdc9405ad02f08650bdc87ee4cfcd50178f0e87f8c15fa16fd04fe9281adfcf4cc9249387b5ca3ce1cb6b3f3df79c10e60a730a99852cc39e6096b050e85a3c7ea20936bef3c7e94cbce49270bc2884a4a40e090eb2f3c575cf25609d6bcf3c2f543e1959e78b798ef82d3cf1f031a115279e3f4a084524935479e3f4a1f8523b55079e2fde0b8d2f73c5efc11ee56e6a773c58eccbb6093aab73c767c16121fa504099839c2f2e70e704d6856b4175a0a670ebf874dcd2ce492704229bc9c390a17850fbf85cfcb14e08ad31255c39ef1da1fa73d335839ebace742d0ac38761c3b36179b043d82d1c2f764b6732b387a9cc90215c6a5b3c300416121eb104d8856c480ce1ee6aeb3c299c14ae1d7f0e6f97a9ceef56567af5382efc2d1e69dd046f5a59e3a620b310ea882244894e1f030a679e4ac145e0843325389f72accf0a1b17f08786a8ccf0ad90e725e99e3f4a48673a338795c166e33712493876143d0a1c850ad79c09c3add74678bcb90e9aa8cf1fa50ac798e9c166d78678fd285e3cc74e08b6a433d9b24db4d70678f858786c8ed56067b793874fa80cf1fa504328204c924e1c850422876143d0a1cd70f0b8545cd74f7d630bc9826943cc61484b1d3c5e14924d43a785df9069c390a6da7a493824da9b4f0c01048e87954156a0bd50bea8d7c43f3a0a4104108540c3b9a09dca0d3c5fbce24d7ea784569e92abd4f086504df9ec9cb94e1c85052287914dd8e72a729539931c13bd72a7b263825daa54f60a7051b829bcca1a14aeae53c5fbc8e4e1d7f0e6f97eec3a6d64a7921482232894f1743109e87bd2b14f159b337e8766c3b06158705a15829e868e5f46a053c210c2972307305a15bc9e10e60a730a99852cc12d62176a393dcc9cb64d7b278b2f9149ab64f712704ef99204116d73278400821943c666d2705409851c12ed6d278f0e9949c3d3a614704ef5949ef24e4527abbd8727af24f6147051b97cec924f265317d15c49e3eee4126a893c2134f1da5026a093d389cfd8d7e2784269789ef1da6e27a8139a89a9c4f77c70bc69098c66e25a27281385f7ab44f17df3513d13b4e85a15870ec382e1ce75a1d9b0bcd8216c160e0c3b049d8c98412b27827a4968d7c413d21555055a5c09e75564162a813d12042b0e0b870ecd8216c160e093b36505df1e10021d093f0d885247892303d0e9882cc415221681061082d443d127a3b04769371e1802178d21318cdc414822b4905838766c2c76158704ac89f742ad20c4ebf63c237cc9020936b763c21942a8a7d9abb63d498c13e956c7840087424676672c73f0d874c478925946b963c20043c3a1681054882654166215350f9a821cc2fba52dcb263c7e94186643e910089681c818e1ff72fdd82b5ac18f2b4b0ebb5031e868e0bbf2fa3d698cec0e6fe90f9a9a07438e60a730a9987ccc2966081b0f0d825acda8e0a1ca1a3c7874293a151d3fc35b51e3f4a1e1d0ff1856743aba17633e838738ab28f0b2105a8854d43d122843283e5851e10ca091d0be985f94182a1e331f0090fa440220b470fa38766c10b61e5b0b1d8561c3f361f0726319681cd08e7e9b3240822dc83361f032ac0875a4af0168478f0e9561c293a1c9d0a8e9f66cff0f1fa50f0e87f8c2d7a6fe90b9a9daec28e61c730539858f416661f330a5985fac3c36096b0bb18538c2c3a0c5318955561e18021fa50f0e82474f90e7e9b3240822dc15ae159d3b039698c10ba0c2137f487cd43f3a0c110e39875742b821f33052c8786c2e321ce304c282f5af90f08010fd2878743fc66c2b04ac994b464c21da90af4904b46c5a5d07248385c042b3a5a6337f487cd4d03a1c730539875742a661f330a598206c3c36096b0bb18738c143a7d0784698a922ba0f1fa50fb787ebc2c1e09cf0a9782c94138a0a8539159e4aa920f1fa53b0387adc2b6e1fb705db82c94130a09c536035d81e10021e1d0b4085674b4c64b9cad03c75ac6316176aa503c733c800e162ea903c20043a620b3105a8872442d016c078fd287394e6da14cb0b6587b2c2a6614b30559873cc14e6156b1c0482872800f1fa5326e9e4ac10e614730a9982ccc8b921e8b11745efee100208650f0e87f8c3ffe0ab93b7d82a742d3a0afd0b7e827f416261713047f821e42f721fb90ac7858bc399e64dd216e9e4ac2d0208730ba8854ccdc8576fb84328950c10f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e6bdf7d116c14d61e6b0a9987ccc3ad61e1b28f350fbe16e608f30a7991d842a6614b30559875ac1116151b33b69c4bad3df09f12494527be2e5a77f6b8f7cc0e4183951ef856d85b6c3db61d9b042d8296c2b0e1f0725f455bbe10021fa50f0e859942aca3ef1347c8b7d43a36171b0f8d854cc3e6614b30b0587f2c2ed66383259996db410b21f99282185fb4bede14c10e34988f43a695f6f8400878742d021e69045085d743a69476f8432825143bad5b6f85a882a442d014b6f8e8487e94a026146505e287a2411a21e310e489c13aeadf5b7d2621555bee2560a40b2b7d7c0c3d11456fabf192f8cee25596f8496943e2d2df0b0904328204c3b4a15a529c1505be168e1f470ecd8216c2b0e1f072315963d2ccdf175927d787f6455ea1d6b0f28876a42a661ee9042e92b22f8df0b0b0b8587c2c111677a90a9982ccc3e6614b30e79851ac3f561e6b04799878c2a12090920c19a3e2df5f676d315753ebe3c3a15870ec38766c2f360b3b061d85d6455ea1fd90ed4879444afa5c2b0f74576be16120865048a878942c9208313ce1872e2f35f1d09050d8546c2a660ab30499873cc29e672af048457abe138a27eb05d49c8cc2b3a1d990b9285fe48f561c5d275e87a22e55f09f1211987a22c55f1e1d0ff18abacb7fa14e30e718208c2f86159d0f1e82e8c42d60892b457c5634d2b67e1b2bed9f4bcd3b6650cbf97c7e942b721eb90ea7900ac2f9d572f8ff185634d2b67e1b1dd59f4bc143a161d34198538c11a62ae0be97c20042cd61e6b17648e2cc16661f333d1d879cc3ee6791ab497c7e94137267f6b897dc73c3f31512f8f0e85974d8da676b0ecc578be157a4dcf1658538be391a722f34ad9a8bc146a422f0b3b90b3ad45f178d054f908bae45f622f05c687a7ac45f178d2117c2e34f05d7c2f8fe5830ac2a661f330f359833aa85f20111cc59d5ac83cd782f8400878749d9e08df23e7822a439521d7730ae9a56c8db62623336787df4c18e160ea3e7c5f7cd2b642ceade7c75ac2ed64bcf8a9987ccc14d616f30b8d96e72fb9f33a130dd9e6ec95754dcf8f0e98574d2b65d5d0b0e82874725615330fe59e572e39f1e1d0e7194dac29c541cf8f0e85e5438ba14ccb767cceacfc314ecf843285ee4f7f6661ab367c20043c3a1f8d046f90b3c3952262310089d5acbd4d42cf900895b1af99f33a12ebd92aead99f1e1d0b4a854d415aa5f010ace87174bd7958cfad0388044731660a6b867c2c0c79861e42b067c5a348af540cf8fd2821cc29964ac92333878c2ee9f08650a3c9ed3ace9f3e013a119fe4af69f7a8f043256d3e66e2734eb5a7c5634fc361d30b9a7c2194148a6e271f0082d1c3e8e1d9b042d858ec3e0e095920968c982f29f1d8d2bbd5653e3a121e890e7990b2415e5514f8a8497f4c17623253040e5793e3a121fa50f0e87f8c2e1208710a36918ec2a12081d05b985dcc3ee616ed0569854cc16661f330609872ac2fd60acb122487394921e15c50eae8248ae09f08010b4085e4417d2410ebfc7c20043a121fa50ff187a24d3061ce50f629763c103a0bc91ae49ee0c3c620a530bc885d0429995d8f840087f8c102617ad04368224c2ea61793058182d4c2b866e8f05a885a04cd7a59992f47c2154a4516e8f8400878c49a1e16810ba099af28d1f1e8d2add5ea3ec91e09e50bf2830543c2a3e011e0d87d1c298e085b052d87e6c3db639292cbd5923ef1da69f724365e23e8ba66c32ac47c742439e6084b0aa587a2438f209f11fbc5fc3e3c3a1fe3049985ccc396615330f9982acc1436171b047599db439c614e30fe182f0c8cc57d0f8fe185672ba1f1fa504389b7f29a1f1ef11ae4824245b127142a287c21cc38e615330f998bcca921f08710a3685424b57a1ccca087c7664127214d9046c914ac3c61760f8e489c8a2ac1f50ab0f0e5983e9866158d208d8313ab41f08010e8487e943e0208810b08878442cce17670e738271c3f8e0c330470878c410e61c730a9987ccc3ad67066a807dcfa42b1a7e1aa007cf1ecb4ad7ff784709dfdc97c61e8d3f095dfde7316756b24f359fde97c67e12a3fbcce8c5e261fb10fa45afde3dce172d0e6b5cfde2b8e172d057358fde10ca44ed0ff29015abbef093304598b7d42a6614b305858592c95920a4b1cf15a7de10ca14793c768e4a2a3ef7ef71f1c587de3dce152d0ecb5fbde2f2e1fa7377bc219495ee5a973a169174c2bca154532168e4a4aead4af7843282ae43bca1fe5043c85ee43f726d771870993dc80ae7296b27bd35dc160e1f070ecd8216c3c8e1cc70fa382f8c2fc616bf394b8204c4ed2422b0e5187e842f262c930f318e7f4137e0bef29bbc5a3c3e9e0c2f04b78aed42d5d6d779b389ca5a9aef323932bb87954e52d6577860082474396a729705ea85f543f3a0a410a818228c2b8217e304ee8251c2f361486ab3bc21942c5a5a971f1c85794aead6a7784329395c390a1fe5040a830542dca15e537ab9e1dcbcae45d310399d5acf4cd787784329629c2c8a0945206b913b4e85a63d33aed8561c3b0e1d9b0bcd8736c3bb60a3b059d87aec2ff6080705838721c168e16c7046d8576c18761cbb0afd8281c290e0c470563946dc3cae1f572d2b87b9aa36f0c01058482474102659d704568278c3dc664b705ea85f54116a1f9d052085fc42a0609dd05e08c70c4f86160d0f068243417a6162925a4592de18020b09040999f5c156a43370bc985e0c17a61eed2d1b823b42c921f0d381b8754449a21d310f608270414e60ac90a5985eb412d61feca19bc300416120b0305a985eb416da16490b64944dc18420aa10b508bcf4e5ba1628a89bc3004123a24d10ae09c4ac13ba0b590fce8760c397a1c993d1bc20c4814d5a37860082c24123a178328a182f4c3dda1649381b893443d8215c104e082b2411ea712b04ee8a46c68721f9cb81bc3004123a33c30f5085d64397a1f9d0a8182774f806522ab3ebc30041612091d0aaa8255415e20a410fce8760c397a1da10ad087c343eea177505ba82d4c1592) (ReplayFast.packedGroup 6 0x1d090f0eb8104157a7dff0bbe8f8e4b7fa23eb042c87e6428d208690ace830642d0209330b99854cc3e660b730b798542412121fb10ebc87a2413927232f020c7efc11eefd80e020c7e943c3a09c505d48eface4668f81042ca5604f9518f818e8487e94cad647ab0b9287a243f62e3810ecc82c2c2e161f0b0445854cc16661f330a598212c3c960acb04798b84bc70317f9050285de478260a08fec0c7e9c2f2eb580eec0c2134a3ed9d818fd2857149bf9ad81848e826d43d6a095516d46d6063b3ea50172c06560638baa280f2c0c57d5a102d9810e4685e34dbfe08deecc0c2194be3e7dff051ab9a042c5a152d40c09e92ce49616e50b22bd204a6ed81818fd287f8c17be174f0ac69cfa4132274ff04e2891cc70d208930a52914abcd031fa52dfe88faca5eafc81480085634169ee88105ef8271417521df929148588ce46608595140df2cca25e1f330e457f20610ca08ad3d259c92c2dca164574409983de9030c01042189f742b0e1d9b051d87aec46365de919e1877049aa20a98f440c74243f4a1e1d0b3782d3cbd5e5eaae840c2194171a75db2f8f9f7fcee9e742d051a959dc2b0e1d872dfe88faca5ea1d9b0bcd82cec3d760807058382d1c140e1487056382d65e60208ad3d7c9f4d42bca50d6f980e0c0414e215090bb982ccc3c966d2b0fa760c063f4a1e1d0ba78271417523beb2b6d9c8cc2b3a15e90e929b1b4de560a3904176940618020b0904328247410264dff34e99f7fc146ae0015800947bc6d861f0322409dd3c2b0e1d870bc38766c2f36145b051d82cec3d760b0705a385b1c18761cbb0a43875ecacee5bfd11f5a6005180215e505f282b94124a1e250bc9859242f061eed3c01976bc8dfe1f9d0bac825542fb209dd0f2882b8c148217d5258f630061802091d3337820e4108609510f289730c148271ff119d85f544a819801860087874123a1da912be997fc2b39b001bacf9ca5d20032d5b2d2b7800610ca08ad3f19857942c8a5bff37ffc30046d861f0313b487954d54254432ab756ffebe3e788f2c7a9c92c170e085b0aa3965fafbff08df2effc2cb482656dff859693aea9bff4e2f0596957fe2f1a08deb2ffc21743f3a1ee905ea855542b820ab4b8ffc3004fd564faeb0ffc746c2e36089b0a9987ccc15660b730b99984cacdff172d2e4f51bfe17a65a8105a156bfe14da1e91060e8c364bb7d52ff8400874247e961e89060e82d4472ea0a6aba7fc7e943fc60c130e368771491fe3c4934f5523fe28e65ac90fd2871b43b8a25e33d7557dfee7d27fd3062753dfe172e1fa72bbfc7e942f4e1f772bdf85a3c3b727d6d0432901fc2d5e4c7f0bc697c7cf496164504b79c92cb2fe1f4f15da891cab2ff0c01048e963d482de15870ec38766c2f361efb0bfd8201c160e0a47046d8281c290e0bb50b269d3d441721f9d05ea872d43e1a0b5505508934298ff1fa517119e67c10e615c50ee2854cc5d964deb21ef824ccb07e413ea03fc2194394609450bf15befe11c21fa70b4795efe2f1a798cb3dfca8747402765b1e3a56efee0be1e99047e8567ca77f1f7705f790efe137e16bf2adf576fe3c3a1fff04ba8c9242ce955bf8fd293afc390a1d6504228535c17fe1ce715f4854fc15ce3e39242f9d5d49c4d4ebf8f0e87f8ca97e08c30a6185d9c16ae0b1d0a4e82ffc3c7e3a430ac685cb42a663e3704999d5d4acb554bf85cb85e9cb17d44bf84718717429c558bfa22f8f8e4be7e17deb85fd63d42b0e0b870ecd8216c6de95f3f840087e942b1a485f2d6d9f86ca53e7d2f17d18242446f2161d050e87ae411da2791057982ccc3f66653f1e5896202ca7f0801054885a04184215f10fd38219412de0a4526e3504fe10021fa50ff187ffc11262ae10e8d82c6c2e3614d10a9982ccc3e6608730455877ac2e662e23049897d7c3d720a91043a8260c2d0209d50ffa560fe10021d090fd28787439e6080b0eb58746c3d1214d10e528ce8ce43e5cdb0b408ed8c39060a910ace824c43f2a0a69120650f7e3a121fa50ff19e97c9cbe755f0a99821cc16e6164b17118299412ca7adf0e9985ccc16661f33045585bcc2e361e890449853443ea65f5ebd6fc20043a121e1d0ff193d7c55c21e890fa982bcc2de60b330f99875cc1156176b2faf87d442d021471050482fc410c60c050ace829a42ef15f5f8498821d418194f5f840087f8c29a209310548821d42d021ef1127c8302c14160b330a5982c6c295608930fa983032eabf1d090f0e87f8c39e6080b05e587cac3a361e890449853443ea633a30506858f42ba94e5f860e829ac2a6609330e799c97af4bf1d090ff1873b429da2ce0b92fc20043a121fa50f44873b47d260c1d05488ef4c2d020a6519495117e7c72585ebc2fde41439c5585fbaba85f7c90bf158d34ad5c17e10021e1d26649347c2b3e4b9f0a54872a43b8e36fd0ebb82adcc23e158d04709116a973f539f043f9927aa73f711f31cfc5a3cdb3e67ef047093c7adb3f08e122cf9d67e2b1a17deaacfc7e9477466a1ea2cfcf8e4d93d799f97118fe0c10e614730e39914ac2a660b330f99824cc39e6080b04258746c2d661df30f2587c2c73c6278323fb8c3f2a53f0b73396d87dca853f1e1d29b187f8ab93f5bfd37d75b27e3f4a1db9230f9683cfe3d649f8433825fc3d1e25230bbf8e1cc75fa6d1f3ece5827e3f4a1db93f8fdd5ace63d5f1f847d892f46b114f1f8400874243f4a14b105ab8535c2a121db921f752c7e6d861cb4b98fd679cacce4b7b1cc59681c3e666fe6b68fc2384f7dd4d1f8fd282c9c10ee0b0f044f87bbc2b1a08e10edc8f54ae23f0c3f0ac69b87ac23f1fa50470876e43b315e1fbaba95cbadc3f16670b2b8563c2dfe172d250f5187e2ece0b5724f782ffad43f1db92d075287e11c2421eb90fc742439e647ad18065087e3f4a1db93bfb5707e123a1e7d05be87e72e83f1fe30b0e8cd841439441f8abe8590c18860a43053e910a2e03f3e0105a387d1c3b36085b0b1d87c1cca594fef8fff87cdc2e5a1dfeb3f7c535c2e5a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17970fffacd8593c283110edf70c463cf2bcc0c188c7e94123a08130bdfba4442bfa1dfd0b9b85e15d182152d7308a8504117e1daf0bbe901fc2a8e085b05c385e343c85e911ef0882af42efa66c9277c87ccc38e616f30565821ac3cd6171b1f78b228411bdde11847b8bdcc146a8be14408854b5f422099f730885e34dc65e6118fd2879e4138aa9e154607e846e52e0801043285e34a3ee7a4b0bdc85f7c185e158d39f4bb3041322e721326e8c7f45ab208730a39871cc6a3271ef0a9982ccc3e6615ed053689364171616b30f8593be5ec4271430acc82fa43fe2367d2bb585a0310230c375ff0879342f1a51f70b1b9cfa438e61f3305d587cb37fc31d090fd287f8c3c6edd810b1b85634e7d2ecc104c8bbc843f5a6a9b0439829cc28ca15330a599ebac39e6146b04b5bcc8317c31fa50bc28b24c2d0a15c7061b82f5cdaee178d394b83004123a1ca3203f9015ce4961e4704a38766c2f36080705838721c140e164d5db0852d43b821d557e708290353c30ba947e07278763c20936c4f0e07042f6a479ad8f0c7e942f0ae8c16f70859942aca753322959cfa58741dee1d8a087e9c2b7e90012d6d872343d1a7c6f047bb25844a86177d0bdfb7384dc663671202b85abc3946407f0f238251c3b36179b040382c1c140e164d23b2aad842fbdfce18fce87a84a591dce18ecf85abc3a7e56291c599793da1c2fc210bf18766c294615870fd2821942fbe9ca13476825bc2f720c2f2c4782c943bd2153373107438610ca091d0f238551c3b36085b05838721c168e0b87135585ee4185e69f92b07821743f521f9d2b6d82f542bd21de92964825bb76c30c010e5a820b42faa3522d5b0c30043caa6aa11a91820b366c3162d0fd387e954ac222a36ab08775c138a0ba976b095bbd1f81ed61a099ab586146e5df75160bc08518424b7aeab0fa3050ac2bcc10b57695863cf215bf7cb0615868fb6ce60fcb0c7ffc2f7e1dbf047bbc5842efac961beff904cc146df1618fd2830c482669aa10e46856343d1a09370bc2b0e84f8deffa134fca39859cc3a3a1046f6398610021fa50f0e87f8cac5238b349d09583c2a3a1fa92f2795b6c17d21de92ca785a042d9208a50468824cc3a66173316fa854cc16661f330f6285f1410e60b73060d8266c2de6171b04498d7243c621c63040e822442da617ad0a41ba185524217def430c2c2410ca0b470a638766c14b609db0ac387b6c16861649050a9453bff4308653eff85f7c3b3e0c2f0bdc89f74108651ef1b618561c3b0e1d9b0bcd828ec16761ebb0edd82c1c168e16c70bdd8521c158e0b596b50859e5c34193a18bd497a3cec1da3a18456874fb87431fa50fff820cc2cca156523ed8fbc45bea68f90e8d82c6c3e3615330599852cc2ce60b730b0585a2c13d67d830bc582a2c2a120909729087564b0da6c6d05018e58bc343c1a105729a5bb83430b09379588c6c7eea40a7054c85554a69208312e0182be43ee21648eb50c2194123a16a504219bcac463608990aaa94d24c8d99aa1b54d8e62cead692a123cd828dc2f6a084d5b6064a86c74e1fa4f150c21ec28f61d9b0bcd8561c2e8e7de2ee50d403c107d9ca185f185f8c3cc609630f918528c9d82e4a0ea50c78b411bd94a1acf587a23c943091d0fce91a0c160e30610f216e2863a121fe32dce8287415a6647ce450c74243f4a41330ec69cfa43c5a0b310e9885a443d120bc90ee48d06418399f218f16904cbde431fa539f4856348a566a9b05e285f152641972184269e3b3ce431fa50b3285595ba4187218fd287f4c106616650ab29a85bd64308010e84873cc1716a320f990c3074772a17092b4164c863f5a158d26f568c863d1208d10f188724439b22b78ee90cfbc4d1f22df50e8d82c6cdff21533059985a2c2f16e521840087875ec4217e905f485664f95216810a2e90ab3524308010ff18204c3c621c910e6c85a043a661733059987ccc2f16171b059c8224c290617530bc987c8ce19df62184009043c3b321751197479887f4421d990ba887ea4819dfa21840087e943c3a0b0b0a659a7e43b321ce50fd485ea4178a7ca90b4087774c651c221b0338e62cf255fc21858382d1c8699dc21a56e8c6043ab20c392e9992a0b18431d09781082c2c2e161f0b347c854cc16661f330e798202c3a361df30f359a60c3d12169141607c08610021d991df582164f95216236fe087ccc1296614d3e5977f063f4a1c8b04c582b2ca25e1ce4c7e0c7e942cca3ef1347c8746c2e361f1b1df5821642a661f330a599f2a42d16164b062582a2c4dc65e4d053c74f063f4a1fe315daad7041616170b347c854cc16661f250a458746c3d161d592a6d8224b6b8308010fd287874bd561d991df587fa4f95216810a2e876443bb2168b0f458262c2a660b330f998212c3996094b1cf18739303831ee70b9b858dddd821d637e607bb0610ca1cb70f199a9dcddee398adb60c21942c5a4b7b10089d5ac73165a072b339679c3e6651e70b9b858dc396ea2c10f199bc9cbdce1fb90bdc9f79b45831cb70456878db058309714ec07f3067c72609ede60c2efdb98366ff54608950bd98308010e848746c2e36089b0a9987ccc156608730b99827cc3a623c49059896dbc3d1198c18a99872abd1830b2d25196a30610ca91410b0a85ee43f7280c10e46957fc146a0b2d34bd60306fbfe0a35047bbbd043b3e9b40f7a0c74243f4a0abd0bbe854bc139e69f933558271417524ef9347c87ccc114a16f332b766d062f7e15bf45a0ac5043e9d8b418b16854b42fde1d090fd287f8de28215f50bef85634e9fe5f7f0439851cc14e615330599852cc39e6162b0e8d8572c2a5615eb0b65825ac3b6a08932d7f87a24394a1ce504e287d3be2831ebf28fb6c50647d652f56020645062fde15bf60a068506bbfe16dee0a0c5efc3d7e086541208f8043c660b470fa38783c16be0ae70ecd8216c107608fb0ac387c1d74825dff0eef6e906146a441f0bc68f8e4b7fa23eb297a9b27d80822be904e787c0d3002342333a7609061002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15330f99824cc3ad60c2b5c387ddc62a660933489875dc63f5a16950b3a824ac2a56153305998746c2cd63ef129f47adc61002b3710f0e72dc63f962fdd19d07cdc684c670bed9b8c7454162a1534c9b8eb1c5eae2d9712fad93d6c29c20837056b82cdc2faead71d098a44c39ae31cab25e782aabeae31e1d0ff187a74133a1d130bb382d5c163a149d7bd8822dbb2e3e971049b665c70662e930f4b8c20043a121e1d0ff18204dd8e21c810a58872c42d6214890e448595c16021609659882dcc3ee608f304cb854cc3e6614b30bd982f2c3a361c730f35828ac7de26dcb0b0e82874b10217ad043682244171a742d04498561c2ea61d9b05a385e4c160676c7054a920abd8e317a72ddd6b1c610ce1f9704bfa11c3e8e39871043387e5c12fe14df0f168763508e315373c6d97eeb70e3561d709892aeb30e3a8717438c763411bda8718f0e87f8dcf621e9d04ce8744c2ece0b57058e8527413be1e2d4fd8822dbbf63a3310bc767ec63f4af7b10bc79632c9bb6787cfbd8c7a6429c21fa50fff974ebcf6308010e8482194126e152d4c58b0ec429021c810a588595c2d2ed3b10aa2abac3a7631fa50bf382b843b727fbce1d8e7ac410021d090fd2b16c43e0208810b08878442a220a890b33858042d4e1fc705709df2b8b63c9b10f0e87f8c153a1713056f8563c15c24f3ae4d8e5cc4e196a13150d88727c291e09771c7c686c6100217610b3082b84156e1f0f0b4067ac610ca15457c586bac610021d097c58852c4396216b10a4487224162e1657058085a5dce62cb310fd08265c2c120b730bb987dcc2a660b330f9985ecc3a3609ab0e39879ac7de26dcb0b0e82874b10217ad05c682244f79a52633aed827d42fc60a950ae185b33f163a0b10fd085e9d2e6198b184008519c10ae1cf70ff785e7c38fe1cdf2079a84c4e3b5a0b1f398b7cc42cce0adf5f98c5384bf75df318bd3b3cc415de5e5b2fdd73cc7426297310a708727c12ee7574cb98d7eec11bde731840087424296216b10e4482c5c2cae16976598ae4c4132dcb318fd685a54b0fa1ccd1f7889c843d55e3318bf3a8cc64ee6c3318e709e1f3066308010fd29b474f85e5bcf7c18b58c411caee311f787d4c62c76093b0a9d8766c10b6145b058382e1c3a8e5cbcdc98c2e349dcea93104ac7a4c7e0621fa4d498c2e349dce47cd3aed8c984f056091cc898d77ac1001e131ad6982003426317333f2e986eb02631fad1e2482a442c3a4943297f7b8c63a62089b0fa882acc2d0209f33bae758c610021d090f0e986ecab767dcf0535859ac3cd61533059987ccc39e6162b0f95872ac135615b51224bd0c42c6a0ad50b6a856742d021c5d395e85b3412621e7123d67d0c610021e1d0a9a8e6c43b2a1ddd0b4087d445881f8318fd285a545c461f35047294fa4d99e98c105357c0c6fc36dfd10fe9820cc2cca15650bb282394ded5ffd18fd2876e48265dfd1b0ae9f33b3fa30b2d2fdd7bf471fa21fbed7e8c7e942eca8720c7e8cc2d5e7a22542dbe8d015c5fe1d7d18600858ec11f64d4d04ac87964136a1eb5044387f042f423c10d5e8c25643cb217692d9d7cf4610ca1e33047b8767c2b7ebdd0d1e8c30043d6a09b52d669c98b7ba317bf40e8ae74533a215c704328f2242fde1ed70f5fa974484c6a1d0d2e8d8b342c5a16370ac691e6b73a308650aa287b5b33a31d370ae387f5c10cab1d178e8c21e43dadb1d1cb90a87443dae1ee73713687469d921ee719b8607463f4aa1510e4285d943b0a1e8562a8bdb443f4e84d0fb68c3004161208650f58826c42b621db10fc4856243fce15170f0b821e5fca21d9730fbab3442b2e1fad616889f74afa60a16e168c2194102615870ec38766c2f36087b52686b34610ca08133a16b8a842b0e1d870ecd85e6d49a30b470bdd9ae9b09a308657468821e4cd91d8d1b26e9bc9cf255e8d1e868858b42a5a7a4b0ef7a7144151dd0d1b364bfd44ed36c350d068e0344caeabd50c068d098c66e1ff5185848204c298a1cc5056285cbc28dee75119b887f842b361d9b352579d46123a65751d558bdc4e75a3961049d85d0c3b36085b043d85f6c2af63ef516b887e7411ba1cdd3fdd70d468ba633713713a75437aa373ad1d5596eb33aa38d510e579217c2b1a77c6c6a8dceb4b75a27dd1d558573c2cde158d61107154610ca0a67052b8263c135e156f043cb05442a5adca1048e9629c66e273ad1d55898e342a31ebf40a870546fd4e173ec0a8c5e5d7ca1fe518456988d37ca308655fc885fbd84a21fa71e44a99442d1eb651843285514c59a4dcd19b86994610ca08ad2d6dbc944ac5238b3462885a3c2fbe16af0aa29acb3e4a30865054782f7c2a8a972119b89a89b84a3162d0fd3821947912168f4e28c21942a8a62cd36bb8cdc318a308010e8487e94138a61ff05389c8cc9e56150905b985dcc2a660b330e798202c3be615cb34c1908ec3d12583b0b119793cba1e17410546831537f231fa50fe9820cc2cca15652295ade442fda73ccdbc8c219479128720cbc8c7a642fde879121f58950b0f231fbf0432bcc44390a1fe50b72825142c8a9b115cc8ad2452e221fa50fff87cdc2dae1ee70ae3830dc296e173723b782f5c2efa09c505d4aa784bbee178d69e0858dcee9e567756b0baa4373231d090fd287f8dd18256ef31c191dbc17ae1f3304e282ea4576a16f30e458262c1596171b6e108756439ca16d90f9285c9411261e8904298252429f2164b0f25854cc166609330eb585c2c9665ea918fffb3244157a4ef90f99871cc2de60acb0435879ac2e363ef15648828d42efa1f37638882ebb5923c8a15a48732474922b4917460824db69231fff0f6f852bdcc220a36d248c28d5712216d7638885edb71231fa50fffa5c443e6e1ee70ae3830dc296e173723b782f5c138a0ba92efbaa784576ad3c10bc68575c2c6e51f73ba7913b513c28c216d88878db2e231fff6388aec44175dc7118fd28271553c2bcc0dd88f98442d5ddb11fa409c92b36231fff0f3f874dc135ee8c173087cc463d7e) (ReplayFast.packedGroup 6 0xdf298fd282194390a1e850ec299b2412de16af043ca83432e531fa50432872142a8a170f0edcba52376531fa15e9487234126e17ef0fd385e5c10cae3290aa2823842d1de32984328563411c217df53e485a3b7a53159f05dfb34a33a5308010f20bcd235a5314d5055a734a63f4a08654c1482ae411ca1db90adc87ae53452d6296094a44a42a8a178d41e4995d4115a1d9705d385d3ca04e0bdec894c2a3c391e08ad60a4704a610caae294e648551573a20a8f0ff39befb5c53162d0456a8b043e7eb629a42f9d5d3ac53086504098264c2e1e1def05e785514115a5fb313ee668a63c9ac2290fd6a88a4e52e161d0535854cc126675757164688a778520864e114c2195a852dc295e14c55142d1ddc29b94bb1f24eaea1ee70b1b8571c3dae512704eb750a610ca08a70f8b85c3c13de094f0aa282134caea5026cc14fa72597921e4d7014ac0a4a52edfc8d814e40a4e52eafc8c814e4f2410c9e0298b16b7f255f92161f0feba84c4eae9dfc984708f3f4166ea130d7e4c21958f9275755ce887b9c2c6e15c755e487b5b4f9308792f1371f2610caa13104b38795c2b1e0c3f0aa2aaf2610f27e26e5e4e97242f1ace610432a0f2527931f170b878551410f2d5c8c1e4c21955b921fe50aa282a3d02921c8ed6e4c2194c59a08790547adf44391dd5c98453827bc109aed48d2e4c23854582178d0b1b878dc3fae63f713b47a726697a09bf0432afb24eaea695b0b169ca5c2f2e168f043c87e9c2fde57bedf64ee7451d92a2c10432bc7443fae9cc8c764c20043c9a1fad394b9f86d5992e2c904c88b30c7886154169648fbc43a361f1b0a99852cc12561e2b35b674b262c3a248b125078b27d9921ee70feb8571c3dae09d70bc6bcdc33993178d31667b326560a0864d664c20043a121fa559a4b35c5dc9223790535859ac2a660b330e798202c3e561e730a9585fac2936d7490f4882a4414621e891e21873b4124216210fe487fd428ca4b790fda851d43ca60a231224875c43999d7498400874243c3a2cc30a98a4d24788614d104a0855043d121ecd0eba87974eb05f3498aa0859d366931fa50bb2b692326930a6b0b35825ac2a660b330a59873cc3be60a7356247b526123af53126e6b652412b209470ea38a8742f36145b061d82bed47a21edd04da76527afa224bd20e67a5263f4a08650b228251428de172f70a4b73032293158d0ebb785262cca156532b570526109a8149a27689da3fc931d9b0bcd8561c2e8e26aaf724c7aac135615330599859ac8af5b6498a969a56ceaead8490fd6854b42c3a695b3f0d9f4bbb4931fa50419859942aca08e51f78914ac3a360b1b044d854cc16660ab30af98302c13e6ac490f489e97da891ac498e84854c4598614d14a508f10ba89308010e84828c43d220a910f448f10c2c421fc8ec24c7e943fa608330b328559411ca452b37b56c1272e122f73602464126123a30230409681272f22094ee024c21959912d6890fd0abe2410f2fb890a476be27ef1215df0a70852dbef134f5b4bc495e2d4f1197898b77853843fada789ddc487df4616afb898a7087b5b771308655cc4b4e242a8aa3890f638725c18ae83890f4b74e263d1e148f0ec6a6623471308650aa2bf62307131d8d68c47f626beb6918956c48537c3b1aac70d6c4e6624391a65750ec68727c12ee0adf0577828dc2b1a7d2b437885d7b731309df0a70822db3313f6892fad82195a31215455ce885384291dd189af2da862323131ea70a708571b4313fe890f1b853843ebdfe89c744825dc15be0a373aba9406d9cc27a4ac744c5384126df6898e4f85384106dd689dd448529c112e165f0e4f876352e620836dd44c237c172e1e1d0ff1b4a242a261d13058e87634a135d2898bd3876353fa20936d144c7e942b729c89354d9681b79131fa50f5c9ff4b39131fa50adc9aa6ca85dcc898f4c826fc17def8890ee38279c12ee1fa50ec6876e5ede1f889f4388237c3f4a1db90e70b4224294e089705cf8597cf29dd0898e84a82242912787cd044e02242ece41bcc044c5e9dfe131ce17fe86fc263b1a1ea6ef84c2b6c2db61edb0ecd8216c14b615870f838531c95b59709848e8204db2121f430b6187b0c3ece1757040782c7c3cbe157f0e7f8577c3c5a98090432bff443f1e1f7d0aa2821e43bc61d8d0aa3a84c410b60b874cb8824fc171a174305a187c0c10861ecf04978dc74d536d8d0ec84eafc4157a1f7d231582c1c3b3615876f0482c9c3a2e1d1f057782c3c39c21d8d5f04e7f442fadde0985df82e5c10021d09750487c04110216110f08854442d1216670b0085a9c3f8e1e2d0fd2876e533e1ea0984df87e95d0120ab904728948c3f4aa2090edc8b2c344131fa50f168b0443f4a1db97a04770263ad6176b0a9987ccc14d616f3209e7d0263f4a0ab74c0487634bc5e35dd0e4787ae43e060b8d178d8543b30131d8d56b87a02780121f0f0f4782adc291e1e2d0ec6a84c596e291313b5d70027a9429ff10a7b82e7dd7e214decff8c237c10021e1d4df8bafc429521ca90e7082e6416161f0b0a9987ccc3a363ef10ec69679b37e31ce13ca77afc639c29f20d5f8c21952de20ab90fdc821e42f7208df0e84878b417de9df10a4485f9c3b1ac330cef8e37c42ece178f0ec6adbc31be308010e84bc7c43e0208810b08878442a2216890b33858043f8e99f18ec6873842a62d77131bd9972be3e391f1043f8763521e191f18f0eb7bc4153a169d0ac78763439c25016ef78c76354262cb717b78b5bc442c2eb70fb78c2add6de31ce12ede75bc7226276facb78fd1c42c5a1ebf79788237b0de3158727738766c160e721acd78c58ec12761d9b042d82c1c4e91f2f18ec685fbd25e1d2f1b8ed8200325e31fe349b885e9d59e217130b2b8563c39c21fa50edc976f359e390f152788225c11de165f0f87b2dc439c2eb70d278c7425f1e21c8971987e3c751e2b0f10b478738417deffd0d478c21dc156e1ce11491976f361e31fe30e89b7ec321e31f970a7b82e7c12fe7d9d0f47829ac3cd6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8d9043c85ee576321fa514398543c3a52485f3f0daf224eaea1ed6e46cc7e9561b2f0d98422824db61b309370fd2854a5b1321ebf0ecfafd65feb3158d5b246fd676c520b090fd2821941026e359056285b142b1a485f5d8c9dfdc3d72529f3f0d8eeac2e1e0bcf04849f4bc108616f143cc9a2bc28de0a45048ca4c63c6b315bf0432a556429ce158d242faec64fc363bab532c87e3cfa5e0a4543cc9a2bc2edd9559ccacb6565763208650a47a9964182a5bbeecaceec64104d9959860082c243f4a08650f4cb4e656cb217110f5385634efee5adb0f5c94efc144e1e270bf2830543c2a738104218e6bcfe25b6598432a9964182a4ebf046f69966973efa590546b9063f4b31d9f0bdfb3e643f5a158d6e2c6a966123ab699380f9ceb4156a5bad0ba182c1c29ba1d9b5d4c858ec16d20958ee2cc20043a121e1d294f8842c7756695b4d8c8587414d6166b1c59854cc16661cf30405858ac3956152b04d5876d4489241cf4e94856742d020bdd0b108288411c61e0905e1821c43d122ecb25bc87f239f33b3990f3c85634d2b675753f0d8eeacd2b67d2f43ccc7f8c2c3a0a1d3419871b472562ae10a998234c17d65d9ad9ccf8e642d5dd399855e9217cbc3de3998ac694a7cfc36210b1dd59a56ceaea6d3330ff8e3ac15e60b330eb99fd8c157a158d0f0e87f8cf476161d0476871b4112608d30576afc642b3a15dd3aba9cfa43e9e0909328682fc418422b01046f93a6c66e209590b1d8766c160e0b471f008cd236d3308fb0b7d8766c14b6159b0583874edd631fa9990d587f8b7533d2990ecd82c1c168e3e0113558d6243b0e5233055a74a6616f608fb569478a66b93e38f9049985ccc396615330f9982acc1436171b047599db5d131f4998ff185bcc13e61f330559b3464b7a6a119044d8baab71330887194076266131ac8996f8c7a26629c6429f0e71722663f4a152934adb4bc3613308430aeb7426618021e5904acbfc6416320b6914007fc6757a2091cdf8cd12fc3c39df1984c6a3c6465424dcf10859698b1e331e1d0e7985bcc2a661f330fe585ccc2ed6358b2d319d36b76331fa50e94b946336331fad37677ac66b83e437ad58cff0643dfdcb19fe0c82b9b1633c5190bfb7cc6679fa51e6d98cff0642ffdd319fe0c87efb263308650b5287c143e7235fd0e3d7f467da328d194f0c85e342aeded198fd2830cd8a31cd198bb5a44631a331fa50afab14643f0a7ad3728cc563490be8918e28cf78643c1d85198fd2859942acac6192b77664663ffed1190f6f6a4663ffefe190eb3624663f4a1db91e7e9d95ba233fc190eef644663c36676d0a71684663c3a176b3e8796f4bfc33fc190e736f866e83e14e2ef0cc758dcc319e19ff8487e9416ca32a16b0c85bccad92e130eb0cc7e943eca60c2f30cc23dc61c2fc18e30ccb7d5c2618619843282ee4d855ba198fffa7f443dbd9a198fd285e143b72400ee50cc7e94d2b6161d5c5087394178a2418f10cc7e9414e21d850a8460867a5e29fd0fe0cc21943c661d9f660c67066186e0a9f697893aeb983315bf7a0c630673fa216defa0cec124146a177d0f5fb1063c833695b368ebe063883317bf640c6106611c2f168fc0cc7e94eaea3c91171188de43aca7d2ee40cc2e5c2f4e16bf05f787ddd76528fe9049b680662b1aecc135a79f86c7de2c868eff4c30042faa08b505208794413e98fe98fd2b77a42c5a09bf394b85e5c2b3e1fa705df85fbd07d217850bc6947dc2fbe1fa50432830c43b72158d78b4b61243e9e1fb927bf60fa610ca168f043c95efbbbd30c3142348567c18020b090fd28219529d20ab90472875942b721eb90edcbf3a5ddd21f810e8882c442e220c49047382e9c104e0a270f138a30c115a15451a9c9f8cc89021c8d27bf8569bddd3178d4174adba43bde97293f536dba618020b090432a19a410caf2e91aee82a3cd3a608ad225985794dffe28732bbf8723be5d308650aa2ad944115a174f04179a74dd0d182e98b8fad1a3f9d3086504b38795c2c3e1f3f0e67858bc2b1e08ad0aa28fb8ccf7d94e984df87e9562d21e990bc287e9c177e086578b49003c391ae0e90ef7a5ca5409208ad0fdc9e92bc1d30865407487ee43e9d80e9c390b0c452002158d6f84b5da43b2e15970f0b822b4ebb6407eebb4c219536d215e504a2872bc149e0aaf3c76822b4dffd9b69d5b49fa9c17bdab69bc768300410ca742d3aed9678c2b0e1d870ecd85e6c16761dbb0bfd82c1c168e08db0aed872ec2f76150705639ebe4155e174f061287c0c98126949236087a0412aa44293e5687b94a4c26ac0f8b4c7d652f21b1698584821959cd20c49047382e9c104e08ad0aa2821e42f1a496d77e88289b9cd317ef0bc683004161208655a34bc1a55fa2aa694334c7ac43b6215890ecb87f9c2a8afe50d534c219578d20a8f0456912cc390a15e548008a1ccf1da6fff50a88243b78d308650aa2ad94570d208ad0ac6a0344bc4e0bdeda34c21943eae14bf0bc7822b410f2b650c234c5fbc177e9868dc34dd5ac731643a6cc34c26fd10d1e869cd788cdc47401c869c09882cc310d3178d48347c1a610ca1fb947e8bb32320d308650bcb8567c3f4edf293bd4958a4716647db2347a62a42b1a17df4a54a9ea410f2426319b89b89b4f531fa5043285a3c3b72c3112f2785abd17521fb94bc887d3b17531d090584821943c3adf093a168561c3b0e1d9b0bcd82d1c158ed6a90499874cc2e661cb30a9982ccc3e660ab30ad9821cc16e6160b35368742c2de608eb0a8482424bfa615dd0f44871c4103a159d0b6487b24139209f10f7885eb410da6aad0b24878c45bea1e190512aa4846a7dd6a9a287b4aa416e617730fb9854cc16661f330e798202c39561d1b0ed9826ac159624493fc774aa610021e1d13998542412121cf30b79871c42a661f330b408582cd4da176b0b9085774d55a159cca54c7e9410ca1fe50aa2825142d1e16af0edca090331531fa504329f8ed6c9290010a8485f7c15721db905389e3b4e85a168f0b5785514e759) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a05055e8716428b291055882ba214164e091f047ea7de3d10b159f12a1823f5c10a87050b9387c5c3e3e8904f042c300416121fa5050882c442e2217c70e338259c2ace14e70f539318c2e0e179b2c67826ec3d7272c90f1361c1610021d090fd2af4142c221e110b448599c126208730e39829cc2a661f330a598746c3c36096b7c7c6f41616121fa57482821243bce0c570f2b8255c11ae1e97263182e34b19e15b90f5c8305c142e1f0304218b4ebd20b89050aefa7f44296d8905d07cac9e524f1b1058e9685cb462859105f0fca90150c0abe0574fc823f49fddbe058acfb5814137ed4054b02ad7e43bce15976b6c87a5bac0b08fd76fc6581610021d090f8085a250ff186058fff8247c11fae9f962fc6681610ca1fff6f7cb87e5480aa2050b8b8247c163e08796c0268817380a1de70e4b8315c3caed9d90acb67017300a159f7a02a201439fed404fa02c219410f2edf8ea02c203c2afed9d9049f690163a8a14770a778207c2c3ee278ec02e2015300b172d197e89e8c166ec3d8c402c7ffdeff20877047787fbc183e0a1f048f87bbc2faec5f974ec8cdc43f36085b0fa38f804a77df7f98400874242b3efbf90f8085a242cce87f9ecec8269bf7f3b5f919b88566c3f361c5b0ecd8216c14b615870fa38221ddbf2bdf90e7e827dc28fed9d9051f6f7e724f21cad18808a043dbf31fff05fb859fc11fed9d90b1f6d7e63ffe7c5b693ca89e574321f36e2fcc2c9c10ee08ef060f87bbdedb20aeef4fcc74b4393e14df0b5382bbc15be09774d6c85d7bc3f317c70f9382a9c38ce09676cec8569bbdf308650bf7b1be42e5a4fef043c852dcd7ee73f70b9b87afd1d724340e37cc20043a121fa5043287ffdb1f21f010440828442c221e11054485a243d8e14670b338799c3ace1f67043ca3ae42d4e09310439871cc14e615330f99852cc3ad61d1b0f0d825acb4c6f8f9c3ec82114138dd8f992a18219410f2ba79607cbbde4395a1c67062b855fd1d72a0f9d6388537b81f31f270b8b87fbc163e8eb94fbcef82415ddef798acfadde412ce1e570e7fa49e36ef30c01058487e9410ca081358bc87444162217110f88829242f8e14e75abc87a9c171a58cf0eb2856e43d72867905138789c174e1f0332e189f0c894e40a70baa825b43b4a7514dabcc7e94109a15c704228994c5ab69eb924f79f4bc174e15b90b0e87954144e17ad0f819db1b62f3e1790ef38203d24f1e179cb3ca05e42f2e9278c0bcc7e9411ae14b719b8927bc2b3615b90f5c8766c3d9e092f0ac39a79b2cf31797493c8577d78f214b6c33cf5f65b8125a62dd3cc559c12aef2790acd8766c2b0e0b8d1e557c9e666e2d278d93cc23f5a4f38c190b9b649e62fdea278f13cf676413dda2798f5fb31e384f31fa50adcbf1e7226258cede3cc7e94108a0a357b1c7b1e722624abad63cf6764107dcc798acfa31e768f224e9698c6d1e63f4a953905dfb11e41866d318e23ceab643ac61f7704dfb1ee3b0f363d3519c96d3c17aa17d5040a830542dca0a413a168561c3b0e1d9b0bcd8736c3bb60b070b2d857ec290e35f10fce9369c2a06165104ee85924139a6d48e3dcfeee42f6ad9d8fddcd80ac10caaeb95b5ca5ae4390a0c1559dca30e42ebdb3b9ef5ca5c84109a36c36edc824db877309ed3a1682e1cca42642ceedce7ae5537209330e9985ccc2a660b330f998532c2f560a6b0e3585bcc2e36161d0bd6a46e43f4a15b9650c6a6e6eaea26533e97a8a242c3a17ad48dcc74fc3e9e724b0f2a87c0c156a52636ff477ae69d7e1636cf5cd86ecfc76d8b8d75cc23f59572175ec75cccdc5ed7321b34b906dae611be319119b865ae63f4a88b9655cb4ae4108a0b8504c28c22c146e0bd70426acce3957308fd2631bb0e47d661f06e95cc7e9571720a37761c8f804168e1f470ecd8216c2c761f9b0f83825643cb2437b14a4a1864825a14af0ea78dc742f9ebb3905376e2e6109af338ec5cdd5d44e6638b33d1d8e0a42c3988b98fd285d7c2c6e08fd0422b02e47c024ebee05cc7e94168e1f470ecd8216c2c761f9b0f83825643cb2437b14a4a1864825a1caf05a78dc743f9e166f5d9cc2714efd69000cd9cea964e03e73ad2d669d96cb759f3399b61a8ce366733aab684c9058c717a163ad19cd174cdc4e3e01380f82d1c3e8e1d9b042d820ec2c761f0704ac8796452927826ca9cc28d4c0561fa50432af0e4137eafd90eb1830cdb072fc39461c827942fca0c151f00858cc168e17470fa38766c2f36085b0b1d852ec13761f9b0f839318d6c71f639e81ca08636c731fa5591c875943d7215b9681ca08642bae09d7430c87c0c8b02712b30cd875a5209235bcd91cc7e94c98ea4390fd0b40e4e03e0b8518457f0e6aeb6419ade1cc7e9575b20c33661c7b0e7187209df661cd2a04116d8c39e21c8237db0721fa5521cbc365a071a439c8989931b88731fa50eb29fcbd3072d839a54082b5b30731fa5681ca08643d7215b90aeb900ac13add039849985ccc396615330f9982acc14d60a1b0b8d823acb4c687d8d7ecff06417fe99191c79afcc4396dd7d999d0986ed2262fbd9137592aeb0fb3be190e717ef663f960a6b050d87cd42c3a0b4d0e7172f66143629832b337cf6666e221b321df74f663f4aadd90422a8b6347b3fc190a4f70f6675fa36fd1dd199fbc2fae08b74d6c7b767f83214d6d6ecc54dd6bb2aad8c6eccf3f54031f5d98fffac7636bb31f770beb820dc116ed9d8d2ecff0643abdc5d98fff822a417eefc190b0776766172e17a74d6c7a766146a17a70fffbdb65fdb2b1d98e3b8247df832089ef0ecc30043ffe0841658c82d9bfdb31fff458c8950df5b2fc195d6c8535df9b21cb6fb6cc758c172ed6d985dfa9b6417de9ad8d36cdf674cb36f77105357eb67f832177edd6cff06417fddad9fe0c85bfb35b31fa50619bb36355b308f70fff876fc61c2d318d96cff0643efdd2d98432bf06410f2084ed16cc7ffc11eed3190edf7f3663bbe38f304c6b22649d75ecd98eb18f8e44a8608f77a6cc5e5c10ca) (ReplayFast.packedGroup 6 0x1d8d04d385a9d61cb9ea55e52823f4182a337161dc703962b3eaca5495285fbc18020b090432824743ffeb5650b5487aa42b520be70b7b877dc2fee15810abb85adc10f208fd5eb28570c184617b70f22829643c76179b046d85eec13f216f90a64873c37acb08657facac295aaca0b770bdbbaa143c8a0a58dab2e55944a85d565fb32878732acb15bf0432ae594104e08790ac6a719372cb086578b282ae410f21fb90bdc8223d6749f165e8b2856352f49d1658ac6b1694107e15970e4785d7c11fa1e1d22e98cdc5614a8a650e578308deccb0a7141d29d5d4126608b30a99852cc3d560a1b0b558238c48920bdd0b6682975b9898a658432879153671b2658acfb2195c4c992658fffa8993c4cb8c654f5c68996114e1f17053b873bc3c3ea3850a8f6719618020c410ab3ae6942b4d8c6584008742410ca1fff0b0887844178e1ca70f338759c3f8e08794742a311411fade84e432c7a64ab3e92a4f832c5e9c2b3ee064e832c56354b4a169ef032fbe944a85a0658f0e829ac3cd615330f99875ac3c36785ef7d2f1e951b0a16d70adf85f7c171a17ef42d265e9639de1e9f05c6a96938f4b0865055c821e43f7217b979d2a6b64169e1fcf69d28723be74b17b571d26ce97458a8544e9d2e3094fe1edd44f1d2c5a3cfe1e15f55a6260e963c3a79a9710c8238c16e6177305ee854cc166656a90e55826ac14ba24490b66696963eeec5a58acfa16963b3eb9a4fcd2dd5bcdb05b9a58fd2a3a94390a08450fc285a3c3a6e0c010584ac515fd4a1d11058887c45f54abf08ff52c7b9d3d4a1d8d051b67a97794a08fd19b8bcce39d4ba1317e3c63a972a4a1e4d765287afd4d4a1d8d433c69a9611bebca50fd3aca93f54b091d047ebee158c4af2a50fce8540c12aafa24f952c760cf3cdb2a58bcb8cdc5454992a5bf87bd265c649a2a58b479fc3de932e325049b6f29638b6f6b9052dae263d94ba8a542926b297e94ad4a56978a3c93e94b09350b5e98d8ba94b1e1d049985ccc396615330f9982acc1436171b0475a1a1439c5a8a5ed9282af411fac7250b476c2963c3a8f253aba858c4126617330e5994b4c2a661f3305598286c2e3608eb5e6263c96f35265a90a718738cad520bc306119bb8b8e4b7f0f0fd2876e479fa596eed92c7afc6d8609ed7dc2ab6059a4a3e0105a38766c2c0e14acf192ce3e4f352273305b9854cc3ad61d1b33b6bea64cb5256a8e692dd0b4170e085b0f03827b4295995258f5fb9497744ad1257c92a1497d0e2b144fc92c5a3c10ca08fd1b61ac4942f2e8825519c830558771b1258bcba3ae3a24b0c0105848744416221f11041382e9d628abf090f2a823f5f44a1503058182475f70a4ec10fce82f543e1ac6258bfdbf9243ff5fa25a93185bd3744baa257f84bb9154f8a08ded512e2895fe1208dec512c24ddc53215f50fd287e9db84a1d970edc8238487de94c57a12770963caa08e1349785abd258a1f4ec612c7a35dc89f4258e8482195c532692f048485424155e174f0f8183094a6c20c450f3798dac846669eec412c7955bf8a08fd6812cdb0ded720ab513b483004161208656c3c82473bf8be9c50b47a0f154f8a0937714c85abc3d1a08e149629a4bc3e9da7c5855e8ca043f4a1e8d0edca531479fa43ef3ab787e6410b2447d61e287d643e067793584c8b4eb878b456f04eb60f163f4a08657e0c876e4396e841904708273d86221f030fd7a4b14184a32810abe829f4883e0b0728018766c398e7280f4e2e2515f832084f0e5b823853431b1c5e5628a1cc64e60a35047e9174d7d8a158d05ef6fb173d8a55bf1df467b1610ca0c150b198f804168e1f470ecd8216c2c7608fb0ac387c1c12b229491af89e22c156a4fa30eaa93b03958bcc7944a262b16131ae9d8f962ff06439adb2c5848e85e75663192c58f819a523c58b1d8d474268b162b1a1e8d7e6260b17298add44fe62f33142d1dbcc5fd4c85673b98b1e1d0fff856744226087ce662c7e943f0a94c55a62c7d3dba8a0c2eca62c74243f4a1e1d0ff1824cc3a6617330e599fc3c2a660b330f9982acc29960a6b05f58286c38d6171b047599db4a5a61ce30a7185674853e0ba3363e8748b1e8b1fa50f0e85c3c129e0bcf0fc2856343d1add45049985ccc396615330f9982acc2ce615f3050d85c6c11d6676d22b794b4c39c614e3047085584e5a5dd459e7e915bc97c6709333b687af48cd21f3305d9871cc2de6098b0fc592dbb0a8bd94551ecbb9142e1dd945c4a2bf065a5b209cf420c872db128bee450fc7b3913628b1fa74f22745163f4ac2797e3c8289c3aca1eb968228789c51864c62cf22c56fd9c89ee458fd287e150b09ce458fd2a99143f0a179704328f2255b0a168ed322c5e5d7489c6458432821e411fad044dd22c2195988a087962c27a9170b0aecc90f6ba7ae493de75750499874cc2e661533059987ccc299617ab0535871ac2de6171b650c731175b0ac584c622c3004123a17a76822822a42d521ea904d48579c14ee1e77057b85bdd608a884505c6bc113108bfd190b5b7c117d50a1658d822f676416edd0458600824758f0a1515044a85254292e16770e7787e7c10be8f856cec87a7b1f0b0b8d73c282ad411f6ca850e7d79e16153ed0394e0c71e163f4e179745c27ee16160e1f070ecd8216c2b0e1f471f009d0b3170bc385058b851dc29de081f42c2a8e1724f2170ee1c2ed614395a08570e7b85e7d5b0a858504c76b6163d32a278e6c2fa7643fbd8d858bda87dddb3b1b585d0c285afc2b3e1f7705cbb16162d1e85858fd2876e597b28919049985ccc396615330f9982acc14d6171b047599db50fb1a1858f4c85afc172ecc78ff42c225c173ea278ef42d7d6c2d4e09310439bea15ed098e858fd0b8a13ed0b08730e39829cc2a661f330a598746db5098685fd4c9f43bf50b15330eb59698bb50b1e1b04b5a1f63d50b163b1c5e93b9b950b1d9b042d82d1c170e3e0105c69f78bc50b08650ff187ffd690a1f430a898744c2ece08e70fab82bfc13fe0879493c6d2163ffe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb090432821e54d6a1d11058885c441892aeb4f75ac5ed51589aeb58fd2aab643ac60c330ecf876351d0ad03968a269ad7756aeab570aabead7fdaa1636dd5ac763524c9dab5d99a828d55169eab5ee5ab8555e56af5d50b6f7cad63f4aaad90eb1830cdf96aa93542d28723578f1fcb58acbbe7542ebddcb5851aaa2d4186208fd70aa87e94123a081341caa62d42bfa0bfd04ab822fd506aa7350adc82b3b316b1d9f79cabe4d3516b1fff41ca8767dfe6a0b8f04c78209c2e1e1d8f605ac7f9d8daa0a8eff9ac950c3f4aaad90eb1830cd88aaf7350bdabd363ee6bc7350fd2830c43b7217ef539af8f55a669c7358584821943b3e0c490ab38569de72a0ab90fdcadb54144df335f1eabfb53666bf5d5046f74cd755b21d637f1ab74d43a5a172d35fbb3b544031dd358fd2a0e5555b21d6306198767d2baae1557c9ab9495e72aa9350e469287c146df935c1ca8767c2ebe1597536a82f7b526b1fa541caaab643ac60c330ecfb9495e72a1c8d0a4787a5d68f1fe35860082c2410ca091d0409a0e5555b21d9f0afe82ff42ffa09570ece822fc2e6e172d7aea85b7defaa1d8f047eb8554147ea835042687954795615870ec382e1c3b36179b042d8566c15b60a3b0aad857ec127633710e7a85bd44446156d0f4082f042c9209590b2c830542dca0a453d1b85a63506b0c010ecf828fc109a1e551e558561c3b0e0b870ecd85e6c10b6159b0afd873ec66e216f5055a87944d691f7d58fd282195072aaad90619adb55c5324a1f0470a309576320acf0ed78723487de94c5051f830943caaba55332478f5610caaad9055c821e43f7217b91bb5a91543f4aaad90619a8b15d489f5d5d56c853843b1a487acaeac7e9555b20c330ec6b40e5f8f1f9d58fd2a0e5555b21d6306198767c3a5a8ac50e47ab615c58a1c8d58e2787563f4aaad90619a30950589fed58fd2aab643ac60c330e9682e3535c9ced58ecf85b5d56aa0a36db6ac7e9555b20c330b96aae534dab0bef636ac26fd0dab1d090fd2821943fc6aad90eb1830cd29aa0aad0b568219c3f2e14f705cf825fc2a6e3afd40aa854a4108a0ab9043c87ee4103a1e8f0467879ac11c2a954ca6ac7e9410ca1e1d556c830cd56aa1e9d04ce85d9c16ae08b740aa854a42e5a0845055c821e43f7217b91f1b85e3c2d9e1e2f050d8786c2a36cbd90470854cc3e660ab30f46824cc39e6146b0e3982b2c3cd614f344aa8242483061508d5aac7ddde6aa0b975aaa7cd5610021fa50432aab64110209c70a94821159aaa1fc7043c823f592aa084d50aa7355755b21d630f4c9567b6aab086540aa82ae410f21fb90bdc8c3842b3ea4550fd2aab641866b3a4d4aac7ccce125c955de2a8269b12ab1fa5556c830cc39ca0bc57590785562f6abc54d0aae3ae43caad024c0aac567c2d7e0bbf572a779563f4aaad906198cc6b5cabda550bda8213555b21d631f1c85fbc3f4aaad90eb1830cc61c285a4dd2ac2af5f349da558bc68c38548aadc550fd2a0e5555b21d630619af1542c6e09ef0e47ac71411faf3d8de2af676555b1dc558fd2aab6418661e990fc2aec643f4aaad90eb1830ccc73e1636d22ac93a555b1c4558fd28204c395a0b930a338215c39ee16f70ff785e7c10be1c7f053f875fc16fe1d290e9b87e9555b21d63061985cb4108ae79565ca8737d78f2d8990e46a1694107de7958fd28219555b20c33055c821e43f72098f0a67aae5776327ff6e5caeab6558f2f3958fd2a0e5555b21d63061985ed4109a9524c1cac7935bb2a092d556c776563f4a1fff444a85f4c186616650ab285d9411ca14e570ecb176579caf5d9458c87ffda92aa9956d6c823fb532bca9512a1acb15dbb2fc197d6cbcb1575b2a5d9509882d7cd1f2452b1f78a0b943a3685190a99a6465cd2a08650fdc8f3f4f42de6958400aaa54109a3cfd439082cc4157a08592ab69ddb3552b8dd90a9f72a563ffe1c8d5e4a827fc2bfe15570eab8547c38be0a5f0f3fb9253792bb2c576ecbf06565b2f2c55d6ca976547b20b5f524a752563ffeab190a7f792564a86a495fe0cbeb645beaa89504278afa43b1af0950eef6a25679fa632b0e5b6225617ded094f84ac219410f2b0e4e84ac74243fc61fff4a0a872b4155a16ad0f568219c38ce1f97062b853dc15ee081f05cf87e7c10fe147f0b3f825fc2afeed15568a87e9410ca1d29040e829ac2cd61e6b0a9982ccc3e6609330eb5826ac3e161e1b5a0aa34543c8a1eaef68ae14559c29ad158fd2874a5f5b18d158fd287874170a0c2304718533439c60a5d5032614563f4230e17d6c820743ac60a6b0f35854cc3e6609330eb587c2c3c3681155a0a87a6569098115843287235682a38730ec6821e53d4a14dee70ac7e943a52fad9040e829ac3cd615330f99824cc3ad61f0b06158786d242a1c8d5a0a82e343fbecd8569ecb191429bd9215ee0a87f7da7b28ac50a6f8e1cd8c8ab414ee0ac2195682a08794f528537cb4c61d8d763c6d0563d1e2523798c650563f4af2e50e428759416ca25430bdf87e9410ca08135bf282e4c28ce0a67042b8295c2dee085f0e3f829fc3afeb2d953f28758c3f0a083f04c7821e524f21c8d52d26df97bc32eae504df82e5d8fc9a7e58bdab4f638fcb1fa56df2a8f64108a1fd6edf2c7efc3f4a08650f0e821143f0aade50f4e85d9c11ce1f5704af82bfc2f1e0879463c872342b1afea50f1f6b796138e17370432ac794391ad9e5043c87c3c156e8d8545728723c109a148eecf2e27942a2a0aa70e4bbfa143e1d89e5c6c282e342c6db1e58432a7b95adca17c70ef3859dc156e0879663ca6b9522919ee5843285454154e1c970f87821e5a0cacc78eb72c219575ca08790fdc85ee4111e082759d26eb9735cad3d90b1b66b962f6aa5a4f572c7e943c1e08450b6b62b963b1acea4f972c7e943a520b970bdf82efc3eeedce5516c60b97a5b2927904276f396178ea918ee72c758c137e1fff7832ac994391ac0e5050887b1c178e17270e538519c3cce1d674c729567c3f8d98e58432821e42b1a) (ReplayFast.packedGroup 4 0x9cf58fffb11543cfdacf5c1caaab6529ea1d2d0b96b3b543c6d94f58fbb8567c17def8f4e27ac767d4daa0aeefc7ac950d88aa09bf0fd2878743fc68395556c830cddaea1f4304618544c2ece08e705ab87d5c181e171f057f8284c3c2614bf5a3a8277c116e15290422bbad47c6e0a1b0b0d8786c2a361533059987ccc156609330e79851ac10361fab0f35853cda5e2de5529f19e6bc2d1a081d306485bb3daeb1d090ff1a0e5502ea0aad0b568219c38ce1f97062b82bdc103e147f0abf82cfd68ea14df0a9b87e9555b20c330a948207414d6153304998763504318175c1cab19d42b8e1fd70a5b878dc3dce173704e385b9c2daeced51870bbad5c7aafab4e33ac7e9555b215290422820043a121fff41ca82e5d28ea0a110b08878443d8e0bc70b938519c3cce1d670fb38769d68ea16a70fd2aab6418661d8d6f426d1d63b3e0a35636a651d62f7e08f712a18204d88aa88750ec98559dc7aa17376d5a87a65d5698875d1da87a65fe121fa50432aab6418661d9f73dabded43e2e16ef572a876e50b0a1fb90bdca3d13ef6b83956d5a878dc3dceced4f3dac2c2410ca1d9f062487a9d676a17b579ca82ae43f7217b90513b87543c4db3b58fd2aab641866d9590ad368ed6161208650ecfa26d5b36a08797ada831243d4ef39570aa8569beb6b1d9f72da87c5d5caa16eef2dae0e543b3eeab50f1b87b9d0daa0a36ecdae0e543b3e148f041385c3d816989b5f75aa46d42e1ef3350e47646d61802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf9f58fff876fd63eaa9f50473a3bd353ebf6f5556ca53d42e5a08b6d8fae0e5555b21d9f4a7a874b539ea1cfd04b38795c2bee161f0e7f87cfd4daa0adec77ac7e9dedeb17ef4e7aa1bd417ce0af70efb8283d59e986f5d56ca53d42e5a17970a5bb0bd5072aaad90ecfa53d43a5a9cf50a3f82cfd4daa14dee17aeab6529ea172d4e7a85cdd59e9) (ReplayFast.packedGroup 0 0x1fff41caaab6529ea1d2d4e7abe7d43a8a1f270b8b871dc143e091f058fb13d42bdd))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 43 ||| neg 48 ||| pos 76 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 43 ||| neg 48 ||| pos 76 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 43 ||| neg 48 ||| pos 76 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b76 : f 76 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 86, 97, 152, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 43 ||| neg 48 ||| pos 76 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h86, h97, h152, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b43 b48 b76 b103 b107
