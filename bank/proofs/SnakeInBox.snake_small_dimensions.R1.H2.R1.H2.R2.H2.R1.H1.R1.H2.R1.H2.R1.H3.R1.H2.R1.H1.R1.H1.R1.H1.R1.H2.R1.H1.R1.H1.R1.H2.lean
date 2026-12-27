import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898505))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 46731190542357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 47830836371463) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 1253401)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 88520954929289) (.fork (leaf 101715094462601) (leaf 88520954912905))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 123318403422882320981606548)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 698225385127853240133640929290))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57727112224777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 101716168319113) (leaf 128104984289417)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 130304812884139)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 106114751783085)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 64324987412517)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 65425170161715))) (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 101717107859607)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 98531217821735768226848834)))) (.fork (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 110514274869385)))) (.fork (.fork (leaf 114912455614601) (.fork (leaf 128106595147913) (leaf 128106595131529))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688525) (.fork (leaf 59928820162629) (leaf 59928820162573)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130306155323589) (leaf 130306960662733)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131405666967751) (.fork (leaf 131406606508239) (leaf 122609573945487)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 48933972254741)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (leaf 65427317907539) (.fork (leaf 103367511432038939215151174) (leaf 118211661586583))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855))) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393817))) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 17114816731) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4538831) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716))) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 38119047188)) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 39058980934) (leaf 39327498320))) (.fork (leaf 5210681) (.fork (leaf 5292669) (leaf 5374599))))) (.fork (.fork (.fork (leaf 44162933309) (leaf 44834103871)) (.fork (leaf 5472915) (.fork (leaf 45639508545) (leaf 46444913219)))) (.fork (.fork (leaf 5751477) (.fork (leaf 47921488455) (leaf 5931723))) (.fork (leaf 5939787) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0fd68a5442f592429840082bc42b221e910b4082f4c186617d3051987acc2ae60cd10b08877c27b9308330af54b7267b0209029ae4ce0842e0525c998e48752273930bb50b814a7262e3608da98e4c2bcc3de608330f198782c11163ac98b8c87e62559317630481821f4182609230ba94d3262e8e08c7068d8226c3f8e1dc713904fd2612b6175b068d87a6c138e16271b504cd262e060bbd1ac04f5262de217630ea682d341419394985748237252931e51059a4c52611860cb10eb185ae46c9315c70b8d87eea74931d7d05718edc42ed92249856e85db278930ac30f494b126178a0b450ba28ce427093171b049387a4a609308350fea8217416292f898400822ac2d5617d30f1982f4c3b661f510468828442f4216809cc4c2bc4178a0b630b8287c1411492e898fe385c9c124e08c711444aa263ffe09b5056f48a2618da176317848780c15fa1efd0ff68c22618260cc30ee687a4a5e130c6d0bb182ef43f7a1fed060988c263e5a33709e84c5f343d252d098f14820626a130ba9040c494263b661e330b554a426100209eb0ef585f4c14661eb3061987d4419a21e911ff84882610021e730ab985f4c14661eb3061982344401317a11ff8c21842d012ff18f3a877926fe30d230ba949fc6169608a49df8c5c542f292bf18f59856cc2fa60a330f39831cc7e6125f19a108300273e308b5147885d1a63e30af105b187ffc2c920b2d04b882b8c474208729978c56743fd922f18f838761c79212cf1857882d8c72e21ffe9c78c5c6c3a7528f1868d8581a61e308010b4082644122217509bb8c23042bc927718b088334276e31ebd0fc185c4a66e30ca3067e85d4a7ae315850b894b5c61002086d0bb2821d272e30ccd05668964262e31efb0afd8346c11361fc70463889c274e317c51538c57643bb20bf69138c7c0c730217029638c2f1416c61fff04698334c15c530718600831b4195208a90ff687da43c813bb18fff87acc3b6617d30f19827ac2d562b310fd64e6c618021f610ab087902436317630eb188c44408209029358c7e346ca13ab18487824f42abd32b18bff855943ace1e570edb82ebc3c3e0b1f044f85a7c55a13f318578855c412e217090b24877c256630af105b187ffc1a5a092d1a98c77c4139a0ae29c98c246c3e36169b1098c346c11361e9b0ba38309c148e2a319e008c54264630bc505b187ffc11a60cd3059285c9415c609eb0bf585f4c1a661eb3043982dcc2ae23ed104b848f4612361f1b0b4d8346c11361e9b0ba38309c148e2e809f68c2bc411a20cd1062482c243be12ad195508a34469a20bee9e68c7f7413ba1fec9a68c30045602176114004a346180217c51e108790412361f1b0b4d8346c11361e9b0ba38309c148e3c0105f782ed44921295184968ce4262a30bb517404854610a608a49f28c7eb45ca33a510bd64d9462d36260111284e94615e208d114288334244a3091b0f8d8346c113609c7061389c8250a309490444877c240a30d1b1fc8c271c2ac52f918458879026f230d1b04ad49e463ffe1e2d0b168ce4615e20b630fff87b342d9a25918ef882b8c16e60d330bf548646178a09c90fff4ba462d9a0ae29b48c216c3cb60d1b0f4d87f1c2f8e27209e48c5d8c3ffe16ad1fe0492467e422e809c48c784c51231d9305714c24614ea3e109048c346c2e8d3f118ba38231c1a36089b0bc387f1c3b8e3ec09188c246c3e36169b068d8226c3d3609c706138291c7d813e11860082f143ffe27e105698567c17de09610bb0879046823091b0f8d85a6c1a36089b0f4d8271c184e0a471b5049f8618020bc50fff82fbc12c20ae10bb0879041392091b058d87c6c1936169b068d85c6c11360a9b0f4d85d1c3bb6168704a38309c160e0a47063a8ed8440c20bb50f814bd862e2a1fed0bf285e5276c317c5063685d8c2d7a2fa10ff78e6043f6a1fbd05de85c0c18261fed04ec8328c112a08dd1fd08243264c30acd06668f1863be20b2d05714d18615e20bc50fff85b243d921df09030cfc842f893fa1863882ba25f431fff046687eb412aa2d8106554ce8615c623a18be9827aa7b4317630b298554c3c1925a1851a858d42c1929a1851982aaa63430c010b7887cc4166233c09b50c31b4694217629d50c346c3f8d2aa184b082fba654317c50ae2832b415912ca19710831b269431d630ab18348c2e460c130aa187fb27e4315d90fc74bc866a423a211390c31b42ec61d630ab18750c2e862d2195c08304a6a430c6d0fe38309c1a36089b04e38211c5c431d630ab185d0c6c813a218bb185e1c1a3609c711604f0862ec20bee9610cbb042ec5342184b085d843c81382186368758c2ac6174314204ff0615ea1ef50449830b24f831ec504b24ef06114a2bc185a2877c2678309090f208756c5b83089b0f8d4d706138a096492e0c7ec4121139c18b7885f142b921dc904844fb06648217629760c5d1c118e0d1b044d87f1c3b8e22c18eb18558c3a863e409a60c5d8c2f0e0847068d8226c2e8e09c706138240c3ac615630ea18f10266830d1b04e38758a7a8317630ba38231c1a36089b0bc387f1c3b8e30409f20c348c18252e418b91823726c8317230ff649906177a1fec9d20c7c6416b12a418b98824226483156316208f1062ca60c129620c31b43ac615630aa18a10616ba1fec9820c758c40832f811fc0c7c4c18252f8186368758c2ac6089d15c0c248c3fd933818b1682b8a470308ad05644f6062f7a1fec96c0c20cc2b953581857e87fb24b030d1b042d4e60618da176305de87ef462013e818f16877c25d031f03194085c0a4d03165b054d877ea55030b3104844ca0615fa0c6d0bb187fb43b7a1efd06094e2063dfa1fbd06094c20618da1f030b8185ef46e0316fd0ff649c06178a0cd91f004ac0618da083d0aee87fb27a030c6d0bb187c0c2e0617bd043e8c4063fda2101867e8304a7c030bc504a285ea43f3126018f4d8291a740316810ef8830cc44030a330ab94f0062f8a17630f698574c182538018ff68a0063c823001852387a6c2d35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92913ca4f35610da1e1d161c4d3561002086d05b187ffc6d2a2e95154a833443d6609b30ad985f4c10660a3305e98772c1356176b0af98572c16d60c0b05758ec544f2a17290b40829b42dba091d0f0e8347413220a190fd187d5418d21f210f1187ab42b260c3493cac200410da0b630fff82ca41982176d056e8286414ba1fa304a18584c2d9a1f54974ace99415e1369584008284467c93a9584278e452552b086d066887acc2b6617d3051982f4c13560c0b118a8ec541a522f158bb682b742cd20a189d8ac21b45b4a331590128a692462b08010b408d894125216dd16d24e4562f8a17ff04cb85e9c2b1e154f0ea785d3c2e6e0c4f0f2785e3c176a15fd04ec897c412c2091b0f8d8d3441a36089b0ba38309c7802170295f2cbb644d4933e58b088ed9473ca09910b40899e46e8939e5840082bc416c61fff17c48882411a21df10f59834b42fa60bad05e9833cc3b9609eb052a85b342d0208350fea82b8c2e421f931f544ed9615e2086d0fff85e844d4a15510fe98be24441208330ef882b2c17960d2d05d68295460913a65843089a9417a61fd3061985f4c10660a330f5985dcc119609cb0455831ac2e5615730f65877ac3ea21d911ed2cc1143be12da58668893642c3125a58b6e85862734b089b055d4a6962dba176c98d2c2e44554921a58bb18758c2ac60b431f2049a96401208009d52c30e42d712aa592348b662654b08010bd082064594b0d2104684d29610020af1043682f4c3ce609ab0b40877c42eda17a10b48859a459b133259be285d8a464b09fd06094f4963ffe0b0f04468263a4a4b1fff046b82234126d31258bb18758c2ac615431f204d8961002086d1ba287acc2b6617d3051982f4c13560c0b0b4085db4125220258436858642f3a08189be2c594c2aa60a0c9de2c77ac58e12bc5861882a22678b086d063682d8c2ec61fff0b5e821f42f7a0c130ff68264c2b3a0ae30bb685b343dca1f549962c7bf42e061747068d82fec2c0e08551ca24a316188a1e989862c5d8c17fa087d1ca28304a6e8b080105788334411a20a110b088764474012d458600832842d421f589ca2c7cb43a692945860085f142ec615fd0f7e8226418261dcd06228f2a478921e990b60876a2688b1da90ecc4911617ca3bf09c22c346c3df63bf09822c21b416c617ff0fff87b342c220bad0fa8886143f2a155505aa85874137a1de50fb185c342e59218585e2821b416c61fff049685f5415c6155505aa856142c3a2ff10544492161a3617869c42c7bec510b3aa11e004c2163f0e08470b8d8226c3c0e1ffb1d82c21542e692b058436829a43b3a08790fd1878e41831250585b187ffc3f5a17ad159889814165a2e9117fc4981615e20b630fff877c4139a0c89044482b8c3ea21793042987e4410b217e9139c4bfe615e21ef104a4824443ea12bf9840082bc4115616ab0be9878cc17a61e730ed985a043be20c1106684bbe63e0636f9860385c6c3e8d3af9860987bf4160532f9840087ffc17a609eb0b408b1c414221fad12848334241f33aa104e34fde61a361efa97bcc334411a20a1112144ede62fa609eb16384cde62bfa39c891bcc7ffc3b662bf10f1985aac2f5939798ea487d1415c531798b7885f1416921f4904b24d9e653421fac933ccbb643d653a79863685d8c2e861d4318804f1e62de217c5183c827d43b12168904b24c1e62de217c504c485e2412c937b98bb18758c2ac638210ea18594c108e2db986098d6e611360c2692dcc5f4c131539b98b5587eb253731e730ef84c6e615e20bc505b1830cc146615730ef5877c415c61e850ea289ce2597316f10bb185534169a0cf4945cc2f1c594130b98ed988d643c660cd30ba5822924e730bc505e9830cc2fa60a330aa5877ac70b13539863e87a624a73179b04ed874ec547131398ba185ef43ac62b9904814d8e617361edb0a9d8a8e611223658991cc30042eb209a10eac4b0e61a3a1d549a1cc57642f1d24398a9d874ec50730d1b0b8d85e1c2b8e382097ecc5d1c118e0d1b044d85e1c67b31dc7165048f662bb2154e9eecc7fcc101617d304198322c2b1631d98fec82ce243b317d30aa54fb662d022ed98be982f4a6db30985045249b66138a17589d6cc5f1455b315d90bd34cb663f8e0d1b04e38b28259b308d1040c893662b660a3306054a36613d629090be9828443d662429046849d663e5a2ac89dacc2b8c474208aa99acc76d444e1235985e282d8c3d661db30be9878cc13d6174b163882b8c3a8a08a49b2cc31b42d321599054e876a264b31ff3060585f4c146609eb05a58e16658e208a4942cc5ffc5f320a8f0f1e8243a5f3317ff049e874f42cbd3b99844d8211a573322290ee34ce661a360a8691ccc7be4128a08a496ccc200415e20bc5043682d8c3ffe0a8d110c828442c223a190be987ccc3d661feb0468829843c4216211f0c877c412e615730eb982dcc10660a330f19834cc2e161dab068585fac2e321f99062c87f142e8a2c491d244f866178a1fff069682d144b913a1985e9879cc19e62168910cc200415e20bc5043682d8c3ea21eb304d9856cc2fa60833051982f4c3ce6160b0585826ac13d61f730ae58206c15d617191bb482d143f8a08250ba28b1243be20a8905718edc42eda1d7d062c879a414ba179d0b4087e8c118216130faa4dda610da0b630fff8daa414b20c5d05be85db415c61ebd0b6682eb417aa0b5490b4c200415e20bc50fff828442c2216810ef8834b4168a1d4905908daa248d30801057882f143ffe08ab0b5585f4c3c660bd30f39833cc3b6608d10fa8828442c2216810ef8858841a5a0b450ea44faa63ffe0d2d0ea44daa62c160b0b1d644eaa610021fa1063085a0245530c7118544f2a6715217c49654c2f142f5209450fdc4e2a610fa0c450acc4c2a62f8a0aa30b6285de412ca0b85041c4eca63ffe17ad06968f0a2465317630bc38211c69820d1b044d8271c184e15630eb18348c7f0136298b6e889224c53171b062d4e8a62eda0add050c4c8a614b62229844d8231a7853) (ReplayFast.packedGroup 6 0x25f10fda82f9412361f1b068d8226c2af6177b0b8385d1c3ab61ef50f818e70411e21731063e824242c8a27c09791c30042de20c6d0bb18ff0c3bc21fe1040b87d9c3f6a0be5101182ef43f7a32230b81827f42dfa262386098e88e3fda3b9906134c88e18da174704638346c113617870afd8a08e3fda08950bca4808e5df21ed49fe1c31b42ec635c30f9e822f457870a5f048188f0e4be23dc38ba38b70e1a36091a9ae1c5f142ec6227d068d8246c12b615db051d822ec2f0e1fc70b938e70449861fbd0609827145e1124c3860085bc42f8a0c6d10018a50c2b8208151f3e879043fda0aa50f62821c42dfa0909048185cc46df92943860085bc42f8a1763184182a943c0a080504788b60c3b9a0bcd06098242413fa0cad04818b51466e21f470f2087ba42e3609c10b60875643a761d990f8c4b60e180236830fa385c6c180e24fd0b60879042bfa2d449b41c31b42ec6090304fe85bf418261fed18de8330c49070d2704fa8226c110d30838bb18f00c18261dcd19ac830042de217c50fa38231c198e171b044d82a6c180e0a5b067d825943d8a1db50484857542e622a038b608c80e19e20aa10f204f00e2f8a09fd04e28240c12ca2803866382a6c19f52003860085bc42f8a17630ad2832947cfa337d0f20822c42d8226fd0ee682f341826090904fe87ec4120636fd9914833c24dfb17631c7e8304c13fa09030fa385c6c180e24fd8eda8575271fb16f10be285d8c148a0c930484827d43f621f071314833c266fb0c010be285d8c2d420ca116a28556413fa1f1910bec311418253e7d8600831b42b8208150f2087fb42dfa2d44913ec5d1c48fa29bd1aee4d1f63cc21e40923ec5d8c3f6a25f10b8187c0c3e3609fd0fde8b6e24f7b0c6d048d87c6c1a36089b0ba38789c184e090318de8dc02537b0c7d06274c6f62ec60bbd0481827f4611136bd85e687e224d7b0d1b0bc38c5c2557b1f190eac4caf63d8a0908915ec7bec1a3617870fe38f00462e138bd862a8e2b46d5a38dd04a08284473ba3b9d0bff8a6b4180217c51e8e87d9c3aae17ef0bdb8297c12be090f0567821bc3bb20ba10f30833443c821eb304d98246c3e36169b0be9820cc1a36089b0f4d826ac13d615cb0ba38309c148e3c0106278cf146bbb15fd04814977670921f469ceec31b4735a225d0a9e820f42bba1e0f064787a3c3a6e0ba70b4b87fb459bb0a470f4d85a6c4be138dd8400831b440ba22ad0b4082f4c2fa61eb3046882a4458ba2fed1cd6889742a7a083d0aee8783c191e1e8f0e9b85fdc174e1fed0b8a857f4176a3084912ec243c78bb1e61150e4b176735a305d04878217c3cc22b9c982ec8db47a39205d8bff83084723a29ad15ce8ee7646da085e95cec30042f8a17631e8e87d9c3aae17ef0bdb8297c12be090f0567821bc3bb20b610afe8790412360b1b0f8d8346c2e36089b0ba38251c184e3c0104818313c59da087d064a82da411ba0ca306094f47615c20a0f05d385a5c5ad9391d9cd68a8742a7a1e0f064787a3c3a6e0ba70b4b8d342543b0c01063687d9c3aae17ef0bdb8297c12be090f0eee830f416c2380097f6c5ffc127e1f0f0a9e8217a57db090319f6c21f4182523ed84fe8240a7bdb1ef5057a8224c138525ed8be285d8c2f0e1f8704238346c2e36089b0a9d832ec184e3ca906098f3b613fa26d89676c31b412361f1b0b4d8346c11361e9b0ba38309c148e3c0116e44edb613760a7b19b6c20e43af1236d857087c3a7adb08a90f204b5b62f8a1e0f064787a3c3a6e17f704ec897c412361f1b068d8226c2e8e0c271e008cde278db0af1047582bac2fa60a330f39856cc19a208d10b088deb62d221df093d6c2f1416c61fc504c2859e43f860ae296d6c2b84141d35ad8fb3896b615c20ba69cd6c5ffc535b0a8f05708597a435b09d90aec8563a5d5b0d1b053d4dab62d1e0ae10f2f4eab610021d410aa087ce2455b08010b408298417a617d30f994e2b6178a17c5043682d8c2ffe0bf91d4a8d33411060c83054187a0c122e0a370f7b87bbc3d3e0b3f0f5f876fc3cbe1dcf0697857645f9a0861135282f4c2fa60bb304c5823ac3f461fe90f9c82ce43d0a1e3097e6cf73415220bb50b8a857f4639a308515804f73611a215b3051982bac3f460cdd18e6c2ed44be2091b0f8d85a6c1a36089b0f4d85d1c184e0a471e008c202699b086d1a6a8fed41422161105d08f4346d1a0d291e268e53411a21eb30ad985f4c146609ab06058bc52729b08010578821b41a4216910ef8879cc2ae617d3051987fcc3b563a289e26c200415e20bc5043685a0417a61fd3049985f4c10660d330f5987fcc2a9608eb0b5985eac11a21f910bb68792415ba08a5050c854e414ba1fa29b46c200410da3a0d046888c342d020bd30fe9824cc2fa60833069982ecc3fe6098b047585fcc2f561e3110128a1d42ed9230d908682bc27a1b080105788d5d42d02340d1d0682344421b32a50b4887fcc3be2260d8be9879ca741b1eb30ad985f4c146634a5060589692681b08010578821b416c61fff107a8882411a21df10f59826cc2b6617d30419828cc19e616cb0bb5857cc2b960c0b057587e542e520a6d0b6e824743c3a0d1d050c87e8c12aa0c6905908788c3d5a0b930ea4483d610020af1069085a443be21e730be9827cc3fe617290b6e828626aeb0af105e287ffc17a60c330be9828cc3d66084b0aa5822ac2ae608d10ef8825243c920bad045285b343b0928758436829b41a523e349fdac2bc4178a086d05b187ffc406a17a1043089a9417a61fd30619824cc2fa608330519834cc3d660bb30ff98262c1096154b04658272c11560c6b047585acc2fe61ecb0ef585eac3ea21f950fc887bc412921e490f1882eb4114a16cd057187614586a323505368f8d62dba1643060c87ce43f460bb904b44c8d62ffe1de504de87552586b086d0ff48f3542a72176d05e187e8a406b08010436833443d6609b30ad985f4c10660a3305e985b2c135615cb05b58302c15d61f951d8a8f3542eda0add050c859a42d02))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd104688584412921df096bdc7ffc3f5a27910bd64e5ee17a617d304754c5ee3ffe0bd3061985f4c14661eb30455855cc7ca1327b8be285e1c108e0d1b044d85dec3ab6287b9ce08259260f715fd1c5d481ee18da1763044e87c4c3d8527bb8fe38589c1a361e9b042d85d6c53752dbb868d85c6c10b6155b14ddce70419e131bb857882d8c3ffe09ab0ed585f4c146608ab0ab9877ac79771fad0bd687b342d9a3c609c5dc300418da27db0f4085a8419421ea11f798346c2fb63d3b119dc2a7416313d3b8b7885f142ec617db057d85c1c3a8e0b19060a87ca42cfa29d3054987c4c13ea0ab1048487b14115a2d45065d87aec2e361e9b0bfd8241c10aa0cb493edc300466b60d1b042d85eec2ef617070ac38751c55b61e410f8d8326c11360a9b0ead82eec7382240a956dc30042f8a176304e087b042b8220db114d85a4c170a167c906dc31b43ffe16ad044e876f44da62d9b160d4cd6e18020c6d0fff85ab412360a3b045d826ec2f0e1e470f20827043d8215c11acd87fb4113a17bd0ede89b4c3e321d590ab4830e43d721fbb043d831ec2e36089b0f4d87dec170e0c8704fa8b66e78f20c2c9acdc5d8c16d20b190fed85c6c3f760c95046e8328c2d460c13061c85a4c1571229b863685f6c2f760b19055c82da42ad21fed061c8311c15360bba9b8dc5f14180a251b11948b284107209c7068d826ea6a3709b50fff4946e2f8a0c0505bc88ca459422533053d4b86e2db20bc49b0dc5ffc3fe6086b040c828641a521edc9e0dc55cc3be12c1b860087b042b8209f49c0dcf9042cc5281b843e87fb44eb20c129ff5c7cb42ea52feb8b7885f1418da17630fff85ab43ce22aab0fe38309c2c4e0d1b044d87a6c13361f5b0bdd85dec2b0e1d4705638271c3e361dbb042385d6c738236ab1f55899ac3ba60d050ab18ed2c113a1f130ff6859f43e460c39196c820b42b860b8504b287b1412120b310fc482a641571266b85e287ffc13920bc50fff82e7c3cbe0bef05db8317c3f5e17670aab87e7c2abe090f04da82b4c111a1f0d182585b6442e52dab860085bc42f8a0aa116a2833c43d8a2a409f55c300416c2347c9b55c30042cc21d610f204aaae7802095105e287ffc1392334b04da82e7a71570c010be2831b42ec63d410b818db2c138e15c70ee385f1c1a36171b044d87a6c1236095b0aed828ec11761727046d82d1c11f61e5b1ce08facc3c82348b05b087b042d821f1906788b72c194a16930eac85d641826167d0f1a87db42ea615790f744b72e2de217c50bb18259462f209c504848304c15261f889b65c31b42ec6258b1da585e1c3f0e0847044e87c4c1a36171b044d85dec3a8e0cbb0ead859f47382348a9da5c5f141a0a1d6299a5c2e7c3cbe0bef05db8317c3f5e17670aab87e7c2bfa0bc50fff8c62c11361f1b0acd8211c3b8e258b0aaf82b4c111a1f0d0eea8c12e178a3d8b0f308243c2db20bf91c56880d414720a1118f94f62e18021e4105b08afca4b1717c50bb1834146081318b8be28756c3c760abb047d8229c73823eb30eea8ac2c1a0a0c4f1a45c5bc42f8a1763043e8304c138a0965042283264121216510bac4ac2e18020bc50fff8557c15a6088d0f868e82c3c82094105b08243c2db20bf91cf98e2b2741717c50bb18313c10fa2ced0609827144611240b8be285d8c19623b93065283314138a0c39060987c4c2d712bf385e28243c2dc216d905fc8e2b4128239f3901a828e463e716111e86487ce70e63b289f79c28ec11763eb29b79c7c6c4de735b91e004ebce58e2273904f585fac2fa60d33043982dcc66e538f384558bdcc155530f384e38309c148e397297b9c5f4c14660bd30f39831cc66e708010578855c412e21fd104188b74a72e717c50482886c262e71e430b94485ce178a1fff05fc87c3469a926738bc38211c1a36089b04e38309c43492c73844e87fb268e71ec50fac491ce636617c49c39c200415e208ab0b5585f4c3c660bd30f39876cc19a208d10508858443b2209910ef882adc2b5e168098d9c97c41a0a34109f59c30042f8a17630b50832845a8a0b5904e28cfb43e312cb38fff876cc46f21e331cdc4a2ce10020af104d5876ac2f5617d30519834cc3d6615730499823443be216910b40494ce1a3609c69c99c7fcc10d620250f6e858627c670cad04fe8dfc26c67176d0f6e826ac2fa6086a9919c7b342d9a3c338ef882b8c3b0a24338fa28229270670801057882d8c15c6273904f585fac2d0217d3069987acc16e637ad04684b74e2d0209b10ef84974e10da33150b0c4a74e2ab60b5b0b8d82a6c1976093b1d2049b4e2f8a1763065282a94198a09c5060987f1c184e0d1b044d85eec3b763aa49fa9c5b342e252f5384dc856e43ff20c389da9c30e4156216b899a9c200410da1fc91fc94b54e10da0a19040c828742e5129538636833d415ea089d06588270a6ca70bc50621826142e252a5385e285b642e1d225385e285b642a6d2c538b40824a410312453869485db270a71eab069987d2a60a708d104c88dd127f270801043685f24103215369dc9c5bc42f8a160506588259419e2178512e04964e15aa1ed505e687c42632733130fd38273c179e0acf0fda897c412361f1b0b4d8346c11361e9b0ba38309c148e3c0111384824e18da1fc706138346c11361efb04238a08a662717c513d18269418ca1ed30ae98bb8c4fc62a131c098257c3f6a0be51309c97c4708a091a9509c31b42ec608bd052f87ed44be23dc306814e04e2ec60c130fe38346c2e8e2fe38afe876d41a0527e3860085bc42ec61de10ff08205c1a2e1f67060987ed417ca1fc70f6a8346c100d2ee3860085bc418da17630f9e831f42ffa3f6305f085f841a2e175906098c38e1976171b04134fd8e2ec6236306098309c11361f1b12f88a6f246c70c6d0bb18260c2b061d8305c187bb412be0ae105f2825844be2091b058d87c6c1a36171b044d85c1c3bb60cbb0b3d878ec3dea1f190eb8875642ef21ee893d1c5bc42f8a0c6d0bb18bc8c13061d83068b87b8c12be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f750baa82c242c612f2f843682d8c3ffe0c6305318290c1086176d04d5876ac2fa60a330455877ac51221dac9f17c2d8c3fe60a0b0be9878cc13d616eb057182f0c18c52c2f8f7e85d4a685f0c27044d87c6c6d55282f84ad882443ab6175b044d87a6c108e16271ce74af3e2c4e227099e7cb70c6d5523cf8638823e45b9f167b0b8d82c6c4be139cf9580889c2539f0a3b045d8aaf2439f091b0b4d8346c3d36174705238ac043e0532cf843687fcc141617d30f19826ac2dd638c70bb64c33e2f5616810699824ca5e9f16690b404dd3e10da1d6f05778e6242a960b4b1ea7c5f4c146609ab060582bac2eda224f050c4853e14860a631727c23ac3dd617d3069982f4c3ce63b0e9127c297418c53c4f84368f63c2fa6087304758e31c2eda1dab0bd5828cc1a66338e93c7c21b42ffe363295c7c56cc16a1338f8ab9824cc66e53d8f843682f4c3ce609ab19b985db42ce638c7069987baa5d1f086d108785f4c17a61e7304d58cdcc2eda0a731f7388092491f1db50f7e8780a511f274706364c23e3e3a15a89047c5a0472f60a629787c2bc4561e0bc49387c564414b13b0f8b398cdca561f1e7315e088c3e16c609eb050d8314c15c5250f8efb824dc4be1290f8e9b85a5c4be1210f8bff8e4ca7c1f15fd0bac4b83e2fa60c8b05c585f6459512a0f863685d8c13060b830b5c4b03e44a633529a07c24d41591240f9e7b8201a701f0c01063683394133e2e1710118a214100d27f78b8887e2277ef17630b8887f346dae0c129efbc5bc42f8a17630f628271412120c13059885c443f9a1f889b7bcebdc780222f69d7bc309c55ef089b0f8d897c245ef39fb12f84f3de1a36091b12f84d3de41ee23b6927bc31b42ec61efd057e8988a41ef17c50b02858ba5eef0c010b7888ddc2ec53b77863682bf42bfa37d691bbc2ad43e0639fb0ba387d1c1a36171b04ad8336c147616070fe3874ec124e2aa7060987bf45f6e0b110b888790412120aad062882b247f6f1da1045a4bede180215990ecc8d2dc113216a91b2348ede4d2e086f0fb38d6de2f8a17b70bf78755c173e0c7d1b5b82e142c5d36b78be28297c63ae1ea504af8217c2f3e31370b174d2de18020c6d048185d1c3e8e0d1b0b8d8246c147608bb0bc3874ec2b321d99044c87aa42d521f590ff6833a43c813137863685d8c7382327b04ad82d6c2eb60d1b054d87a6c2a7617470f13824ec2c4e090315538304c13fa0cfd1bebc22643fda3bd78f5487a6257af1fc70b1389eec1a361e9b0fd887d6c2eb626e704844c75e12be085f0bcf88b5c2c5d36d79e018e65c2e36163b0e9d8c21a45af0cb11a6b8c55c46ad34d78b7885f14732e21570b8d8240c2ab608db066389b9c15360909067d8da5a46af176306098aa9c124e1db50b8d87d1c3e0531579cb387f1a42af0c6d0bb18e65c3aa60cfd0b8d8c9ec3fda1fbb0f5489dea58af15c515538304a48af15b90be285eec3f76087b068d85c6c11360a3b0fbd87d1c16760965048187a6412b2089892cbc2b14121139978be285d8c3ef61f4704b28754c120536978ae2825924d2f17c50bd28574c3da60a5f1a4b831f4173d34978b7885d8c7fce2517064282a14136e17af0f37830bc14de37e70f4c82cec1136087b065882ae24a2f0b9f0bb185fbc2f6e095f042f8a85a5c2f0c01063687d9419ca1ed4950bc304c3f8e0a27068d82a6c2a761747049d8df9c3d322fe3044c4ff9e2de2160911734df9e10de095f0b17831b43d523ae7068d85d1c10be3c0106138226c108e2ee70ff64fb9e3c660a0a9773c76d415fa0d029373c5c446d793ae78fe38217c780132e797b38f00245cf0c010b78877842fc21e09068b8a39e2b323c011073cea842a753f6786098bd9e184e089b0f8d8faaa76cf1e9904ac8259266cf0a470f4d85a6c7d552d678f94832c4754d25678bd885de272cf0d1b0ba3876d43e0521679d508304a7ccf1763048d87c6c1a36089b0ba38309c420209029e33c32c47d56091b064d8346c153617db0bdd82eec16320ab90bb4830e2774f1fff0f59876cc2fa61e330f3985aac776217ac9cd3c5d1c1a36091b1f554869e3e8e38f10f4c4ba9e3b9a0ac312418f122754f32a71f554aa9e3b9a3c489953c246c3e360d1b044d854ec5ef61e3b044c87a62614f0c6d0bb18bdec1a3617870fe387fb4182617bd11f648c9e18fa1fb50f814b49e131a23289a93c30443be125278624877c2724f0af1058482442624f1fff0ad982aac5ca12e278b788242410a23ec69d13c5f14484e0d1b0a9d85d1c3b3217a504814909e2de217c504ad87f1c12123c0104228240c3b323bc79c7887d1a578f0af10fff87eb42f5a08891d28824443ce617d306594c71e3f5a3f470bd64fb1e2de217c506368246c12b608bb0bc38242460e21fed0f6285bf43eb138c7843682d8c19060a8304314fd1e3ffe0acd06668e3ea4e8f1fed1da3c5e1c108e0d1b044d85d1c184e3c0105814951e2f8a09bb053d823e419f21ff9041c4b91e3eb236478528879024c8f17c5063685d1c3e8e0d1b0b8d826ec2f0e1fbb0ff687aa42d862f529023c259450060b0297c3c5f1418da17630bde821f43fda178704238346c1136177b06138f004630f35c106094861e18da0b0306818f004187a3a229d43c5bc42f8a095b195e8f21e1802091b051d822ec3c821f19191c4c21e113215989043c27042d313f07863682cf43fda24850aa34ec1e10fa1e270f494cc1e2bfa1f589183c242418260d23065685d4a4a0f17ff0fff824a43c6215bd04e685c4a5c0f3c0104b24d81e13821d989303c576c14f616e9047c4c81e2fa609aa9103c30042f8a17790fbc833142d4216e89403c5d8c78023af89003c7ffc11d62afb05754dfee18c60a631dfdc2f0c57f7084305714cfee78022e8091fdc25f418a53dfb863685d8c3e7a08bd06814e7ee12361f1b0b4d8346c11361e9b0ba38309c148e3d00957dc5f4c14660aab0fd685eb43d9a16cd1c7dc2bc416c61fff0f39827ac78c12f7b8bdd88a6c4ef716c30adc4edee15e2) (ReplayFast.packedGroup 6 0x5f618fe3924041a3617231fc855d86178a1fff056995984114a21d904d552d864d7a1efab9b0c7634ad8236a115cc8e73afac3169b130098882dac30bc50fff82b4c114a154b05a585f4c146609ab060582bacccc225d2b0b0c5d042d0141618fd787ed42f8a0b8f2730c57646ded7661a930831baacc3362904365998610da374f048e8298ab4c30bc50fff8229470a61faca930c2f142f8a1fff04da9c68415f21ef905fc857e42e5e15ef04178774c2f8a0b8f0aec82e14c0c316f10be28228c18e2178d0ab18271c3b8e17c7068d8226c3d36095b047d8796c73820cf104b282cc44b2d5da18451831c41962156304e385f1c1a361e9b04ad8796c537549a1844c8f2a2e3431faf20d09868675ee3c00a0d0d2a8419a20a113b5083084c94176a1840082f143ffe168105e985f4c2a967ca0a550c2f143ffe1db30f1985d2cf94308a50569857bc3b1a2472ba50c2ca414222da4b250c5f1419a208d105c78204415221e910aec8233c2bfa0bb5259057c8610021eb30ff9823441a420a18b390d5b04f20217031e809ac8641f237b8a590c30042f8a0c6d0bb18e7ec66f21e410ba387d1c1a36171b05fd8581c2f0e1fc70e9d821542e6a1f350f8a87fb42f7a09a91d1387664155a217cab10c76443be166218fd485a028c431e990ecc82264102216fd0fac82a4416a16221848d87c6c1a36089b0ba38309c44e17421b3e085f14df820d050ef75e08618da176305de87ef43fda15c306098248c2cc57fc18b81954043e056fc18be2834142e2e6881128759f06dd8217170fef857bc162e1def049b878dc3f7e09bf1638827ac2fd617d3069987acc11560b730bb19030415be3af720e0947062e0638810f81507062e8e0d1b048d8943add83754136a093d04ad834e410bb159b06e9821f030ba38231c7e220d1b044d8ed1c3f8e1dc721205f3063f8e1dc71b505b3066a4e1680a660de304e9833d4105de87ef449ee1702bc60c7c0c404617471f8887a541a3616070b9a503063ffe08cd04da8edec2b594f41b5a08271c3b8e0d1b044d87f1c118e3150b5a0c758c2ac65d410ba38346c3f8e36a0bea0c5f4c17155d41bf20831b2da830967062b897c2ea830c6d048d85a6c439e0d1b0f4d85d1c138e0a470b818758cdc821562bf20c5c0c3e066e4185ae8b1ca9c83178704238346c1136174704e38309cd48317030f818758c2ac61f131e205090618da17630eb18558c3e860b431690551062f8a17ff2bc08285c3fae0cef049f9de042f7d50418400828642c320c69049485a02df031703268087c0aef030d053b4055e06180216f10be295a0413a20bd106048282417e209370fc683414bb0317630fff85ab4f20217030f818dee4138e15c7068d85c6c2f0e1fc70f838761c44e23a790b7a82a4c185976819358897c2ad0316f12640858243c1217170fc692204e50379010b818dee4138e0d1b0bc387f1c5d014c818be29c20489020d05045f5120691021def12f89a20673f61f4ea440c34142f897081b9808b3748e021def12f88246c3e360d1b044d85d1c184e2e80a380c7e34d6025d010b815ac06118e089b19ec5cc06117e1f8d17ec85c0c59ba5d019c109b40679ee09c6a680c21f42f7a24f6aa80c7ef4177a24f6a280c5ea410b179019ea08d3247e223b46a480c31b43f8e0c27068d8226c2e8e0847132087c0a9c03086d05b187fcc141617d30f19826ac13d616eb05718298c18c61f83041185db2b8030c210f205b00613fa1d58a600cc9641789740199cc82432a8031edb0bdd856a42b7178018bb682b8c3b560a330ef55c00612c234d0a800c21b411563d4f05554fffe15e20bc505b187ffc2a921f451dac876b247ff0b4504b44f7fe3f7a1e9296ffc5e643a9135ff8400821b416c61fff112f8f9fc3ada0c830b418585c106e166d0ab68e31c659e08eb067582bac2c320a190be9820cc14660bd30f3982acc2be60c2b0ad982d2c15562cef197782b34119a168104888348416a13e7f840082bc410da1fff1edf832042da21ed10f008fcfc19d616eb0419878cc2be60ccb06158282c2c3220bf0bba82dd41a3a08cd0af24f6fe10020af11b9f827842bc216011f9f82bac14662b8e975fc579412721774935fc2f1410da176d069487614114a17450ea2825a2497f0bc505b182b8c118a36d8905fc290c62e53f3f85318290c423d373f84368a67c4a7e17d30ff9823ac14320c63052e88dba4a7f0b6305e9879cc2f9609ab04f58b37c547e0a63152f8afea547f0801043687ffc19d60aeb0b75820cc14661e330559830ac2b660aab0505876b42c320a191f6f85a042cd20d21143785db414860d1d0fba8e49c16a13edf840082d8c3ffe1f410660875d43eea087504218ce0259bf0801057882f1410da0b630fff82b34199a1df1057187d1454be0ceb057585bac10660a330f198312c16960a0b04528586414321d850694824a45e9e176c952fc318c1786236e912fc2f1416c61fff057b8cd4c3fe6080b06058282c2fa608330519878cc13d60c4b05a582aac2dd60c6305318210c3c863eee94cfc200415e20bc5043682d8c3ffe1d650bb282a7c1a021e6d108f823ac19d60aeb0b7585f4c10660a330f19879cc13d615f3061582d2c141616190b948790c2eea15750b84824e4199a246e908fc2f1416c61fff06318298c10861e4313f785ca42c321ff304058302c2fa608330519827ac18960b4b05558fbba4fdf0bc505b187ffc13e615f30ef985f4c10660a3304f58752c19560a4b1f77c2b8c17261d930452876b4159a1d849977c20043e820cc10bba4b3be10020af105e287ffc3b5a0b750aba823042e520a31049c877c42a9208a499b7cf004739d236f857882f1410da0b630fff8298c5e5e0a4304218790c159a176d04d5876ac2fa60a3304258552c2ae61deb1e19491be3be2243305714a1be15e2086d0fff823345e5e08eb067585bac3dd620070be9820cc3c660d330b5a82f4c3ce616cb04d585ecc2b960c2b0505859cc66e61f950bb6858641a520a43068e878741652)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176ca9a4c29c44701634984a29c1c4ef620aeb1a30828cc4fe1754984039c3c4180d65498600834443f9a1f890fe0893f29293082306315c5262de2176305a9833243b897e498b4d88f443d360a473b24c31b43bba4b70b324c30042de2084705238226c3d361d5b0b4d99122c4930c010b788309c2c4e089b0f4d87c6c2eb664498f208314412117849860085bc42f8a0c6d0bb185d1c3e8e0cc7068d85c6c1536091b04ad828ec2c0e17870fe3874ec19f61e4104848226478025589057e87bf43fda0c1306548a312ab130c010be285d8c83120ba506528311418267b5105568feda831316f10be2831b43d320ca90ff685a54116a0cc90ba48246412c96a89860085bc42f8a15fd3c4485d1c1a36091b04ad822ec3c8209090628875a468e57889868187774430d68898be297424134a17a51e00903c43f8e082706138589c2bfa0d1b0b8d8226c3d363b470a9d832ec3e36175b0ecc9abc460e21f58ae84d8424eee24771058187c0c1a3608470afe830f42a76089b127b878ec93416109860085f1418da17630ba387d1c1a36171b048d8256c147608bb0b0385e1c3f8e1727046d874ec2df60c0704939b3c4ede255f10afe96fc43b3208a906548c1c43c821fed171387d643bba0aa504e28efdc182615d50f4989fdc11ea0a14adf8c5bc42f8a1763065282114188a090906099ed44155a17533af8c3034116955f18600831b42ec6089931e88f2a413320c130454832a43dfa0aad0f2087fb42d2a08b4bb78c3004d5e2089931e88266418a23d6cb578c30042de217c50528859443c82090904549c742d9e30c010be287a94174a15990ecc82264115230710afe8b91ae1e30d1b0b8d87d1ceee140f19e009cdc4bee30a27044c82a6c127577718bc387f1c78024771863682c0c3e061e5d25b8c30f43fd973718be285e9451cd6371860085bc418da17630b288294412121e410b8887664135208210ff687b54c022153519b88304a82e308bb0bac5f9c616c61ff3050585f4c3c6609eb0b758298c18c61fc3061182b8c3f0632cea938c5f14ada21762a138c5bc42f8a17630f62827141212095b0bad8346c3d3617470b13921c667da0b02b838c21b416c60a6306318590c18861fc306119e002ef63086d0f39855cc2fa60a330475876ac14c60c630b218308c2ed943b1843485db2fb630a5d0bb6576c62f8a2a0f0f5c82e142b5155b18b7885d8c12b61fc724d89cd44121149b18bb187f1c2e4e0c1305918b0bafd63260d045557ac615e20b63215887ffaed6372b1057855ac62f624750b358c5dec19f60d1b054d87f1c198e2806b958c79cc19e61d490ef850ac62c5a1e2d12c8572c63be21e2d0ed6532c62de217c506369f544e46278b18b7885f1418da17633fe0924042e8e1f4704638346c2e36089b0bc38249c3b8e1fed0fa18798c16460c130fc293d444b2e0964a198c5f1418da1fbd05de893dca2625cd10ff685b1416461f87193d85c6c3e4e4830a898c5f142ec609dd0f919ff042e8e0cc7068d82a6c3f8e1727067d8304c2d8a483104b25c8c63fba1fed33a885e1c3f0a0d1b04b28789c158a4f510484590c612b66551068d82bf4d06317470581520c62de217c5065285e142ea60aad048457f4610020bd3058585a043f520c58b3e8c256c2eb60d1b0f4d85d1c3c4e162715538a01ac7a316f10be285d1c3e8e0d1b0b8d8256c14761d3b048482264108a1598b4e8d4004d52149d18fc28aa9ae3a308450ecc547462a761d3b068d85c6c2f0e1f47252882bf4160556d184e985b4c182546d18be2825942d720979061c52b4615e21fff0524879242a9264510ed65734618da176305de87ef44c4554d18b788256c13760a7b0484820e44acd48d1857882f1413561dab0be9828cc2a9615731de053d463f7a0b430fe687a4acea324f7144751d46155a0ac8bda8c5d8c19b61fc705649cd46155a0c12a9a8c776c2cf616e90ebc5f5462ef60cfb068d82a6c2f0e0cc725285954612b61d5b068d8226c2e8e084725285c54618da091b0b4d8346c3d361747052387fb43fba0bbd0f8159946fa821ff2a328c77c42b9a5c5105898229294a30c6d3fe087f743fd96251852387a6c2d3636aaae28c2f142a8a23fea628c2bc42e12088905605914615e20bc505b187ffc135a0acd06668e5e43be1605185e282d8c15c615cd0ea287a14114977919eb882f12af230af104a48592411417b91857882f1416c60ae30ae682e4c191208a4a1c8c2bc4178a0b630fff87fcc10160c0b050585f4c10660a330f19827ac1a560b4b055585bac14c60c630fc182b8c3b260b930ed682294191215ccad48c893c2ed96a91857882f1416c61fff0ff98302c141632cf0be9828cc3c663e2f059582d2c2dd61f63053193804e12309130f09822943b5a7f118aa485cb2be2326bf05715bc462bb21e96a788c76d4f2217711862697682ae230c71067859c462f8a0d050f315ec463f5a16ab0f19876cc4ee173118b9c8b54aa62315d905a758c4611361dc6a188c2bc419661eb318788234418661d9105198f06a8a2317910b2c5e4462f1a56c13ff097d8444e171118fff82f4c186617d30519822ac3bd61fad3af085eb2ac231fff04d5876ac2fa60a330455877ace4231fad210885eb2c42333cf0ba35084615e20b630fff858b43c5a3530ba08c81444a8d5411868299f82c82308550f9a510462f8a09990ecc82264194a3306b808d220485c150118aec8253ac0231fbd0fe685752ffc3174704638346c11361fc72bf0c771ccfc3178d1b5051f86178a0945228056f8615e20cd1046883044ac4153e1857882d8c3ffe2c711e5d577863b5631bb26f0c28cc778975e1857882d8c64c21ffea2f0c7ffc58e21fad0fff8b1c4566217aca8f0ce2ac120561e1989387eb283c31eb31dbc8ee9abdc30af105b182c142e0a1f050f3385e5c10ae0ab70ad7825bc16de16ef20b09d98285c30c4d24705f386149a25f1048d87c6c2d360d1b044d87a6c138e0c2705239090291c379012b6085c0cd6422270a070c7634e6c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa753bec85a34121e162b0f1585f4c146615b30b6c8334411a257d90567935e63d221591294c555e62f8a0cb10bc2979e49072178704238346c1136085b0bbd8756c77255e798b7888ca46d223f4912e0833c2ccf308a3063885de419e20cb9041c529e6178a0b6305d3824f446522ca13ff08da44138e15c705e38346c2e360a9b0aed822ec13760a7b0ebd8791c3f8e17270e9d87eec168e0c3b389c87e9cfe7241b90633830e4d572094534dc8219cf3721eb323ac85f4c130a09eb0bd382b8c13267038bcdcdf3a49e220ce6b4dcc5d8c1962474928dcc304c1a4662c8a0dcc5f1411460c710bbc9d04410721e190461832c42b720ba506785aae6178a17c5063685d8c18ce0c390b7c8219c196231492f7491d24174a1e1905548304c19e21fed0691833f466e2080d046e5fce62f8a0ca50be292ce42d8a4138ab9cc7acc3b6617d30f19827ac2e963858a59cc31b42ec61dc50b718754c120617032c9c87db4f27216990f0c832545c8179398eda859f2b2730c6d0ff6827a4467571398be28f83c138a4139b81c85e9afc730bc50be2988e4174e093d11948b284138e0d1b056c822ec2f4e1fa71e769c0e2c4730bc50be2833643f4e17a712f6920e4594209c7381c8346c138a09fd20b8520e679a20c6cb81cc5d8c138e15c7068d85c6c3f8e1d3b1e548304aefb3093d3a4c55f6618da61d90fee827743fda17870fc38211c148e0d1b0b8d8226c3d36085b0fad85dec3c4e1ddb065d87c9c3ab61e3b061385a6c73827958b0ecc8ca459427fe104e38346c3f8e5c99394c55b66114646c8b36cc2f143a8a1545296c56b6612660a6906999cb662f56176ca96cc2bc43ffe1ff3060585f4c14661e730595856cc15561df10468833441112529905d6826442e5960d9b1648304a81b308d10f24877c2beb30801139c930042c320a190494998828eb30bc5185c87ffab6b30bc50f7c857e43f9d73598461832c48da20962a1acc300494321e410ed482a843d320cf1063e85cc46c7179598b7885f142ec64e5904b2827143d8a0c13048485f342e627798a72cc30042f8a0ca519be879043d820cf10b7885f142ec64d990fd8831c43e3209090f7482914e8b36c01060955166180208710f5085834121a08a338a452166bf320cf13bcc82a84171236070f2057e662de20d310ac48d112ef330c01150187e22cf3316f10be285d8c194a17850fc299a6412120c130fd88f682fb331dcd0ea18f7fadb333b670be2536662de217c50bb198664194a09c50f628304c12121d43043e8f422c33316f10be285d8c12ca08450622824247c660c12b34cc5bc42f8a176304b285e143f0a2306b94cc57f4a3c15299840082bc417a61e733660572663b6a7fc1264cd5b04ffc174999b288faaaa9330c7d324cc76d4ba12171105889aa22d1333dc90bc5522662f8a3c871d4383294198a3b52bf8cd3fa412a250190af4830042de21763348c855343a9a0b4d17ec87c0c2e065219068d85c1c138e38210fc385c6c2d0e48190f20822c42b820af4b48cc5bc42ec67281044283214150a17f118a48bf643e061703121c85e3c18fa4a19129c8a0e46c714a19860085b04410d5219863682a1c2f0e2ca10ae385c6c3e0e7819063682274193a2cb8bc0cc7fb416ba175d1ea45206610e20a950b065406680323eab0f87500667d566fe8bff4c5a2c3b1631d8b7f4c283ce5014fe9848d85a6c1a361e9b0ba38271c148e35c8b5f4c5f142bb26720b9f4c31b42ec61f3d05578780c114608c731888558aebd3080105e2821b416c609850f9c82b8c1a5209290bb685a0410d2157d228857ba611861d631b2487ae2edd37ae90b55878cc3b667ce8bd74c7ffca5d209b5146c94f82e5d36ce905e254ba63ce617d30f599f3a66a362f78ae74c5aaca7c16ce98ac29de443caa0a88aa74c7ffc136a6768a274cbab416f178e98f4d825eab1d31dab05759eda291d3095b0ead85d6c1a36089b0f4d85d1c108e162719fd5dda63e3626f311e859da6400e31bb3db4d598414c55b698f8d89bcc73f54b6985e285ffc3f325d69062c50da6180233c10b78575a62e8a177cb6b4c86443ffe79692b30826d4637545698b8c82162f2d335ff28b4929a2d2d31619050c82ca4cc4151698400821b43ffe09b53a508801c62f620350b408298c2c22091d1d0688c3411a14a69843687ffca0026a91050c826d4400e31bb2d48531a6178a1fff043b8b86c139258a92654946a4ad521737063e9f7243e6e086d135285e8410c20bd30fe9830cc126617d30419828cc1a660cb30f59822ac11d616b30b85855cc12161deb0bd58318c2e32176d0fce8941414ba1d51062c546a6acc261a98bd5834cc126626a4af54c21b416c609ab04f592d22ad5326a53354c2d8c3ffe0bd3061985f4c1466154b0495822ac11d61deb05319d2a418c54ca9a45485f12e9531f83052182b8cf7221d930ed6562a62f8a70a92454c57642e6d70a985e287ffc2e6e0c7d3ee487cdc19b24d2904e485f14b8520cdd2b3087c0c13561f470be985c6c3d66154b0e9d87a64174a4528a694c5f142f4a3c01107387a628a5316f105e285f142ec617470fa38346c2e36095b066d87f1c3a761e9904cc85a14194a0845062282044114a090906098251416a20cb7054895ac2b8530801043682d8c7cfe63c928009aa442c320a19043487ea42eda09ab0bd585f4c1a6617730eb5823ac12660a630b40824a43e82174104a18244c3c260a89246858f26100271c904365f7262f8a15fd376482c0c2e8e1f47068d85c6c11761d3b0eac832943d3171c9a1c8858641432091d059487ea4411d6ec98be282694780230e30eac59b26c3c21ffea364c300416f217790ad085ba295930af104a485cb2a593634905e258b263dfa3feaa164d47042ec57cc9867d9f544153609dd06639ff02a99309c10ad45932641220b02a264c21b416c61e730ab982dcc2fa60a330699823ac3b5617eb06318298cee930c4335a455d262f8a1fbd24e851d262f8a1f8505a185ae2d693164325a4c2b8c1786) (ReplayFast.packedGroup 6 0x25d32c748318c14324fd5848e9f6c2efab34f7062755f562abe0d053b6a51f562fa60a330f399af56155666c8a5eac21b42c320a192820834a4b5b17dd585e285f142ec676d50492857e43df279150b17822bc194a178d045185b14c0c20c13241c82d0c2f0e253304b15db562f8a2e1b3c8a87914194a1ea5294a920e4c5aa178d1fa458b5683ca6cd5047d8226cafc16cd5843692954103a6155056798d542f3e098d2e828da84fe3209c7068d828ec113271a50f59856cc2fa60a330b0582c2c13560c0b0bb69ee5410d21d9d22b458d56eaaa178d35e29dba4e0aa791105cf5d55610021fff06468ba3c646238f33b748b2cc19a2174115e3585562de217c50bb187b14138a09090609876f42f1a7fe12e829e114b60a0c4ea52ac5f1418da17630ff685674f9ca50550bc69ff84d78a70550567827142dfa0c13048187ef471557055bb7494692a0ab46e50bcf826346d4209c70ae38346c2e361e470b938249cdb297b958be285d8c2c320a190f1485ea4189e08af3ecac7a642d8a33ecb6cac200410da7e9505679c6943d6615b30be9828cc17a609ab060585db4bd2a6968bf4ad3664189d5e95b8d2856cc14660c0b0436856742e460afd064a89e3c11ba0a1d1a8454a562f0e1f8704238311c148e0d1b0b8d8226c15361e9b042d87d6c3db6153b0bdd85dec138e1e270eed832ec3e4e1d5b0f1d82eec2d367314b38ac22bc198a0acebd8ac31f4511e1e9936cc82262e62b36ab3a8a87f7413ba178d26029e56411326024ba8acb49c2f1a267334825145646522ca0bc8adf85412b61d5b068d8226c138e0847241c99f82fc2b59e5066e82774907217870fc38211c188e0d1b0b8d8226c1536085b0bbd8776c1976167b0b4387c9c3c760bbb058388644174267e50bcf826347382327b333c955e4afb21685061c858bcb6b20acf341297d62cfcb0a75063a85e347382327b333c99e642d0a08af061c858bcb6b26f7934129866466fa1f190f749e7962bfa1d58acf2c2f143ffe7e6504e495d9417427ee4a0f2c2ad4f9c97ee5a17282ad42f1a39c13c22899ccb9ca21a4a372c2f143ffe0c8d1c79933943c4a1fad04669469285cb5f653e72dff8467f55ce5b7e285a14dd894ce585e282d8c3ffe40e50fd685eb4199a3f4718f885f4c59e2154b10a850396178a0c251d7957d962f1a2672b7b2c7ffc136a7fc105cf55d962f1a17632eb285e1c1a36177b05638271c624a1d630ae18324cc2c95d659b508271c3b8e0d1b044d85c9c11f65964bcb2c30944e7159658be285d8cc2ca0c4f0622946e2c2cb17c53ca282592fccb0bc50be2826346ca22c2111948b284fe325d0504e38571c3b8e0d1b0b8d8226c2bb60a3b04dd829ec2e4e1fbb0b23823ecee4a162f041c857e443220ba130d282594cf4a15fd0627831b42ec63139140d8240acf4b0af10b7882f1416c60acf044c91894189e71a50f59960942fa61e8504c2879cc13d61df1057182124132609090f449c0e2e34b7ce928d2c76d4173d61a58be285a14174a0801060085bc42f8a0c6d0bb182e84189e6199042283114159e089923128242418265f59260089ce4195a0d2319b885d4c3fda1ffd1d3c820744f1e20250f14824a4133a09990b4082f04b8017725846185f1418da762505d2964948a4a6d250ff6857f412064899054e85ac42b716d258b7e92264539e16b104748ea928a4b17632f12946e2b24b0c6d0bb182264189e4e250ff685c8cc1b25e25843e8eddc12054e258bde8ef5aec4b17c504b282e14189d4625857885bc4178a0acf341282514168a159d0b91822bc6e36177905d4859c46c3609090be98342453715825ab9c82f12d04b0bc5056795b64b78950258f389af12c04b17c506529cd6486b20c4eb7e2c5f14138e1dc7068d8226c12b608fb143d56f16128a08aeb5e2c5f142ec615f53bbc93014f08a45450b4282e94194a4f8504879bb142f0e084713398346c11360ac704e38309c3ac6312506498570add8b0bc53ff08fd24be8a09c70ee38346c113609bb053d8341c150e1fc70b93823ecccf20c7533cc822bc2c5e5b590b6c9fd149802273923ac82344189e450530cc82b3afe8b40f905e257d16178a0c6d0eb18558ce88a08a30b91858bcb6b208af0ff682274120616d92ea282514ca895d45a60089ce48eb208d12282995162bfa0acea2a2dc514f28b17c50f528e70464f63f48b8a2c5f14ec8a327b04b285dec11f60d1b044d9f302ec8b1e452022899cc7e92744504e38571c1a36171b048d826ec3af60d07054387eec18ea49f8ba22c31b43ac615630fa18d902f08b085b0f2d8346c3d3617870fe385f1c6d41404585e293e14121e16d925c253e167d56091b0f8d85a6c1a36089b0f4d85d1c61e54b858af49a414ffc23f492e828313c18020c6d378282b3cdd0a1fed0b918558c138e0d1b048d828ec3af60d0705438226418ea62f8b742c30042de217c50bde8240c3cfa231120428790415420cf12c42820442b120cd1048487acc158a17d304578582c1616171922805621618da15990ecc822642d3a3341051d50216180209c10b6087662de0b16f10be282e643d8a09092d82831f45fd55b05860085bc41206231104ac85664943215891901574162a761d3b068d85c6c3f8e15c71b5051416100217a90f488b14ad20b17870fc38211c188e0a47068d85c6c11360a9b0f4d87d6c3db6153b04e382dec2d0e1d5b0f1d8309c160e169b18928558c18ea1723357c53016178a17c5066e824f43fba285904ee920e42f0e1f8704238311c148e0d1b0b8d8226c15361e9b042d87d6c3db6153b0bdd85dec2cf60b7b0b4387c9c3ab61e3b061382eec160e169b1ce0831d42db264f906529abe493f30c010b7885f14edf21e4105509516419e21ec515405dbe618021ec104e0833c415720c71061c5abe6189e0c013e7c82264c5f35459250c87902f9f30c010b7885f143d8a2f87242c82422c9f30bc5193d85a14ccf267992dac822bc2c5e6f79207cc2514159e619906275bde69802273928205dde6178a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0b4282894ed3a4e9d0bcf966743e1a799dba4c8557ab33b6e9d20ce96c7417423eab3e4e9f472833b0ba11f559f274de396e9dbbec8557a9d3b4a9d0fff5da7615e20bc50fff856143e12529d0bcf92a76111a4f850aaf54a7617420cd117b397272f93b2dc1061357276178a0b630bb187accb63a17d30f42827ac2c5e0c4f057187ca41962099306098faac10fa32a6b78ec5d8cc1da7ce906098e2f4189e087d16b356c763ffe1eb30ed985f4c3c6638fb0b5582eb2fa3b0bc50be282d8c2ec61fff0fb18284c19a60c1326b6831542d9a481d0b4285614130a162f0627828143e52421d20b68557c111a179f1e33832c47d562ced2db487ff4654d421d857887ffc3f5a08ab0b5585f4c3c661e730ed9877c465f2169104685207615e217c50fff91bb43de21e710f029dfb4f6214fed8f088af12efdb17c5043687ffc82da155f0f86822342f3e27710b0887acc13661db30be9820cc3c660b2b04d587dcc103616ab05448edc4175a17d10bb685cb42b3a31a5062782b3c717a0b850f948991c614d46eda67685f143ffe1e710f0292db4161a416d0aaf87c34111a60ed0bcf533b615e21fff0f59876ccb04a17d30f19879cc2d561df10aa482eb2c1db17c5066882344f9d20811054887bf4159e38bd062782714170a307b1a5b52db615e21fff3ab687eb4b4c208ab0be9879cc81b14d6dbf3682e7aeadb0af10fff87acc3b6658250be9878cc3ce616ab0ef8855242f59416d8586938d2fcdb1efd0627831f47d563e671676559b62f8a15e92d369e9b62bb20c4ead36c2004178a17c5043687ffc3ce25b2d04698334c15a60c250f128b1c42abe4c012c1289ce413d615eb0bf5834142fa608330699832cc13e6098b0bc582dcccd5a1e29295682e7c19a208d1040885d04189e16810488831f4a11a1e91049097c841a122d5305678d86c5fc615fd0eda94744173a17472138876642cf20d1b0622956c4115d66ad8436858641032210f060e9f2b4173e52ad866889dc414223832be56c200415e217c5284685a0419a208d1060882d04189e1df1045c831f42b221db50b17990c4159e7cc90f8182e1473821f4704b28a7247bed5b2d85e287ffccc6a0b0d271a8557c3e1a088d0bcf9d5343fe6080b06058282c2fa608330519878cc17a61e730645826ac13d617b30ac58312c1a56081b0ad982d2c155616eb2b3097334bf9a77d53a168310c130a1fa3059c8f7643b724c00ba16c2bc4178a0b630fff82b8cff9a0bad3028857343fb21e850b84874e2ff9b630d1c7d57f3615e20bc505b187ffc18aa7bcd191997d32f79b0af105e2821b416c61fff051c9a734175a6c8d0ef898c343d0a0ae31db88310c2eda1fa306118f762d39b0af105e2821b416c61fff0f5687b342d9a1df1057187d14959a74a10bb697aa4461e157d1c5652b363c6234a50b2187e8c3e721fc30fec5733615e20bc505b187ffcae9a6f4d069497d343d9a16cd0ef882b8cbd521f450fd1854e411495f4dbba687ffade9b1fff2e3a9dd3676f60bacaba6c2004173e634d2a3a85a04efaa0a39046887a446325634d857887ffc175a6c8d0ef898c34a5b1754d840082bc4178a0b630fff9d434fb1a566112e9828643c520ba93c5a9be342d020bd30fe9830cc2fa60833051987acc13e6154b0455831ac3fd61e4b0ab9877ac175a6c8d0ef898c3415c6158538269df541a520c4323865c13610da3b710bb685ca414d20869125f5be362f8a086d0636859a418d21fa90bb6822bc159e081d06948201418e20cc523fa5f63615e20bc505b187ffc135615ab0ed585eac2fa608330519834cc3d66154b0455831ac3fd617330565855cc3bd6093305d69b2343be2630d0571856144ee217ff3a46858642dba17a329865b23615e2094904685d2361002688d0b40824a441ee35b706275a236a11a0a19056e98232a11b2ca504005823615e21fff050c85b742f46470d0ef8834b43c2a5790a386c2f1416c617ff318682b8c2b0a530d8ade85c4ac61b0af105e282d8c10a608a50f8483342ea1b0801057882f1416c61fff0fa687ab4ba6a69f50500997d4c81a0a192b3085e8c13561dab05d585f4c14661e3304f98262c2a961deb0f458a2cc2e120c8904e68229415c61d450fec9cc42c81b17c50436831b417520c690fd4859a417d208af05678201418e20cc53afa85db4103a0d2923fac313c2c5e34f705c28315464f61fed0b7e85a8c4a8e0d1b0ba38bfac120575f584d585f4cbe4165f592e9826ac2fa61eb319525a7d610020c01057885bc4178a17c5063682d8c2ec61fff383a826ac2b561dab0bd585f4c10660a33069982ccc3d66084b0aa58232c125617f30b0d877ac1266168104a0951d410321619101282ea42dba0ba3393a87b342d9a5c750ef882b8c147208492e288264c114a0c53060985a143cfa0c4f043e8240c2e8e1f4704638346c2e36089b048d8256c147608bb0bc38276c3a760927052d87904738209090f49821c42e620cc3067887fb43b520aa523105c9d615e20bc505b18279498a24650ae3ac2bc4178a0b63191987ffaa8eb0af105e282d8c3ffe092906278c8cc69ed7075840085f1410da566112e9828643c520ba93c5a85a0417a61fd3061985f4c10660a3304258552c3ad608eb0bf9877ac8b6a176d3f5a829a4100a08aea2dac21b416c61fff0536834a4189e34f70f6685b34be217eb58be2821b416c617630bb6829a410d20a5d045782b3c3f460c71066285e0c3c2609430571828e413263b6d06278304c1a360c451d835e2d62f8a086d063682ca41252176d0b17883dc189e159d0534821a419620b85045782b3c198a327b0ff685ef42d8624570adc8e7046f2217baae9ac20043ce615730be9828cc13961d6b0475830cc3b56566112e98313cbe4216810ba0824a44f2a34f6a71ac5f1413460d052812598d62f8a42350f39855cc2fa60a330ff9823ac3b567034a11ac7ffcc86a17d30f59822ac7ca174358bda9dda46d5564358be2826acd7aa0a33060582bace06b57d5281ac21b4acc2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b0bc38ba228f470c010b7885c54874609d10ae89aa8c4d020cf0a1d1c31b475ee25f1048d82c6c2d360d1b0b8d87a6c3df617470f938291c2f2a2f090bf28d6043c057ea3860085bc4b78609d10ae89e11419e166a3bbb492d8481c25aa392f89aa8e488a2524a551c30042de217c50f328f0043f8e0d1b042d8ebdce94709d10ae8833c2c9470bc50fff9bc8c3ea60ad30be29fc8c2bb21f4f04cb96f0afe47544105c69d082de476fbd26de9b20cb3860a330be29448cb2467923319194044a647776912f858c8e2f8a7023066882044ca466d830f698574c8d8565238be2859949c457923a12182f12b2471dd7051b85a5cf1860936a891c5f143ba65bc30eeb828dce9064e238aec8265cb7860bf73c6187d3af4470c6d0bb182f94109a3af712f88246c2d360d1b0f4d87bec100e1747052385e54b67a1f15060987fb4177a248eb811d35f4df8678c3058782f94109a2612b7e1c7f7c17ca084d0b8a8943c2f2a3f79048d56f0ef9c20a4d1d7b897c41236169b135888c441a361e9b0ba382b1c138e0a473c108780af3871f150b9a5670e2ae66bd4b4e1ddb0c2b660a332f619930c117e78c30f8757b0e2bd2236d2761ddda4736176c386688204415c246c38bb194b0c89860bc5045f9b10c3e1d52c39e7b85bc42ec608073261855342e9a1edf05f285b52c98717632261cebdc182578c385e282fe4a06968c38eda831b4ee861ded05f68345c2c6e095f11e188c9c2e9d77438600831b4e28608290514855dc3dee17b736a1935f414ee1e8d05f285c54f4856d43866882044b2861736aaa1c5f143c0a0b18a2a1c5f6cb57a083aaca1c31f413323bc711935c50e18020c6d262187d9411ca0d1f0f4f85fbc94864d7d050f87a34f48717952d21c7becb57a15faa521c33441022380f063e8213a8487168f0fdf82fe4718d6c4385fc9300a98876d83042f923a4ff8246bd0ba38331c1a360a9b0fe3833ec3ece1d571ce09ddf43cbe0bc50487969b415f20bf90afc87be42abe162f04579e2c415fa1f23289882d0cce216d838b789d20c83061e09048b92d84fac27fc1235e85d1c1a3617870fe39920a830716f10bb19720c2a9a174d059f9ca0c15c21f0f3dbe856cc1466503521415ca0e178a428305fc88db2850708bf31be897c2b9077d6112f85b20e11d647d505755d20e146e4d02aa41c7a3448896483860085bc44be21de105f087f84b6061717278185b9c15c20ba739819300a9e070c6d042682f942f2a20230f8a89902b60717c50682829349981730385e282be417f215f90b8b8219c149a4240a681c30042de209d105e882824ff8246bd0ba387d1c1a36171b0bc387f1c3e0e1fff057085a5ce8064203042682f94e0220af50f7a824dc3e9a17831b3c963a2840717c5046b95044126e4c03ab308d7fae8070bc5057c82fe42bf209370ecb82934cd814803840082bc42de255fd297e828242eae6d3d0468833445ef227710548828442b2e16810afe8cde42d2217470ef88346cc37a0bfb0b03828b4c82155fd84008300415e216f105f087f8419ce6d3d0468833445ef22771050887e9c2d0215fd19bc85a442e8e1df1068d986f42c0e0a2d0f9a54bf6f9fa0b5f27be50bf6fce24bd4be7ec200415e26d3d0468833445ef227710548828442d0216910ef8986f4145a4f7d0f67857f466f217151cf853df647a225f0bbbec317c17de086f042f965f2f6fb0cd104089cdf496fb0c7d0f275cdf63e0636f904ea58df612367151068d82bf42e8e1702a6bec7ffc3d661db30be9878cc2d5631c6acbeccb9c3cbe417d05db945f6176a7e491cd8505f615c20801057887ffc88fa6d3d13b88bde411a20cd1062782b3c142215fd0b4085a443be21e730be9822ac3f5a339104c98e69ce779447dac3e918f480f9587d866882044a0fa7dbd05cf541f6149e1db5203edf9247d557fbd8ac5820cc19d56fbd84d5876ac2fa60a330455855cccd917bbdb5de96ef666ce7648b5dec76d4db794bbd904885c0ae77b17630481821f47ecd43bd8eda9a222fb7b1db5063e9a222db7b77691f55536f63fe647d50605556f63ffe1fad0bd683334159a5eb0b4dec30cc44027110b8dec2874167151bdaa6483002c37b1fff0f3982dcc2fa60d33045585fac58e217acb35ec254c12c946bd84e38771cb57b0d1b044d87f1c118e42c8a95ec5d8c150e1fc719928304ab97b1ff33a5e8302a997b483919fd5d2f62fa60a330f39827ac155653e0ac5ec590c18865ea8a45ec24b418a570bd85e9830cc2fa60a330455855cc3bd653e0a79ec5f14148a3d08ab9ec29442ca24368a39ec5b0c1586167cad9ec77343f7a24fca59ec5f142ec60ca53eca58cf667da1e98a19ec76ec3cf6336cae9ec3134e9316d3d8f59876cc2fa61e330f39827acb9d1793d85db8317c173e0acf231e8bde2a27b72110fff584f617a60c330be9828cc115615730ef5988f2ac7b09c50afe8afb28c7b1eb30ed985f4c3c661e7304f585aacc47b1db529f082e7af87b17c50bb183294108a0c4521b48304c115a1efd2fce560f63ffe0bb705f78cb9c9d3a179f3cce8268c3e1a1fff05d0823847d561e6105b08246c16361f1b0b4d8346c2e36089b0f4d82e6c10b61f5b0a9d85dec2e8e1f270ead878ec184e0a471ce09fd74c1ba0c5520ae87d342d9a1ecd0f569e17415e20bc505b185d8c2d0a1fc520ce87acc2fa61e7304f5877c415c6084904c990da4182617310fc4833c419221eb12f129dac42b2238bcb06ec2e7c3b6a6220bfaec2f142f8a1763056c8313c159e735d05cf831f44f7a0903062288c92e6bb0c5505e282e847d561e61048d82c6c3e360ad9068d85c6c11360acf0ba387c9c184e1dd50afe8ac2c1205415da1ce829d43ffe0ba11f5593e1412360b1b0f8d85a6c2abe0d1b0b8d8226c3d361f0d0a9d85dec2e8e1f270ead878ec184e0a471ce09e176189e17c50bb19be74194a0c45060987bf43e5a5f9d99b88b3b2df3b0bc50be285d8c12ca6f1d0f229609413f21df90457858bc2d8a5e25060950e76178a) (ReplayFast.packedGroup 6 0x171b045882b6cc4920ac8a665c2a8ca9a262c9068d87c9c114e177b0b8d8226c2b761e7b11545832e178a176304ad8556c3ab6175b068d85c6c11361e9b0bbd85d1c1976167b0edd8589c18261efd36a5913cc159d6d4b8fff82e648a961f0d32a5c26d47179454bbc298a01c19325113054885d62e29717c50fff826d4406a1611040882844189e4a4b04ad85d6c1a361e9b0bbd8589c5c0d4a4b8fff879c4af163c010fe38209c184e0a27068d85c6c11360a9b042d854ec19761f1b049d9ba2c173215fd22858300cd6261f0d1e86828e47179578b8be2825942ef61f7b047d833ec1a36171b044d82a6c12360a3b045d82fec2c0e1fc70e9d8296c198e08552b369ba2c2bfa618b05019142ac3170c6d05818be1c2aba30c4b745c2b3c11322f790b4c878a47419468b8be2831543b6a6e0b0fa9826942f4a0c650f328774c7802155f0fe38209c184e1627068d85c6c11361e9b042d854ec2e8e0adb065d87c6c2eb60c4f060085bc418fa5b0b066e8bf8cc2155b0ba2a985e7c92160acf0afe9142ac617439134e850c2e18da1651045687d64159253490eae859c43dd1450b8600856345b5640850f205242e180216f105cc9842e81e217110588977cc12116e0b860085bc4178a17c5063687ffcb2a609a30569954cce1e616850ad282e94189e0c7d05c282114188a66b10b17937cc3f8e082706138289c2c4e0d1b0b8d8226c15361e9b0a9d85d1c15b61f1b049d85d6cdf020b030484857f449ee08990f8e8266416225df38f2098924a6914df38b7882d8c2ec617ff0fff8304c500e09930f7e85d1c1a36095b04dd829ec2c0e1727048482ab42ea668f30567993ccacc216dd04d5876ac91a217d30519831ac3fd61deb0ade82b8c139a3652b279c2f1489e75f5904a288aa4115d68f38b289d7c4f6a170f3862785f1418fa7b53233983374aea645530bcf9d34c2e8e1f4706638346c2e360a9b048d8336c147608bb0bc385c9c3a760c07067d8a1ec180216f10be2831b410ca4b330afe98dc43eb21d5d1f8387c743b321711058882424a6921e40a339c30042de217c506369dda4ff8217470fa38331c1a36171b054d8336c2bb60a3b045d85e1c3f8e1727046d8276c3a760c07067d959b4ea660865259982e642bfa63710fac82ea48966566122a9828642f3e77d50ff98282c5eee17d30f19879cc13d616eb20d9824242e220bcd1373893f43b3217c10f4e876a283670c01057882f1418da17630424877c43d0a4c013e598304cf6a20aad0ad0879e42ea61f5d0f745f2ce16c60a130ee682b8cea260b930bc187e8a89670c010b78826ac2b5617d3041987acc3fe616b3040c878a43b3208110b8882c4416a209090f208212418421f90a599c30042de208990acc85c44162209090f2083144a6917533943d85f12aa670af10b7882f142f8a1e45065282a943d4a0c4f063e9ed4cc7a67fc10ba387d1c1a36171b051d87f1c11b609db0e9d85bec180e09273019822642b321711048482124eca61ff3260085f4c3ce609ab0ef8959843d0a455318eb580ce2f8a0c6d0bb1857f4138a4271060985c44c02265491dfb87a4c3b321e9d050a82b0c3b5163d38be285d8c19ba45530bcf95d4ce9a617470fa38346c2e360a3b046d8276c3a760c07049396b4c113215fd04e2909c41826171113739804411ea4f3cad69c5bc42f8a0c6d0bb1856646a721711058887c7412122c570ed45d34e18da0b031403857f43cba1dcd1f8387c7419861e930f1382c9c1a360a9b051d85cec11323538aba9c31b43f8e735305135ed4e18da095b05ad923a4e6a70d1b054d854ec2e8e093b0581857f43cba08991f8387c746a7145538fff822346bfd59538aaf8313c910276d528a9c7f1c184e0d1b044d85d1c108e483937c05d94e2f8a0ac50f62822bc159e08990bd48b4246a717253840882662a4a7086d0b0c828641a5243b0ae29c2f1415b20c4f2a4c82b3aa8a717d3064587f6288a7165104845e14e156a0bb50bf79414a90a71fb70fda82edaa0a71db52349918f4c27a0bb70bdb82e7cee265de11003972f4b5260cdd0501889742c320a190f1482ea4bd26155f241c85e1c3f0e08470668823441a36171b044d8204415220c4f0a9d832ec3c764410af49c21b414c64fd506315da4e10da16e5060e855d28d2717c504ec9e4f2b52708010436831b4176e777d066882344f27a090f05088313cacda15fd0b4087f1c184e32a506908346c11360a190ba38211c143a09030bb685ef465e177138be2859943ba616030aaf82e7cd6275de1385e8801cb97a0bb72ce19ddf4146678c304875344e2b1a179eba89c7ef44bba1e02b289c2e342e2a43a2bc89c2f94b22722bd3489c7a3477e149139e0097dc49a5151138fff826d4da7a08d0bf09c790c3b095e13843682d8c17a60c33049985f4c14660d330475877ac2f56566105318318c1486084325a45704e1486176cb609ddba42b1d4c1385688775c146e17573b748565af0271fff0f5a82e4483c208d0b809c2f942e2a7fa30bca5004e2f8a7fe38aec87d3abfc7099b2a318766a9fc717c53e7182be43f4a0c652af19220493c6776912f882f143ffe1dd7049b82b4cdf7a4dbd36419c50aabc717c505868341493c64b613bb496a8a93c716f10be285d8c2a9a174d051f82cfc3e1e08bf3dbe87acc2b6617d30519820142c0a09ab0605832bc3c5e566125ea5f38e2de217c50bb187ffcf0c6154d0ea682d342e9a1ed7051f82cfc101209e30af187c3ca6c61f530b328774c117e6b630586822343dbe171527315ad8edf7a4dbd36419a70aa6c70bc50fff9c58cf2c608bf05699358edf7a4dbd2ab1db20cb386456385199e30af2c717c504d190a0c92c715d90f275c58e161a1fff0b8a9298c117e088d0f6f9398e17ca179504fd85c6c180e1f070b639a98e52a60ad4a531c5f144be20961058d9d5042e3609d90fcd8781c529174639e7b87beaa8c70d1b054d85e1c517178638be29928c161a4aa33351829942d4a7ea323d15fe8e3df609fb0afd8346c2e36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d7b0fd692b24119a09930429859e4171a73fb0be29efec126e099726098235c3ba60d050aec857f499757bfb8be298684f9f615d924015cfee2f8a0c6d0bb1822f42b7e1dd306829cfa29bf717c5058687754edf671fb05eb8553c2bb223c31efd5c7ee2f8a72fb049b8265c3ba60d050aec93bee99326f80bb7dc7ffc3e1a088d101a828442c2228b32b3097deae5f717c530d09d3ec85f715d929915f3ee3ffe08cd0fa79e3ec2c9d74fb923987d3aa9f717c50bb1831c4eef578fb8be28774cef0168fb84368302c15d61619050c87e8c1a527db0afbdce2b4f9d224d929295ddee45520cf1060983114ae357b7b866e820f43c7a0b8d39bdc31b42ec66e7b04c18560c3b061637043f9154c8af617deb2bdc5c541219457b92f8876542b2a091b058d8346c2e3617070b4387bd43ae2090cb73dc30042de21763363d8274417a20bd7049b8ac048aa61787046b8346c2e0e0ac70eca8f7b2d8f717c5063685d8ce0021f3d045e82af4cf760bb512f885d8412360d1b0f6d854ec2e8e1da9058185e943d32154eb3ddc8f642f8947bb863e85c64768e1e7d0afe91f842f9d53bb8aec8593ac7770bb5299150eee2d4a1fa523d1576ee10020af104f5877ac2fd617d30519834cc3d660c3305b9823444ee20cd13255877c2fd770bcd0b8885752dd770c7d14a28a23aed7721a70f8155aeeb4866912b35dc7754d23546bb8bb1822ec3f8e7458b55dc200415e21fff1dbd877c4175a16911f6c822aad9777ce90ac7532ee2ec62c2116938240c5942087d10b38271ad1771643059c522ee3ffe09b5385e542ee134e517cb05dc21b416c617c3041182b8c3f06176cbb9dc21b4ee920b62b39dc8af42f29473b92428ac02f677553b05e256cee18da17dd0b1e87fb2e6770b630fff87eb4712217acbe9dc20f42c060803060185774511d553b8b6c9566aca770bc5060785b64bdc1593b8be982fcad27716f105e285ffc3ffe43db12f88246c3e360c9b068d8226c15360ba105708216c3eb61edb0bdd8756c184e0bbb067898f6c3f620c710fa98f004a4e20909061c85abc3b7e0c170beb823dc11de089f0f1f832fc2f7e0a8f055c85ae413f209c90b6c85b0ca37a26e70faf826d4ab364cdab1edd876cc5b543db844a897c418da091b0b4d8346c3d361e95042d85c1c148e0cf10ff687fd42d861ef4b0edd836c15c225f104b085d84123621cf1a688346cfac25b690f7d8751c8e7a17950ff295002c5b717ff055f9836cacb55cdb85618773413e94cdb8400880d42c220a111aba85a047a1a28b31e369670cb97a4562b06dc5f1418da176312f88258415c20b9504ca8246c16361f1b064d85a6c1a36171b044d82a6c3d36085b0bdd85dec3bb609470ead8309c17760a4706788ee4c18e20c390b5c82b0c2d860c130ff6827143aa609531ca45596e2de217c5063685d8c4be20961067082b8412360b1b0f8d8326c2d360d1b0b8d8226c15361e9b042d87d6c3db617bb0bbd87e6c3c0e1d5b0ffd8309c17760a4706788ee4c3f620c710484830e4157216b9056185b0c18261fed28de827143aa608951373879447609559bbccd89a9469aa70bcbccdcd35443e5599b8b78831b44be2176105708246c3e360c9b068d8226c1536085b0fad87b6c2f761efb0ead82eec19e217950fd8831c412120c3913738c23c15714c9b92f88258469a27768b24dc300413b61d3b2c4dc56643d321dc10ed45c26e121a08f93c748261a8137099b278d97f8abe37085b3c2293c6e1a361787241c55c6e180216f10be285cc4116209090562825942ef60d1b048d8edb42d421e40b68dc256c3ab6175b068d8226c3d36174704238af3ad2370bc50be285fbc3aae095f042f91a2c173e47eb0f3282e94b436155f3c5583094ab555a1b85e287ffc15a61e711ce08256c16b6175b068d82a6c3d3609b50a9d824ec2c4e566d066e9154c406a0811050885844189e28b3374582e64afd65cbd2ab155fae3ffe1f0d1a6651fae2f8a1fff2cd587914154a09a52ad59e2ac2abe1e712bb5826d49dd67ce93b7487acc2b66088d0f8685f4c1466203504d58302c142216112b309494c7a194eeb8be287ffc159e0cc504579d3ac19ba566d358987f1c184e088d0f868346c1136099b0f8d8c12ae9d71fff22a9880d414221611287592f5485fa1f0d3355543ae10021fff1aba85a0418d20a193f3887c347a19576b8bda8d0bce86a62513108833748aa6179f2735858bc19626e6b3ab582b3cc7560c4ebab5da5acf2d608af268995c42f2d717a93f3882862d2d70b0d067887ac418e208af0bd4828645c1e1ff2b735ccf3c10b54e6b840082f142f8a0c6d0bb18313cdb561e8504c298eac159e6fab045785b141826087d0581879f43cba1fed040e9feac2fa61ff30b0c82864a4a609290fd48c33aff5738fb2f548bc3adf574bd50ff98302c2fa60a330f398582c16160b8b04f582d2ca7571719211558eae2f8a17630afe8271490e16dab8be29bde4beb26714aad5c2f143ffe08d3066993aaab3570bc50be287ffcf656155f0ee99e2ac11a60cd3061293aae3c4a58251a8d94ab2cd570801057882f143fe60c0b336c85f4c14664c0105e9879cc2b661e850ef88334411a264ab8b48828442d0178ab84008d46c82da70bd369e9e14cb97a0cd104688313c142251530b40959b41a420cdd050c5ecae178a1fff05699d4acacc209ab0be987acc136a27710668828445165752ba2a985e7c885617c50fff879c42c0a08050b17822bc97aa42fd0ff98302c3e1a17d30519879cc2c160b0b05c5827ac169617192115988aaa45764c904ad588aeca961ffea115c2bc4178a0945138085ea4114a1e85129389eb2885717c538a585a142f4a0c4f0be282e14108a0c450b1782bc42de21fff0f389832c12120849376582b3c2ca27dcb2264877c4136a1611101a5f72e18020b0d0fd8822b4f6a20ac9068d82b6c2db6085b0b8d82a6c19e20b1b0b1d8209c2d76337d17c85bb2e178a17632fac82514115e17b13b7482c34115a4ccb06098209c4f76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52372b3092522a46f086d0ed59704cb1d17c3785a89300c640e1eb2a61bc2fe4c86e0bc4aa1bdc95c162d64378b6c87d443d6615b30ed985f4c14661e3304d5827ac15d658e90b5595984efaf733b063155f5e13466ed73deb51f5e15c21d36bdebc3004178a0c6d0fff82724e4ae16410414828a42b4e1d810b7685edc2bea7f573b6b5175e15e226a5043087f4c18660833051985cac2ae61ecb0ef58f692ddaf4f57276bc2ed42f6d76d78be285cdcf9ae0c7d2c4b9daec3e8e0b85062285c6cfdce16c70ae15f35e2ec6171519629651c2c2a0afb0b7d8346c2e361fc70fa38571c18261f030f898758a81af09c9392b5fd5e14ea098d3bab93d5e43227256bbabc2f143ffe0bc90f5387c5c3d6e1db704bb85ddc3dee09c923c385f14584248a90b9b85edcb12e08770fff879c4174209b528ab9f19c808d51578ad99de5cda7941578bb18304c8d7609fd25de5395e17ca15b534895595e13760a7b232bc20e43ef17a578bff8597c48e62cdd3bc35c95e180217c506368774ca32e1f65047285ebc1a3e1f1f04cf9c65c8f2e0bb50bf75a15eee2e0bc4a42bc5bc42e621d710484822b42c197f97843685ffc3b3a1f7ca7cbc29a42ed977978b46828cc3c5567979fa987ffa8f2f17c539cb834142fde0a4d2ca35ce5e3c7a17eea9cbc5f142ec6163b04138226418260c45324d5d65e67421ff2aacbc7b6c2a76177b0ba3876a4db320b02a4cbc7e742ef971978aec8213aa32f0c6d0bb19ea5c3e7a08bd040b82f5ccd2e1e3d052f59a5e2f8a23d915e15ea5e2f8a6a170f1e9325c3bce1ed70b9f83414149a17c524b190c5a992f0c6d0bb199c5c13060d170b1b9225ab12f17c50aec88c9a912f0a4d36808ed2aa12f09b505ab5825e3ffe09b52edd9444cda7a2c712b8b5dc5e164a6e16ab8bdbd1c19a167178ec69f45c12ce0c570be2834142f1e17c50aec90c5e176a6f86be8bc5f14aa2e15d90bd38265c48e55517a4409245c176a56c13ff09be042f4d491792398265c176a4efab08bc346c2e36174704138cfeadc2f0bc50fff8234c19a60c250f1285c94b04a52acb50bc30042de217c50bb19849cacce0b0d30138555cc3ce09d10ae882f4418120a090b1b856043f020bf1046b83414be366f67067882544174a409b0b70824f48a2a2fd92ec08271c2b8e0d1b0b8d82a1c2df61f0704939679cfb320c131ed08240c11aa0cd5057a5679e18da22f1060a89684193a0902b0f3d22048dcd41e7a45e87ffafdcf17630ba38231c1a36089b0fe38771c703546e784378257cd5cd5ae786388881ad5cf085f3fb390b9c121e093d27c250b9e180216f10f708778417c217e104d38799c3ace15e70ff38245c2f021ff10b739f8e417424a78bfb3c57a43ece5b66b7b3c7f1c184e0d1b044d8271c108e4839179056d9e3cbe0bc50fff82fbc2f3e0bb7062f87ebc3f3e17670b6c82e849c6a0c4f055a826d43d6a552735f482e7cd23639c104ee831f42bf21ef90b17932c4115d5667b63385f1410de3ab104af8755c3ece085f0bcf8243c120a5d3cbe33c2f1415b27ce8b633c57a418be1faf042f82edca14e086f0eab82fbc12be1f670bcf87e7c2ece15570f2f9809c17420bc50be285b641a0a0bc50be29ba9c2bf21ef90b17822bc189a0c4f05c29dc449072178704238311c64f60d1b044d82a6c3d4a085b0bdd85dec138e1d5b05dd9c29add4f691b3c0990784159e0cd104688c14c3b22099115fc94a642fa61ff3040083134a94e17410b0c83374c3b154a7840082bc4178a168121888af1c3e127964b853d411c2f8950a7855a821bc3ece1d570bb38555c17de095f0bcf87e7c3cbe602705e287ffc136a16d90f5a82e7caa4e39c10be283414e02209dd32135549e12b61d5b0bad8346c11361e9b0ba38211c2c4e4cbcb093c257c804e093d241c8211c11360c270fd78797c10be15570bb38317c121e17c505f7821bc3aae1f6705db87e7c1a0a0ba13d369f752c84f0ba105e29a46c2bf21ef90b179691c115d5027939c89a92c04f7a6d0be25009e2f8a7a6d37e357f1e47320bc4b7e3c5e348f8d4fc78be285d8cac7a0964b3e3ccd248ee147c78fcf9f71c156a17c504378217c1a0a56c13ff09bd92fb8f1e5f0aab92204f38e1d57042f87d9c10de4f84bce3c2e84938d59c7861993784d37949c7ab6382fbc10de1d570fb38217c176e0c5f0fd785d9c82d956c7842f98d1c18be086f0bb3994ec10020bc5048787d9c176e16d92c63830943c4a0b25163889ce4b04a7b47348d5631ed37a4d7d26de9bef4d90608d106689bd1cd1860b9eb7a3c7ffc119a2771050887eb4fd626ababda3c23442fd60991069985a0416e65be0b1a3c200410da1d6505b28759c3cae0baf18485551e2ffe285904c7854f42f7d59478bb185e543df615fb0efd8346c11360a9b0fe38231c178e6a40bb23c2b84521d56478be28259416f22ead0bbd5691e86624cb0b523c5f1414ca6d1b1ce05491e12c234d132895091e2f8a1e6514178e702d88f17c50bff833dc3ba61df6b223c2bc416c61fff289e917842f5a08533f885411ee6b20ca51dc95011e66f21f36bfc3c5ec43af15f878fda9f582df0f754112f853e1e2b621d48bbc3c31b417ba0a3d0ff651e1e3c7a17b6bdc3c56d43ebd5b879d7b949c2d70f0951218382e34850e66870be29661c2eae093727f18774c1a0a317b33519e61e2bb20996acc3d8684e30e2473056f5c61ec30e317b27f15861e2f8a76870fa785764b6d222bd2d515da1e2f8a0d052de159a1e2f8a0c6d0bb187cf4117a0bd70adf8774c47861e02a143c5f1418da176304d19358cd10e1f3d05eb85d7c2a9e15d915095a21e2f8a1fff04469fc1c2eae42fb05275fc1e2f8a570704cb9aa8c2bb222bcab83c5f14c3424e6127f182f4c2fa61eb30b278334410227a22a183c200415e2086d05b187ffc18aa4dfb369e936f46376317b36419670ca22621f3066889dc414660a110fc59e30c2d02230d0b488348412420d290ef8828644f1e1e7304b9986f4173a17d30419822ac2e56) (ReplayFast.packedGroup 6 0x17730ff98232c139608ab0635823ac3fd61f6b053187c343c460a5d388f82862ad3f731f0be982f4c2c160b0b064585dac3fb2429f344f9127a853f086d0fff85db43c460d290f869527e16727fbd05315127e10da0a5d0fce95c7ad13f080104368f7641a5209290b8c85db42d020a5d0fce87a4418b1571f84009494c183209290b8c85a0414425fd0b98fc7ffc3d6617730ff98262c119609cb0455831ac11d61feb29298298c3e1a661f3e7b9c47e15e21fff0ab98242c3e161ecb0f95877c4139a621f3bc85987e10da176d0f11834a43ed60b39041982a2c3fb1621f843685ffc14da0a5d0fce83064125217190ade831643aa23044ac0fc300415e216f10be2831b416c617ff0fff820a4145216290ad38325c3eee0cf704fb832dcef6e0b0d3fdb8223414ee08050638875e414f6167b068d85c6c10b6153b0abd85dec2ab608271ce08f00419e2096505d085f442e6209090424933bc146615730479877ac18361df105718284c139a77910b2282a242d7a7252a677c76acd1f574ef85e282d8cb15e67af06218590c96de1e450ebc879ec11360abb05d09e7943e6e17450571827ac3bd617d3051987fcc3b565252a5b7c2f148ade09eb0ef585f4c14661ff30aa5830cc114a15391352858628adf0b630571945bc3e6e15fd39575c5be2d0a08a4a8b7c2f1410da5a6f04528552c2fa6160b0585826ac2eda08690abe915a2b4df0bc5043687a142a72746f060c87fcc2fa609ab3fd5855f42ed9746f8578821b43ffe08690fd485db42b561dab0419828cc3f660af30b0d855cc17621df105968b7fc18a567af857882f1416c66d770fd1828cc11d60ceb0b75855cc3e160b4b0ef58786c2fa608330f1982f4c191609ab0bd98562c14161fd92e5782294130a1e850571877c471f60c530f3e9cabc3e6e52533af48eab43c6172af8be2833143af21d591cd2879eab95f0bc50f2287f143af21739053d859ec2fa22dbaac57c5f1419ba5661056e85e8c135615ab0ed585f4c10660a330aa587fac3f660af30b85825ac2c3615730485877ac2e6e1719289787cdc198a1d79053d859ec1a36171b0ba38209c78024157043e87c0aa25f0bc505b187ffcc45e1e450fe285d143af248d10571829ec139a7791068d85af42e8e4d290f81588be15e20bc505b187ffc114a09850f4282b8c3be20b2d062982df42b22482f840092da43a920b2105d8500beb49e68cf066e959842f4609ab0ad5876ac2fa6083305198552c3fd6170b0bc58586c2ae6090b0ef59e93c15e20bc505b187ffc8d9e0ae3050982614aec21e450aa291aec3be20d1b04e69de442e8e16bd0f81934a42e6d46cf857882f142ec61fff04c987514114a17370b4287a143be20b2d0629879f4dd9217033b5d85d1c10fa2166b467c2f1410da0b6323278310c2c866b4f0ff985f4c135609eb0bb682b8c14d21d45272793002d69f4bd53aa79cd3e10da09eb0ef585f4c1466154b0619876acaaed754f85e2821b416c60ae30ea29f93c2fa6154b04529393c14d261a90bb65f93e10da0b8b04d5995da9c9f16390a9c821e4cca20c18a327d643c3f457a4fa9d587cdab49f0af105e282d8c3ffe0ba30fe18308c3b467d8f05718284c130a438f0519855cc16960c1b045297f1c3c8a15450f9b9b3dc8d761df1068d83424139a779105cd854ec2af616bd0b228266419c208910fda9f722871f78f704365f63eb51e1deaaec7c5f14138a6c00a6c7c2f142f8a0c650552856942c0a0805045b832dc2db20b63340782ed48d1e0ba30fe18308c3b466cf7317b9fbda8d1f760f394796a3e14660c33135296fdae51f0af105e282d8c2ffe1fff0ab98242c3e160b4b0ab5877ac3c360ae30ea2822943d0a17190ef882cb418a67e0f2c8787e8c2c861639318789a9497aa6fab0ff987df42fa60a6905c5821e2c61f086d05e987f4c126617d30419834cc3fe6178b0bd58ac142ed9590f847585bac2fa61e3305e98282c4d4a5040bf07d5984ff2e15ab215b908aaec1f0af105e287ffc14260c4304c29b5dc1466157305a58306c114a5fc70aa287cdc3be246bb0afe82734ef220d1b0b5e9a0c2d01f0af105e287ffc8dee7ef7233b96fdc1466157305a58306ce7ee0a13062182614aeed5bf78605876acacc25040b9fbc2f1416c617630ef58786c15c609930ea29079c3cfa0b7d0b9b87cdc3ab208bb065d8346c2e36153b041398cf2fdef0b6305d187f0c18461da3367b9d65c97a946f785b1975dc17461fc306118768cd9ee62f78571877acf9ef0a33061989a92d9ef0bc504368284c130a40f705199e3de18161d8b0ed585db41a5268bb05dc8306281ef0af105e287ffc2ae60b4b060d95dde114a5fc70aa287cdc3be246bb04e69de441a3616bd0a9d87a642e6d5d77a33b89a92daef1dab0575959843f455577a7cb9a5dacaef176d0534830643c720878b4bbc2004178a0b63060c875043c7215390b40822942c421d45053c9a26415c5467785e2821b416c61fff05e987f4c186609330be9820cc14660d3304758586c3bd617ab2b3087e8c1886164318dc82b8c2eda0d2d0aa288feaff6f1df73623922048f0e57d6bbdbd9edc9dae7db6b3dbc2f142f8a1fff0fa982b4c3bee17b70f1e829341a0a57d6bedbc2f14dd6e6c4705fc9e6dc836e4c6905d09b5a2f36f0bc5066c85cdc3e6e4d290bfe9bb22c36f1dab271b506de3ffe0ba10f5a9358add6f0bc50fff877542f6e4ab705fc931a4b56f09b5355bd22eca66d4ab78efb878f4910262b7852695f5a856f08330bc55f2de10da0b63041185f0cf00174b78fff8233410864536a25bc2f143ffe60b7056985edce16f17ff3e9b8597ac16f1fff04da9dcdafe6f0af10fff85b34ef225cb0bb9bc5ffcf66e165eb39bc5ffca86e0c16bd9bc5edc2ece1557385e9f4dca66f0bc50b6c89a949ac57d37b92b8557aba6f200733b48b5ec18c608ab11d0982ea8a6f0b632b1b82b8cd26f1fff0be1858b43b5a08ab055585f4c146609ab271bc2bacacc20c62ab1bc27ac3bd617d30519823ac3b56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff044687c352d82bcc0e0e0c5ee4183181c185b187f0cfb1e0ae2ef60c2f1416c6154b0475822943f461d450b219cd3c15c596c18bff9ee1c18aa1dd51c569dbec4d4a0bd30fe9830cc2fa6083305198552c2e16178b0ab98242c3bd653aae160c5f142ec60a53335e6f3072e820bc50bff877542b6a1f5f3b7d8d3344d4a0bd30fe9830cc126617d30419828cc1a661eb30bb98552c119609cb0455831ac11d6170b04b58242c2f5645d70b8c95984168a15910fd1822943f320a590b218310cb4de08690bbe65d062ffe1dc3542082e8c3b460ba958a08286499de1ff3051985f4c2b660cd10468935e42b6a38ad0faf68d06180217c506368239415ca099f04f687cbc100a0b8d0638824342d0e1e8704c385c6c15361e9b0add82f6c12f608392d73665063ffe0ba13dbd9ae1c136a79130bab6c506178a0b630fff89a9410c2940105e9830cc2c661fc505c985f4c14661e334c2082ecc13160c6b0ff5877ac3d160d29057187f65d482173904da8941bd4830af105b189a9417a61fd30619858cc2fa608330519878cc3d660bb30bb98262c119609cb0455831ac3fd6172b0f65877ac3d160ae30fec85ce44a0ee8410f186e106917626a4ec20dc95c2e2d98419eec83063d0831ef118226a1062f8a17ff247f857d5af020bbf050b87f5c19ee0c9f0b57831c4100aef814fc0c97c42cbdef81858d8326c2e360a9b0b3d82eec8cadd7818f3898ffd970250bf392b85c5c126e15bf0ecf9004ce16eab8185da992fb970317c504d1b0e04189e0a5f0fb38576547030ba1335d70e0615e20bc50be2831b416c617630fffb8204111a1e432c74828cc2ae6090b0f8582d2c15561deb0b8c822942d0a09850f4282b8c3be215930ec9876b42f5a1f4d046682ad51902270f5e40b3a055d020b83068baa4035d03e6814d4073a062f8a1f2f066782e34100a0cc52e5f79a062f8a0c6d0bb182af4155e6b5f06628273b35030c010b78b72043bc20be10bf087f842f4e0ce70fd3897b418fa2b0111739cdf3790321ad0be277206171a5323066e820f41742737ac640c30042de217c50520857443ba20bd70b1b82e5c132e17570402857643ef20a7b0b3d8346c2e3617470fc38209c66dde081860085bc42f8a0b8d5580829042ba21dd105eb858dc172e09970402857643ef20a7b0b3d8346c2e3617470fc38209c56023c0105da8f40356030c010b7885f150a021de10bf08205c1a2e0981063385e9c100a0c710aec9595c1a361edb0a9d8d964795216850652974fcaec21fa705d097d630a0317c5063685d8d62021ded05c1aa4063d5e080506388b73c3ef1b101860085f1418da17635300b70043e7a0abd047682abc2a9e0805063885764acae0d1b0f6d854ec479e0ca52c4d69806180216f10be2831b411ca0ae5050f87cbcd2fe0805063887a94158a565704868346c2d0e085b0b8d833c42ab62a40ee00c5f1558021fa56a006b0062f8ad4010b5285764479e1d8eea00d4ffd2803086d1352a60041266164337bf834cc178672d8cc00c2f1410da0b6313528218417a60c330b19824cc4e7217d30519878cc1a6609850f4282ecc13161deb0f4585eac3c620ae30fec82f0c48a61f38a9ffdedecc77563ff860082f142f8a0c6d0414828a42c5215a7064b87ddc13ee0cb70402831c43ef20a7b0b3d8346c2e36153b0aad8209c73823c01367f82e84995277b70ed182e8c99de1737051992cf41696716f2b235b3fe3bee17b70be2878f4149a15632beb8271c2d4a44e8a47fc2f1416c61e450fe282e4ccf7e178339bf5bdfe3fa60c330499820cc14660d330fb5877ac2f56773b0b115cdfe16c6417f0ed18310cb17a0ae30be9877ac3fe608eb0519830cc3b56597f93529e30ad2ff17c5050f87cbc109a08052e5f505fe180217c5063685ffc88fe08290514858a42b4e0c970fbb833dc13ee0cb70efb9b11c100a0b79053d8346c138e09630586932a4ef6d447f8bff9fefc177e0a170feb8327ca0ff0abf0bdf982fc2cbd7fbfb92b85c5c126e09af0ecf9a2fce16d67bf84369c2fc173a1e712adf8288c2ed61f6b0be9820cc13160a8b0ad587f64e37a176caadfc2d8cacc216dd05d1826ac2b561dab05d585f4c10660a330f1982ecc13160c6b0ff587dac3bd61e8b0f1182b8c3fb21739059c90afca9d22506a15fc7ffc199a7f3eae5fc300418da08e50572922fc3e5d64bf84b0897c469a25b690fa75a2fe987e17c4a45fc31c4e13570bfa31f9f4faa17f7257043f582fe149a5b873d2b5fcfe1002086d0fff8232c105608ab0ff5956f43b5a171305fa855d416ea08c10b0e859542bc97d3f8afa924faba7f176337af82de4107215bb0edd85c6c11360cbb061396d7a927f086d0b1185dac3ed617d3041987fcc3fa615ab2dcf829744d4a0a18a31fc2d8c3ffe1e712bef82234847e7c5f2b6f82b8a847f086d2aaf829b4adbe743ea61fc2014479d743f857882d8c15c65ea90af5877ac2fa60833051982ecc13161e4b0b459ffa4118a1fd904949fd7aafbf0af1053191324b1d208eb067585bac146617d30419878cc2de6094b0f9582aac3bd60c8b04d585dac2f66158b05059911c3fb2429f0b9c82ce4e73e0929046287bc495a21e30ab6fc2bc410da1fff292f9557c14ba40df0ff98202c14163dd90be9820cc3c66092906458592c2f66158b0b7587f64118a0a630b9c87bc4111a1e30a06fc2e8414317f5f8b9c87bc43c616f5f8bb1859ec3cf6171b044d8209c15765b5faec78304ad6bf17c5063685d8c117a0aaf04e7820143ab20c71055d8226c8679555f8fff9057c135615ab0be9820cc11d61f6b053187c343c45415f8400821b43ffe176d2dcf834a43e1a3dd9053185864183208eb0f10964ec12d1525f85e282d14f73e7c5f8400821b42bd61deb05f5820cc14661e330b8587dac1866168b0ed59ffa4d1f60d0b0fec824a43bd21719214f85a043f3a0a21062c5ee7ec73e569eadcfc788ccc3e25b90bb55ce7e17a6160b224f58e7e10da1fff04d5856ac3b5617d30419828cc3d66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x819160c8c2b843aad8191863685d8d9d2215ed0bf187f8c2fcee810e748fda4415c217eefb48f5a456d230ae1042f75a47cd2296918570821bbcd23e0910bb3ba0438d230ae10aab61a47f122e2915948b224525220ad10fcb8595c15ae15d75c486ca463c2e0c374948f51853421e2918b4b8323c3e1e1e8f05078783d7121dc9185e282be4124a17f905fc877e413f21da7054b85a5c191e1f0f05078783dd0c1f891a25b8243b7123c8910afa85f1576226f1160307224610020af105e2827842bc24c370ed3782462f8a1dd96048c54f4176a4ec2ff88c7adc11de72570af767c46180217ff0620b6104142d8f11f38887ffbee231fff4d0887c346a36d460f388c2335f342a160e388dc95c3e7d8711b92b87efbf623725704df6ec46178a1fff0569a6843d62317c53ff1aae042abd8b1185e285ffc3ffe0bbf050b8327c2f1a09c94188de95ca4e20c27044d87c6c4be270b6d688c5f142ffee91104db855dc3eee0cf704fb877dcd88e1d37049e87764910299118bc695f5bd22317ff5f0882efc142e0cef064f824fc157e17bf054785e34f4ae2f6729386f847cc222191392b942fdb082fa110adf8767c3bde155f2aa3b0d83cc230bc50fff9035c117d8611b92b822fbf42317c5392b87764131d9a1184d1af7857fc2b2117450bc8468fae17b6d908ff045d14292118eab82b842d2da2118f878283c3c1ed560fe08c2f15e8220af905fcb10446b5a3b9d5c08b5583e82321910fff826d5d1426d3d4208b1047e1c217eec208cee75b022b81196d6821bbb023a8111ad6ba047fbc217c4d408c5f15ffc2090f6ab085815db821ff74ae08337417427c6716b67ff87d1420ba6dff0c5ffc177e0a170feb833dc19de0c9f049f82afdd1420a8f0be287815d941c7e18be2912ddfbc20c8eddf0c2be5aac1dbe19bfd82d8b37c30c131e008f6842e05cbe185b1855cc16e60a330699986dcb1d252370bf58efeb07c30a4715807f7863c0ad560def0c7ffc161a0a8d0446826d5f2c20bc50fff8272418020bc5063685ffd51c208290614828a42c520cf7053b85edc15c21d3705fc82ed43afe0bff0eff82f1506c216d93d9d89a942f42086105e987f4c186616330b8a85f4c10660a330f1987acc176617730aa58232c139608ab063587ecc15e6170b0bc582b2c12d615730485877ac3d1609157de085f642afe08b70498825fc2bfe0cb1063f827fc16fe1eff0bbf87dfdf1c216ff5ab07e38615fe0cff047f859fc3bd20a7ed470f43842fdeb0e17870c2b843c1db0e185d0a0d83a1c317c50bffadd84142e1fd70677824fdaac20af90f0285814151e0bc50b6c9eced1041b7618be282e85bac20ae17eb0a4d8566c29b616ab087e95d6c19b61c1b087c3bd6c3d561057cbcd8522421e8ef9b0dc00546c1b36185e2aa5842d2d936185e2aa584174da361c1b0b0d8672627646c1b0ea5841789fd6185e2aa584141ddd6185e287d9c3aae086f042f8257d52c2efa0dab0c5c643cfdd5618fff879c5c8c2b16164b082235f2c30a5f05e282e8415c20c8f54b0c2fe52241c961852f82b85d1420c8ed8b0c7ffc3e1a0a5f04dabd18342c308010578821b416c61fff0466b5a84bc2656373a5b914dd134269370531963a5ab424e010675828cc2fa60833047982aac2ad60c1b0fd5857cc18561dad3f9b878b41a2616550f5e877c530c215750bb693fb414621df50b4085ca53b41f461ea3082b84191dd46185e282fe57b41e46185e2bf284124a0d2505fc877e413f2e860cc30f4e8410d9e861ffd0a218350c3089b0f8d8e6c310c31fff05d0aa484136a39ad1d38a018580c3700131dd6018644ba6b12ffd0c7ffc161a088d04dab3e83df4317c50bffb5e839f4317c50bffaa4854f42d7a18b2f8243c3bb28dc0d3d0c5f144be20ae1048d87fdc101e0b0f068db948419620c71042d8299419e1d3a1841185db416c617c3305d82b8c3d7a6796ded0fca8468c2caa0ced0c2f142ffe56610b34830642cba0cd9047e7568610da1fff0415822ac11d6d9a10ed67e687e54289a12b307668610c60a6305ce82fd4ed26176cc4d0c2bc4178a0b630fff826ac3b5617d30519822ac11d61deb0ed6878b42c5a1df1057185614108642bf043175a8615e21fff3a5b823348a6e58e90519823cc15560c1b0ed69cba47d01caa1ab0895984ba6df2a18ab982dcc14660d330ed5963a4c36e17eb305d7f2862bea83217650ba2855241eca1c650ba28474e239acc650f428415c225f1048d87c6c2d360d1b044d87a6c2e8e0c270523a2285d1430bc50fff82724b56d88a18bff82a3c56022a30e850c2f142ffe1fff0b2fbfc84139244b6ff90c243c178a1fff04e4826d56e420ba10f308a874d625b72185e282b64189e0acf1f558798416c2091b058d87c6c543a0d1b0b8d8226c2ef617470f938756c184e39c11e009f0f49f8d832185e285ffc3ffe0b0d044682e85424291215490b94842cbe09c904daa3703ca4317ff0570825844be20a8f048d87c6c2d3634d110986a487cb82095ee490c5f1414720cb11dc983294d275912185e285b655841a1218be282365c8420bd90eec827659c428e21561087a3b9c43ac2104876388612c225f11a688246c16361f1b0b4d8346c2e36089b0f4d87bec3f361e070ffd8291c10aaac211e92b48862de20c6d0b8a82ed4d2261fe50ff682bf42e6a1d3504648794358430bc50fff82724136a559b266d828e4edf5e42185e285ffc3ffe165f057082a3c139209b52acda208414724cdac410c5ffc125e76fb135282f4c3fa60c330be9820cc14661eb30bb98552c119609cb0455831ac3f660af30b8585e2c12d615730485877adf7830bc505b187ffc147245d71c5e82d142b2208a504c285c6415c60a59211582cb42afa482efee0c5f143f0a0ac30b5c67706156af9c0f6e0c5f143c0a08050407637062f8a090f112e87814b07995c190039c1c3cb830ae10f4769706e4ae15bee2e0c5cc411624368fce0c2f142ffe1fff049fa2704151a16d968e0627062ffe15b5355b87d7ba383) (ReplayFast.packedGroup 6 0xb2f18bb185e1c3f0e0847068d85c6c113617070ba385a1c184e5cdb4df06b3c6180216f10be2831b561e21de10ff085b9c17ca084d0bcab85c43e2a4f030ff687b4c2ba60bbd13f1623c63ffe1eb558b86c3c64be24e57046b643c716e226a4f078cd46c3abda0f185e285b647312576136b08af942a959f71b92b824dbdee30c6d05f6942fb9ee30c010636820a418520a2904fba45c3cee367c7063669dc611560aab0be9828cc135609eb0575948dcacc2dbe0e5b8c59d42fe98b71857882f1410da0b630fff82f4c3fa60c3304999784c2fa608330519834cc2a9608ab0eb5823ac2e561deb0bd595984cd520a63063185db4c176773b05e19c2441285a9718be287994a45639c0f8b8c54f45425b17185e282fe5ece19171bbdb874dbc2e3178704238346c1136174706138f004ff819e718af4a4cc3dce30c5561c88801cb97ade50fb38c2f142db2d231299b82f4c186609330be9828cc1a6608ab0ef585eacacc28a30e538f0e4416ad8a71852b8587d2661b2718bff82b443f2e0ad70aeb85f5c186e7bbcfe38c5f6c510a4542ee38c5f6c10760d1b044d87f1c118e3c010eda90b23a8e317c505b185ffd10e2088304718338c2c2e0917051b87afc3b7e1dd97998621c62ffe83b1068cbfec43cce085705b7823bc2dde5bbcffd8c5ffdb7620bbf050b87f5c157eb7b11cd88c004b675b7b18bff8597baf6317c543d883294108a573d0fac61ec62f8af0b168588d1cbb763153d0fb3bcec4194e17e70f0b96ef3e7631d5749d86cec618fa15fd1da364ec612bec3b1061f96ef387638b31799860ec62f8a17ff7258ab2c5fd62b5b1042b823bc2dde1dd967586d6c7f3620ca7044b8795c2dae1dd7699885d5bf36317c50f0282b85c56217670fcf8cac555621dd9675885afc2ffe16f70e9f82efd8b220cdeff58c2c142cce16b705d7855bc2edeb330e758c5f142ec61e050570b8ac43f5e32b10bb387e7d5562d2b10b9e85f8c16eec7e10baf6aac62ffe08f7049f832fdaac21f5ee958c5d9c3f3e9330f158c7ffc3e1a0bef0fcf85d9c3f5e0c5f05dbaec44173dacb18f708269c3cce1d670af387f9da6620ce6f258e5a442f8a17ff445887b84194e09e70bf38305c3c2e1dd935de622c7416239acf858c5bc5c1620908e858c5944ae7ae0b1e2e089b9b416317c50eecbecc59e62d7310b268579c2dae1d3f35de73cc63cce085704b785bbcd779d731f39882b843ecde7318570b1cc34e635483046b71cc63aae095f79987ecc6102e0bd71f558246c1a3617470eda8f7eb1663153d052f7ccc72d229330d998c29bda6639fd161c864cc76d228330f198d2df415a9a331857e874d38663c59105af60cc66562fd31d09882c35b8620ae105e285f143ffe1e710f02bc8c415a6965105e287ffd32620ad3054682b843cbe8dc0cc98dc95c3f7e0ba1057085f143ce21e053ddebc8c4d0ae0aded098c2f143ffeaa314f1882b4c15c270b6cf18e38c55a21ee3185e282be4124a9c30c718c268d4c620bb7285d8f00550c20c26d318e08c5b4620c5562c87e8c67362ba319b7997e1bb4637bbd4d18c2b84173dea318a9e93b0b5463c0910f2f728c63f6ae230c518ddf5c14c5f231912e8797cb079d23184758af94d905e23192f89c004c3427d60c118c5f14a022c061062f770c615c20c5ece18c79c42ffe86d10586b20c417921ea70f8b87adc136e1db704bb855dc3eee0cf70f7b827dd3fa24ca93fdb720c62ffeefd15de882c142cce1f970b5b82ebc2ade0cef0f77a7f45bfa372570ef767f470fa21ffef7e8c5ffc3ffe1ee105538269c3cce1d670af38285c122ed84143e8c268df7a31f0d5ef06ef462ffe93d10beb87f5c3c7e093f055fb4f45162217bee9e8c268da9a193d185e287ffd6da209a305fc877e413f21f0d6728ba745eba2164d048fb4743eba385d168e88279c15ae1e7704b782cfd762185d18ab38595c2b6e1daf0f4faec43d3a30ad106538225c10ae16d7051baec43a3a3fed10bf38575c16ee0b6f061fad343fda3acd1476882b842aae1faf0bb38797dff418ed1860785a3db921b6d1a85fa9704e4ae1d9f049b822fdd62186d1840082bc42ffec2d104408320413e215f10f8b85f5c106ee2d14968dc95c3c6de2d184d18d46d8721c2d185e285ffd19a209770f1fb1c4417f2acd18b8782b843f3d8cd18fff826d591a1b4d18f5faef83a9a317ff0edf8305c142e1fd7047b833dc11de0cef044f8327c127ebbe0e468c30042f8a0c6d60a8a7c452ca2d9514aa8857a5daa2bb510414830a414521ea7064b826dc3b6e15770fbb87bdc13ee77b7369e8576413b2b841365d6ed46ce6e50bf52e09c2dd0e227257369e8567c3b3e0937045f877bd570217c504ec85f3d70827c66eea8ee104c12d9d5193529825bdaa317ff05dfb35463fae0cf706778327c127e507ecaa8c5ffd8aa21fd75688715462f8a9951392b824dd5a21d9518bffbfc4332a309b70abb87ddc13ee1df70bdb874dcd88e093d70a8c29343bb257d6e0a8c2f1413460bf967c8a7943bca38651063b67947eca2ce511b56b0e439ca30bef05708583beca30c0f057087ebbaca372570acf659462ffe0bc9047b9c95c2bed86518400821b42ffe0bc90be487f242d4e09a7044b85adc2b6e1e7705bb823dc2dee09010580825b4178a1fff046687eb411560cab055587aac2fa608330519834cc3ce609eb0fb98572c14d608b30fa5b214417f2cf90e428c2f1416c6e3910f38b2e4415c6ef910b1282edd3f220a61060c83374c7759f91c9c88cd4bdf23f79147c8b3e4727221536c7c8c57a4581df791857882f1416c617ff55c8822947ffe0b930ef88218c2c220a8904deb4e4357232e1b053072e4610860a63066e98eec176dd39184ba87d5327230ae105db78e462f8aa3918aec82cdb87239d910f5387c5c2f6e929123eb676462ffec591060b8285c2fae1fd706778327c127e929152c8fa044151dc591ccc887b84154e1f674948896b333230c6d0bb1a1a458d22a1910ef68778c17c61e170b1bba0434323)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc55773885ad57622ad2952c86a1a6735a15e92f09b2f842ffe165f05e285f142ffe88f10b6c89a947cfe0add2b3085b74659e523704d5856ac17560a330be9820cc3c660a4b05a5859ac2ad61deb060d8786c1196082b047587ecc2f161f6b0f4587f2d23522d7105c685c55fd12092f0bec858151b1216af0638825844be2091b058d87c6c19360d1b0b8d8226c1536085b0b438756c160e39c1063a833c42c1a08ad18d0646a615e20bc505b187ffdf3420acd0666877c4f96e0ae30fa28218cfc2608a4fb54fe4a5da52f3296054b1aa43e3ea728e354e62a5a5520b5f05378339c2eae0d0f2f09a82a4173e9489066e94c8ba5531db544e48259c18ae0a0f2f09831b52912086f066e897c41236169b0b8a82e341a361e9b0f7d85d1c148e17950bf287fb45dce0c7d0bc7662a618da17630f9e8205c17ae175f06479784d29120cdd1509682a6156ab170e054c57a57e52ff2985708297b7e5316f15394a3ca50e52160970a48339b1e530ab50eda82d7c14de0ce70baba0cc34e5317af4d948207b0e53eb290b78830242eae9b298edabe723d653f331055aa5a45c2929a30f994c300418da08290614826dc2aee1f77043bb34a53a52153d0bdb674a7b8e25542f694f50a43ffdad29e5f0a3c439a530c010636820a418520a290ad38325c136e15770fbba45c3f25317c5046c859942d4a1fa50eec85764132e1737042785e9dfc520a4f5d88a8844e96e54e8ff14c553c17420bf722a98313c19ba1fb50bc78793cca260c4eeb14c31b42ec617ff0ef682fb4110609830ac18760c17061de305f18785c1a2e16370b7b85a7c2d7e0ced05df942fd0b921e8f65f0ab0a418aa1db54a146b0a63ffe0cdf594885ad51e22bb10ea14c26d5dce1942985e282e850b921e8f04af897c42ec2091b058d8346c2e3688f10b6c9358c3db617bb0b43a2dc507924c0322a9b2f854ee2f88904d5856ac3b560bab056e85b742fa608330519878cc659e0b8d0b8a8552c1196082b0635823ac3fd61f6b0ef587f2c121a2d710bb8875c5fd125db1059760f262fbe0bc504af82f94109a25f1048d8346c2db21efb0b8387bd419627b7b348969726178a0bf954906172615c2095efce4f2724134e08970adb879dd5393ca3105db72726656289c98600831b5aa921f6504728339415ca0b6704ab8347c17020aed0eea85fbc178a17c505d082b843c1e16d905fca2dc5e9920a1f0426acb2549920c650b0282014f4860a2f0f978337485f9b2c98be287994174a39c10fb88256c1a36170705638213c15ea1ef5063e87734cfa209c2fa64e522419ba0b8d0bca8e214f485a4c9850f82135a1921fc7068d87bec2f2a0cdd0427970a418fa0ccf0afeb0d23a1933c017ba4832c4f4860cdd0427970a4199e17c50bb1831f4170a2ea733588c61bee9317c50bb1828bcad760cdd217e98c2c3e5ea3410427970a414320c710551831f4199e0ba9060983314188a3b6d068d9565b869316f10fe38209c2c4e0d1b0b8d87a6c100e1e070bad9faec88a61734eaa4c2f15c2920bf978a4ada44180216f164a48778417c21fe1712487d9b9293c1917518ab923e2930ba70b4b87c3d9462090ef0a4e542414ea0ba17944b59243ece1d576724857a55c933c5d36de73926121e0bc50eea85b64d235d649860085bc418daaa8956248778417c21fe1712482e9cbc26948905c683375c2e2c3f1762488af45ec1e2498636854f5c2e2c3f1762487fb4177a17e57ef87b12615fa79c2d624c30042de225f104e8857443ba20bd16224857a4ec8dc44985e285f1418da16972f09b2f854ee28b094478a52242db2b171066e82b742dba56617c44b85c4659e523704d5856ac17560a330be9820cc3c66171505c682d2c2cd6156b0ef58306c3c3608cb0415823ac3f66178b0fb587a2c3f96673b16b885f95fd121fed0ecb85f6415fa160546c4af424172e17470b519d0031b130bc505b185ffc3ffe898904218568c15c61d45063c821e418d217a90ed887df4165a0c52c4c4c200416c61fff043187f0c15c60ccd0aba8ddc416e9fe8985b185ffc3ffe0a390f218218c3b86e6890fe1856f415c60ccd1b2979a26178a0b630f11aa10417260ba904528206412522ebed544c5a6d74621e9b41f07ca262de217630ea682d342e9a1de70f6b8578c10be25f1058d85c6c3c0e16870f63aa4242e2a0b8d62448f52329130bc50b6c89a948aa5c4898b06831c43d45f889ab1b82f143ffe16d913529154c98060add0b6ebe684135615ab4784826b4199a17d304199f2dc11d60acb05158218c1a2acb70c784c2bc4178a1fff0b6c89a948aa64c037cd0856ac135a0acd0419877c4729a0af3256893e1b16133aa917278cdcc10e617d304d5827acacc2dbe110a78f13b7a1317c5068185c0c2f4a3c010fe38346c2f760ac7103d85ae32a1316f10bb1a24242a9a174d0ef387b5c3dbe085f05f2b242352131f15519872426481ee330c484ef7c52fe2c80904878755c2f3e0c4f063e90ef42e220b1135449b6f419ba0c3d0eee9d924511e178704239992410060d1b044d9e1242a761e270ead878ec184e5c53062782bc42de20bc50be2831f4877a2807324c85c443b9a5749062282b3c113209090b1787a4c6a720849226485e0c3c521df1053187a1411d652c92a299527b301316f10484909c48615c809fbf882c3c17ca59131580820f42bba7d3b0bc38211c1a36089b0f6d854ec3c4e1e3b06139baec17edf7f18a9e88af54e62fa30cbf8c30042de21de105f087f84174e16e70fb382f942a7afdf105de87ef418dae171127b87fb43e2a173561f8c581cc22e1e06fef8dd5243da9bdf1860085bc42bd2baf1066eaa7c43bc21fe10b7387d9c56020be50bc38346c100e1ed5063e85e9bb3e30c1304868794c2c19a9f185e285b6511e28b7113529a46c5602083d0aee9f4ec2f0e084705238346c11361e9b0f6d854ec3c4e1e3b061385a6cb85286f112f89baec132d86f18b27acec42d9dbaf185e288af5e5e21f670b6ca23c521e2691af978ee8c559e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32b1709c855bd80c1e139e09c87bbd80c1c139df1c9c004e8c64e56df1cc2ed44322da39531ca38e415c20d0ec71cc2f143ffe93d904d182b4c136ac390d31cc2f143ffe93d90569ba2851471da3985e287ffd27b20ad34fe8a28e614de4c9af91cc2f1410da93d90611a07042eda09850694b07050bb1bc398b7882f142ec61fff48ec859342a9a0b4d0ba68279c3bce0ad70f6b879dc2aee096f0f0f8347c147e0b3f0b9f8278c3dbe09c905e287ffd27b209a305698217c109a0ae10f87a3f64156a1fb56198bef4416bd8fd9c3ec82f9479ee93d904d18201c2e0e0ac7353161f66178a1fff49ec82b4dee220b5ef5ecc2f143ffe91d949ec82b4c18aa1fb54a8464f662ffe91d972ec82efc142e1fd7067b833bc193e093f055f8777c2f7e0c4d10c8a0c43abb30c013a5185bc3cbb30bc50fffbe7658db185d9a8139bde3f3b317c548ec826dc2aee1f7704fb877dc14ee6c470bdb8213505b191d98fff829d5b9b20b0d044685ffd2db20bbf050b87f5c19ee0cef064f824fc157edce90bdf65b6715b20bc50fffb1b6613929f1177b8a18453ee2a5c16fe89c95c3b3eeb10c56cc5f14136e15770fbb827dc3bee6c470bdba0b663c7a0d05265495f5bb9b30bc50bff87ffd70b21f530569830943c4a0b250b9287c953e2296517fb4b65453eb21f17064b826dc3b6e09770abb85ddc3eee0cf70f7b827dc3bee4ca90be2b3dc4120a093d4c8867d662ffe815947acbec44197d8f59caacab565dee292d1392bb1c450c229f714388b5944b38e1d9f26009609458e2c0e904f585f4ce16e40130400bb5643f6a26a53f918334419ba16192f9098583dab39d51056f6b5662ffe0bbf0feb833bc193e093f4f2c655662ffe0ab564ac876fc177e17d70feb833bc113e0c9f049faf96392b3ef7149689c95d0c229f714388b5945bfa21d9f472c605662ffea5c1055f6f9662ffe8e594f2cc5efcf4ae17ff0ec68597b1cb372576388930044e722c710af582fac10661e330b858342d54b2098f5dcc8557b54b317c50aaf8aa24ffc617c513529fc8c19ba2b01041e857743e9e16190bc38211c848e47bb063e878a41a36089b04d799d442a76177b0f1d82014188a7b14dc2cc2bc4178a0b630bff87ffd27320b050b8287c1414ce1e670bcb8215c156e1eb70ad7876bc12de1d6f05b7823bc15de16ef79cc8268c13929b99055a87ebd77320c0f05fca83c3773317c56dccc7765d4619b99d5cca83c51731ab9985e282fe51733d47106077ce66178a1fff04e4b654327330af105b185ffd1d32164d0f26825343dce15e7066b85b5c2cee09770ab78587c123e083f061f878fc2a7e1d3f0fff886458e221dad04d1822ac155617d3051982f4c13560c0b0575bfa655d3215e944387fa662f8a0ab5574c87765d4621f9ed74cc5c3c54a6597ec74cc2f142ffeaa19057c824941a4ada99050bbb544178aba9985fc8e6b3b5330c6d654c82fb54b9250bee54cc2f142f8a1763524c8204c13ce1de7056b87b5c2aee0d1f051f858fc167e8611478c8268c17f20b5f0f8787765e6620ab57ce469266178a17c54b0cbd8658132173d05f387f9c13ae1dd70bb785c7c137e0bf90447877652a32f330e04ce3c657e321e377b8c6fc66178a0bf97b8c82a9c2caef7e905ab63c6618aaee30fb8cc2f15ce32dfd105fcae043ce3317c5558ca7c442b7e1d9f049b9c2dc176a7fe3325f6ac66178a17c5043682fe53a321d6d0b0b8245c146e1e9f0f5f85a3c3bb295197e98674662f8ae5190f708559d1a3317e70ed387765a8e29519855ab2523ca33c5197f948323b8a3317c56f0c82ad512321dd90b07bb9c41a1e1fb5048762467c23215650eb38795d14e2160ef08cfb9c43b6aacb1040f8343c2eaeda30ef0cc5f1454e28e194e18a68c41a1d8e19862abe723ec330bc50efb82fe5e42196198be28268c3ba6725704db87ddc2f6e1e3d750c6686738620876f50cd32a4c56daa1985e287ffc139208010bff87ffd2fd20881064082b44154e1f170fcb8595c15ae09d70aeb85f5c106e0c3749688268dd0320ab5284b85f1530320a970eecba8c42aad98198af4ac063d033ca717bf4857a560321fb50aab6c067ffd20bc50b6c82e848aa60cdd29918555bffd317c5046c859942d4a0ba122a983374ca261556fbf4c5f14152e1dd9593865fa62f8a086d0bffb58a5d3d21d6d05b68585c122e0a370f7b87bbc3d3e0b3f0f5f876fd0e2238c7047582bac2fa60a3305e9b17a5ebd2cde90eeca37a39bd39e7146f4c9a942d1df5e9d2f4a79c42d1e0bc50b6c9670b4bd308d93641717a62f8a53110fff826d411beca310f2f7a7a6100217c5043685ffc3ffea2e9054082f242f921fc90b538269c112e16b70adb879dc3aee0b77047ba5944134686e90a9b87765266209b554e487edb0dd38ae9773887edc174248537ce4823649b7a0818c574c2ad42f8a1fff04da87edd4722f9c8d174c5ffd4cd29f117fb4a33a59aa1dce9bd2b949c4184e089b0f8da7e0319d317c558748325c136e1db70abb85ddc3eee1df73623a43a42f6e1e3d647487e95ead1c8e98be2b3dc4120a9968d874f7f450c22e0e8c874c76d57ed1e0e9b85b82ed57ed1c0e9fd08bccc4131dff698f5399cdb7ed30bc574b4aada5f622a5c1339b9c95daca29f710ecfb6da4131e87694b3482b7b0ed317c5385b9ff8dc461db698be287765d46270b6d5b4c30042f8a0c6d0414830a43d4e0c970edb85ddc3eee1df73623bd5a59ad21dd9049ebf1c41631cd698be2922a59ee1f5698be2821dc2f6e1e3d4cb4874dd9ee208d90aec8276570826c12ccb4f85442f89e9698be287e9582d21ea7064b876dc2eee1f770efb824159ee1c16985e2bec454b826737392bb59453ee21d9f733482b7c55129e7104c7a59a62db2dd50f334f28c42abda6698bff8268de4d2173d0ff38775c2eee176f0b8f828fd04620cbef934c79c410020af1563487c0413c215e105d085d9c178a0ae10ed385b64f86dac69995885ffc3ffef6a9050b87f5c19ee0cef064f824fd50d2) (ReplayFast.packedGroup 6 0xc939054b76b1618020bc5063687ffd23b293d90569820a418520a290b1487a9c3e2e0c970fbb8760414eee9854d0c7b316432217ff48ecad4e5d18a1ee1065387a9c2cce09e70bf38305c3c2e0ae70bb3a63171ef2b8b8f462c5ffda70a90c50ad3826dc2aeefd85067b64316178a17c50bff87ffd23b293d904d182b4d1ef28c45050b87f5c19de093f055f8777c2cbec345046c87e95068a0a8f555883154174225f1048da23c41a361efb272b833743a9e5c290f6c8573b868bfd4541a2c57a47359fd458bff82a3c3a9e17ff0426a351552721f5ec6a2c315417ca0bc50be2831b42ec617ff0fffa476527b20ad347bc82e844be209610bb08246c16361f1b0b4d85b65ece288f1068d85c6c11361e9b055a87d6c2a761efb040385c1c15b60cbb0ead8309c148e39c1272b83374c6160a190b0c970a417521e290ae7b5ec43cba1dfd0ff68304c14fa171d0ee6831143d3209f5056abc2c5a16209590eb88d03b188b17635e1cb91143fc608177ec279117bf0a15e90be2a47651ef288457ec28315c3cde086f1a1cb04e3108b16f10be2a3de42c121f6759c282f143ffe93d90569bff8419cddf858b7885f151ef2db850eecb9e142c121f6775ecaa4e419cde785c8eca3de5fb0a0c570f37b04e410dddb85c8eca3de4121e0ba7050785a5d71720b0ed9c2cab65d7b1d3858bb185ffc3bc60be3068b82efdfb0b0c0105e2831b43ffe91d949ec82b4c3ce2ef050414830a414521629064b87ddc13ee1d81053bba6159df20876f4c2c5edc109a1fb505f2932a415c20bc50fffa4f6415a61d373bdb82fe42db24d8f0f8682e842e2aa0850b9b82f142f8a1fff48eca4f6415a60c7d26949f724f4861f37066ebf2142d0a0ca505c2822dc805e5f59065b85d1418e274ef0ed19607bf90b16f105e285f143ffe93d905698d4e42a761d3b0b9d87cec1a36171b054d87a6c12b61fc70fbd87d1c164e0a07140382594fd7657490484822dc158a402f065b682162f8a0ba51ce08256c1a36153b1a9c85cdbde0b0c6d0bb1a476523f2fd0504c18560c3b0617df49828257c109a0be547bc897c412360b1b068d85c6c2e0e16870f7a875c4caf5930585e287ffd27b20ad3677c8337bfa0b0bc5063685d8c3ffe91d949ec82b4dc80a1f3d045e832f4157a08ed0aefb2815720acef90baf6e41614be8f790426bc5c43f6a0be51509aa5c42f8a8f7904a8b04142c0a6c7ae082c5bc42f8a8f790bb0897c5840a091b0f8d8346c1136085b0f6d854ec100e17470ead9faec160609090bd287ec46a720cf10658876a3940b17c50fd282f642bb20a5f560287ed417cac205c7bc85d844be2091b068d82e6c100e2592d602c2f143ffe93d904d182b4d1ef2d5610baf790171ff20bc50fffa476527b209a30569a3de5e00ae8110eafae2e4173df005c9ecb8015c562f89105cf78016178a1fff48eca4f6413460ad347bcae2e43abe9fd17078a76431ff30bc50be2a476527b28f79062abcfe571721fb565fc82c3c17f2abf929ddbaf6357f38f796cfc72fe62f8a8f796dcc7cfe62f8a7a6d05e2a4f6533f215e905fc82f143ffe91d949ec82b4d1ef2179f4afc82ad5ece216d90586bcce32bf30bc50fffa4f6413460ad347bca3865b3f30b0d4b9c667e71ef2090f4f3882ad465ce225d19b38e69dcee191f9860085bc523b209d10ae88774417a20bd70b1b8235d1df29210e77ce7f451c718ef985e285f1527b215e905fc85b643aae084d6fbc87ed417ca79870be285d8da1f2e8f90b02b57643cca0ba5727cbf7042d7216c37a7c87e1c108eb2f10b8d8226c2b2a16870613b67c3e9f38f7915808824c64462270f27ce3de42f761fbb068d85c6c2f0e1fc70fa38e73bd1f30bc50fffa4f6415a68f794ca08765ba1f38f79042d8296c1a36089b0bc387f1c118e336eefbcc2f143ffe93d90569bdc442ead8f798600831b42ffe91d90ab287d9411ca0ce5057285fb42ace0b670b2b8255c2b6e1daf0bd78247c1a3e171f0f8f8327c3d3e099f05c08210415da09ed050f886442f8a71970bf7b55e4109aa578eabcc2f1527b20bf97870695e7e1c20bc50fffa4f6413460ad30af485b6512f2e8a15394625e63ffe93d90f86a12e43f6a0ba1733c85e543df609fb0afd8346c2e36089b0fe38301c118e3c01725c85c0c3f7a52bcf33cc2f142f8a1fff49ec82b4c19ba084f063ea36e41472c279513c82194100abfb90f979beac199da279f9dcab1e384f33c01040187f1d86920d1b248987b6c3b51ac7985e287ffd27b20ad35fdc8333cdf56a7b90f97a8d04154653970b8d85a1c3e8e485705818256c16b6175b068d82a6c3d361edb0a9d8789c1276162714a26fee62bfa0b030ba387d1c1a36171b04ad8336c2bb608bb06039faed3011a7b985e287ffd27b20ad305cc9beac3e5e0c71775c833c44c525396f9dcc5f143cca39c10fb882dc552e2095b05ad89eec1a360a9b0f6d854ec3c4e093b14a2636e62f8a176305178581419620b85495c8333da3721e651ce082dc552e22ea70aad89eec1826171b0b438cc93a3730bc50bb1bb2e478022ea706098264ddd721f2f04a2b5ae3dd7317c5063882a8c2d8a0cf112c08981bad73086d0bff85ea414321ff30be98582c16160c8b05c5879ac6d52171923f085f6410f20b9124cb64ae62f8a1763565cbb2e478022ea706098271413fa2046f65ccaf5c2de1acb98be285d8c3cca0b7154b88ba9c4f762324f25cc2c0c15aa1dcd295e612e727b285d1040f6e2e62f8a084d6030859942d4a1da505ec82764e002096112f88246c16361f1b0b4d8346c2e36089b0f4d87bec3f361e070ffd8291c176a7013499c65ce6178a17c548ec85b65e672179f0eaf87ed55672166571186ace62f8aca310b529491be673e3390bb39809d47019339842ab4883c67317c55e9c8239d627215d905276f4e63f6a700130d09a91cb90617c549ec8268c8775b5398be285ffc15a20aa70f8b87e5c2cae0ad70aeb85f5c186e6f11789c6a4e618aa8e38e49cc5f143bb2f139e0308555b6273))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa9b0f4d8216c3eb6153b0bbd87bec15b6167b0b4387b1c3ab60c2705dd8291c2b6adc650497820e43a9e17152a41833752ccaf0b10fd8822b41a1a095d616087fb43d461f1d058e82b14ff0e1e99056487964a6a196658b7882f142f8a17630bff87ffd27b20ad347bcb1894161a9e250bd282114188a54fb04848304c2d5e1fb119509beacae7a15ceee32c5f143ffe91d949eca3de58c4a0b0d0f86a78956b4a17a5649069196178a17c50fffa4f6413460ad347bc8236414ca16a50ed287e9555620be50bffa3de41742096112f88246c16361f1b064d8346c2e36089b054d87d6c3df616870ead82eec2b6ab5a50497820e43a9e0bc50be2831b42ffe1fff49ec82b4d1ef2c6250586a7895e1621ed90fd88573c2e2a54830456833741a1a6fab04ae94d442d5db5a5c7bcb1894161a9e25065890f6cb33585a585e285ffc3ffe93d90569a7704125da9a5de52b8695234a0aa70eb38245dc94991a5d752a0693c34b1f9705d787bbdc94981a5fb52b9a943d4e1f170edb87bddca49aea58441830dc2d3eab24fb52c5f9c2bae0b1f0f5fb9493cd4b91d947bca7895254aaaa555928795c183eb8b905f76aa9723b28f794f12828dc17beb8b90f2f64a9723b28f794f1282b443eaeb8b90aab6f29723b28f794f1285cf43fce1dd70bbb85dbc2d7e09df5c5c8317bc94b0c010b78a47653c4aab25062087b843bc217e10ff0858242bce0817068b85b9c3ecec0a50570b6e13814b3ad905d0b9c9419ce0be50fda85e9d1ef29e25063e9cdc43daa2023239d8201bce4b0bc50fffa476527b20ad3631282a343e1a0c5541b06ac962f8a91d947bca7895ba4a1667062b826dc3ede09ef0f37821bc6872b138ee92e47651ef29e2572928329c3d4e17e70f0b82b9d71721766f292e78950a4a097746e2614963ffe93d9631282a353c4af1256892874fc4322ef04f892e78944322ae24e892f84944322de24f092e47651ef29e25061f85b7d71721f9eef12ff6153c4b17ff5e1c824fb5c4b17ff0fffa4f658c4a0a8d0b6ba47e43fade6258bffa47657449c6258bffa4765244aba2585e48269c112e16b70f3b82ddc11ee16f7063ba6314176d9225995885ffd23b2d42505828799c10ae1eb704b7bb09616de08ef0b77859bd1ef2b8b90fd775096178a17ff49ecb60943b7e1e3f065faea65d989d825c8ecaf0e5404a173d0ff38775c2eee176f0b5f8277d318a0c5ed012e47651f8a0883048b828dc3dee1eef0f5f82f7d318a1e5ec7e2e4765778a15e70b6b825dc2ade0c3f0e9f85b7d318a1f9edde2fd714178a17c548eca4f65db8a16670fcb8315c136e1f6f04f7879bdd98a0bf90507877651ef2b13904377b7172b8a1e17061ba37164322fd84fae2c5bc42c120d174ae2c3004178a17c50fffa4f6413460ad30f38bb31415f20925069282fe51e32dec5062087b84154e081705d38339c3bb21db544e477b1610020bc50be287ffd27b209a30569a3de5b58aa6c50b80a34634d8b8f797ec282b442bae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcef044f878fc197e0abf0eef8597d83ca39ad05e287ffd27b215e905fc8272548caaee4e0f2c2f142ffe1fff49ec82b4d8c4a9fd10faf6bb962f8a17ff05f2bdd9410ca0aa50ad285814100a092f42d285abc178a17ff0fffa4f6415a68f794f1285b65b1ca09610bb0897c411e21771048d82c6c3e360d1b0b8d8226c3eb61efb056d8756ca9060cdd0ea79beade16226e70ae7822b4ae7a0ac8ec72c2f1410da1fff49ec82b4c4d4a0bd3049985f4c1a661ff3047585eacacc2f2390fd18310c2c86dec10bb687f1414d24e4efbb2c2f151ef29e250b6ca1d9473822af70ead61d962f8a0c6d0bffa4f6413468f79631282c353c4a0ba104b085d844be2091b058d87c6c1936169b068d85c6c1136) (ReplayFast.packedGroup 1 0x2ffe91d94f12a7794160a1e67042b87addd8499de58bffa4765cc4aa9a50edf82efc182e0a170beb87f5c19ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 3 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 5 1 (by decide)), (sz.scIncC 6 1 (by decide))⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = false) (b68 : f 68 = true) (b76 : f 76 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 72, 137, 153, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 72 ||| 2 ^ 137 ||| 2 ^ 153 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h72, h137, h153, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b103 b107
