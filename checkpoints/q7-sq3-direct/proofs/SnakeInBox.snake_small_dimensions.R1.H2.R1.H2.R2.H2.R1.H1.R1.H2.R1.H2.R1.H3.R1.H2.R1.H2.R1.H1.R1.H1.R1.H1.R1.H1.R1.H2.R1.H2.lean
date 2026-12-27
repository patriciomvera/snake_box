import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348900355))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 9329238147)) (.fork (leaf 9866109059) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 37935634358277) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852274697)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))) (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (.fork (leaf 42333143932933) (leaf 42334217805837)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43432789794823))) (.fork (.fork (leaf 87420906365063) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 26939175854093) (leaf 26939175854089))) (.fork (.fork (leaf 26939175837705) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (leaf 47830836371463))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 118209782210711))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346057) (.fork (leaf 48932092846103) (leaf 48929945329673)))))) (.fork (.fork (.fork (.fork (leaf 48932092846101) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 101715094446217))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 3959644179) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 54428308889603)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 56628003266567) (leaf 56628540137479)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130303739125925)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915460010125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))))) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 106114751783085)) (.fork (leaf 132504104607919) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607889)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325255864341)))) (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 65424767508519)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 114912455598217))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 42336231399437) (leaf 59929625469003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 51132458639373) (leaf 59929625468941))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130306155323589) (leaf 130306960662733)) (.fork (leaf 130306155323533) (leaf 139035177109789777520525452))) (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 61029271330831)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750395977))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 132505178579145) (leaf 132505178546321))) (.fork (.fork (leaf 140243660158007591654981776) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327135158293)) (.fork (leaf 64327403610181) (leaf 48933972254741))) (.fork (.fork (leaf 64327403610133) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (.fork (leaf 134704470319253) (leaf 134705007206597)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (.fork (leaf 52232641372183) (leaf 65427317907479)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)) (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 64328208785445) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500738633))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107217)) (.fork (leaf 141303419363561) (leaf 132507191877809))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 69826975162423)) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393817) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 935920755438411884356153589818))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (leaf 141304358904001))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4227337)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4342047)) (.fork (leaf 4243749) (leaf 4276517))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4358445))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276535) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551)))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4227405) (leaf 4243789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (leaf 4211023))) (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (leaf 4276567))) (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4260199) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 4358527)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4424069))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4505993)) (.fork (leaf 4424077) (leaf 4440461))) (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (leaf 4440477))) (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4522419) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4407751) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440525)) (.fork (leaf 4424145) (leaf 4489681))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (leaf 4440549))) (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4424181) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4407803))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 1138723) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 1794059) (leaf 876555))) (.fork (.fork (leaf 1138795) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 10200743955)) (.fork (leaf 10201751576) (leaf 11274616851))) (.fork (.fork (leaf 11275493416) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 10200834072) (.fork (leaf 92369177608216) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 109961363914776) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 10201423896)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 13422362659) (.fork (leaf 14227767331) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 876579) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 116559507521576) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 11677425710)) (.fork (leaf 11677818926) (leaf 100067638165556))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 12214689846)) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1531971) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14228611156) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1532011)) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 16643981371) (leaf 13422362691)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 1794115))))) (.fork (.fork (.fork (leaf 876611) (leaf 16107724912)) (.fork (leaf 1990723) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661971955796) (leaf 14227955796))) (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 876635) (leaf 1794155)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 16643981403) (leaf 1990763)) (.fork (leaf 16643981419) (.fork (leaf 16643981427) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7c205efaea590bf4078b079fba9383c981df40f60ea4a0f9407c403e401f340afc119b05372e7d90cea069a1d43219d40b88e7120b2a3a3a03d8829b974b2843a077b07e7051062acb141a0e7c53f90b8531811237791bbe86a2069f01a800d6206b6035f01c2c74ca8a7e029c829dc0a2a05121c8f8e98d0bb2e3ca74b63a3e7135040042f08793d626c2bcf441f022f908a212120bb239c570e3079403e581f240f8607c5053721df47476ba47450f829f80a720a77028a814500a24208143c9b91e9d1e81e4c51062acb0fe4237791e9c8d3e035b0ab4d4e5412300f26e2960f26e7e215bc077d1cfb219d40f263a1042d90e828743e0bdf42f0815900bdc8dde4378234f80d4406e6037501bcc0dba255702b8a15600ab2059d13fc8bf78200212750cfc85d605d78934d50c28dde46efa34f80d40069e06df897856428bd760f9a3a0d03e139f89269aa1855eda377a17be867e4326019340c9c05f305f703fb90b2a05c402f0817b91bbc86f0469f01a880dd4250a24a90a6e434d39f187ff8e7cd65d03dda321a919b679d06751ce201ec40f280a6e5cf22287c0a2a07c503bf01f241e9c87c3725939c708cd81660700e2ad20fce081f00f8a07c903e1829bd1e9c877e1c96214606db487c04a102c6101bbc8ddf469f01a800d6c06e30383035d80e1632e671750a6e44bbb2b882cc315882e0817200b940b8e02cc01f2c14dc84bc03d881f141ffe07cc4537a7ac972d2842d1b6c210e0086a07c303bf01e500f92392c42a601f38449e222043ca03e3d0e248714438b21c650e260715071701c680e520e8f03a503ab80ecc076903b603bb80e4c0739073f81d680eba076e03bc8397c1cec077503b08e54114dc8a6f427201f0c1f1cb75d4841040182052851805170db6915de0aee0e97a1f010a74174942780e5d0191e8c5f3d3905f0467f218e818fe0c7e0340a19d00bfa86821ca2819816a2c29bd72b6854c03bf0e5840f3607de07ef392c83e48e5710f4831814b5536ea83e1b92a83e481e500efc07ce03e321f0c14deb92c42a681460729c0f7f5ca30a6e827203e3d3112b6d70e97a1f012e9284da695d09df3171049d42f401790199c36bf1128217b51c3e87104388a17700d4006a30352835b80dca06c10250aab7109600451023e02f3c0b2685630b81048c03e5829b9717e8a7e053f814e414ee051402890e479165e05c8700f38a217bf38d71c7da2f7d71fc05950a102bd540bc228340fce0e14c52788dde46efa1674516c06a2069f01a800d6206eb035f01c2c50e6a7f9189b02fdd361608be5c4f811440908af3e0bb205951c7b1fc887ff8e3640f9887ce1c00b8ed86ef234f80d6c06be024eac9c1631a844208e5b136820023e3d0f8c8b9f022c0dc1031320598080d0a20c6f10a87342ec8a651631a8dde4221011001a7c3217558f042d02cc287382e081710171c38ce0c86a3e3d08b037040c4cb70c83e70db6114de926b438923e3d0f8087c147c721c4c6eba847a024501ca4153c1266701838bc42e20f8f9c040e2947c7c1001093a8a6e45efa19f91ffe0679433c2e2800ca40621467fa18480c2005e414442dd980b2685300fb5a10798684e1cc0b30385371350ccf1c4f8bf795e88bdf833f2199855a20cff43181eaf853722f7d09781f9c103e0a4f13f9086a206ef2377d1b9c06eb069f01a800b3a06b6035f036fc0e1627f902f082fdd7104aad157a10a6e45efa19f90cf0867a433302ff80c000cff4f57a2edc0a7805380587ac4d8fb5c17640b30049d45efa19f91ffe38531c2a07e7040f8293c4fe42db6d0d440dde46efa1bac1a7c06a0035b038781b7e06fd1c2baab4417fe06511c158bf7833c21998199ee132709029ba0e0c8709469f01a941bbc06b908961fc88537219f919feb83d44bb014f4225886b646b7a34f80d440dde038181c280deae08208008bdf4fce081f052789fc85b6da2fdd0d440ddf45ff018001abc06e9035002d3d1b7e070b536f0cff4308018480bc410385c0b81a410b4006331127040c8587c1764703aa9950bd50bdf433f219e10cf4861103332ef5824ea17b116dc8dde46efa16841a7c06a01112235d8449ccaea0b64376403e70e00d165e0a6e425e0ab485e44818a6fec89de0537229bd1ffe04bc02cc0a0d00f9884f218e923dfd0886bdea0f8c8b9f1bd8210b40870086f021a849ad0e248714438b21c650e260715071701c680e520e6e039e03a3c0e940eae03b301da41ddc0726073f81d681cbe077503b08420814dc8a6f467f23ffc0b3007cc425e04068200c1f9c141a081f05324afcd080ba7a9d1efe8aef0577050815eaa315f06ef248f41a7c07061bdc83e396e5cdcaa17be85d91b6daa69817ee86110308019e10ca2dd9a093a8a6e45efa3ffc31323704022c012f00b301f9c141a081f00f98901a0a102bd5462be0dde46efa48f41a7c06a0035b01c181aec378842ec8db6d534c0bf74308818400cf0865114442dd980a70224e1938240c989dc127914de8cfe47c72dae1286435cf023d0cb9c65b893ae155ea1ca50e54872b4292829380a4c0713038a838b86c0206814252a1d040e8c0744075783adc1d9c076b112d027bc6dd0db8614dc853a511105c102e402e386e20b71803e70db6114dc8a6f467f23ffc0870086f021a849ad0f98988942cc01c490e288716438ca473c09780713038a838b80e340729073701cf01d1e074a075701d980ed20eee0393039fc0eb40e5f03ba81d84210410061b970dcbd2e9289df197523dfd15de0aee6e5518b83a5f0a6f423d078790a88aaf66e488544029401a0518fe1df8191f049e4537a33f90aa28534029981a055b9c84a5463789945658c4d1a14de89de0c86a13c814dc859807bfa12f0c5c4626408b037040c86a466c6e1087ce1b7507c682cc01f386db0b7026df50ebf48d8b2c58537a40683112b5cf1b5c25d2508f40525557b0a6f5b7b22a386dd26226658a36dd080d0401831128a6f5b5c262e008f42abd47bfa1495b00c40689c4ccbe5ae7c29bd0be085e803310140d0a04860e3dd305f042fea33f92dc21a060ee693ac222d05d953470a6f451707c182e407c69b5b2166c2034875e475fa1d85659e0713071701c680e360722072781ca41cdc074d07570397c0e32046259840772511de047908990dde46efa34f80d4006f303830cc5d11242b780f961d361ae78d7406bde31820ba48166014dc84bc1b55011606cea3dfe316c07cd03e401df40f840a6f5b4a228b80f880f7e5b4f01e4cc5bc100114dc8bdf4260813080f6484520221828fc26e222fa0f9a36911b45368e853721f010a201f060f260f7e5b3e0d9fcc5bc287c0f260f7e45372d9f06cfe07c043e0a110c147e052c625d0a6e43ea2d9e47d7c29b90f6487b342290110c147e052c5ed70a6e4537a17c13ada3601450f815140a900a2e1b098d4a42768b63442060158415ec856a02fead8e50e260725039c01ce81cfc04d6026c013ad5af2844d022b21a08096004bc02002127514dc87c81b24221d8127e078b03c681e010f0298791dfd07c20200229b91efc87c403e681f010f2607ca03d801f05147e1728022185b65400c1c6c0e520732075703ad8ed5410050be0840b438921c510e2c8713038a838b81cdc0762039301ce41cfe075a073b01dd4099404d81b0e02bd90ac005fd463f1db582f8233f90ad4057502fea76b50c820c7f0cf48c1e8200a203c0ad60489057b2d7b50ebc8ebe543421c4c0e2a0c7e063f81ca40eb4076e033a06314ee4c100514de85f048d98a80d65b89da04394a203c0ad60489038982bd96bda856002a2017f518fc828214de854e2865049e4537a17c163041d6d057b215800bfa8c7e02690d7650a8a1dca5439088c508aa07130252a1ca411de772665b89d814395a1c4c1c5c1ddb5053a2ef811dea19a09b4d6fa14de85f042a8015340980108248d9850a85406872e49d5276810e26056b024482bd90ac0b71e6b78859b5bad0a6e42cc0d6ac6ac6b381425e01f200f84077d053721f100f9a07c043c981f282d58869a695d04014537a17c119fc880f02b581224685e34201ac8a15200a96054402940d46d28541088196e21a0515ec872945e7015800e2605fd43bc12409ac4a1f200f840a6e425e01df40f9407cd6add0a6f42f8250a865ac1088196e250c865e8855156e002bd90e52872a42b001c4c0e2a05fd439d01d240eb20764073781cf409b225541a7da18702e0429b914de851a156401f101efe8793053721ec02d5889df53ff34d21ab00d4a1aa8c29bd19fc854802a2014a06a369088196e21a05121e072945e701c4c0e4a073552b5049e42f8233f96a52352d42510243c6a688561023c8d35d3b9287130395a1cb10e4a0735076781dcc1c5c07180457040180ed60e9f086d82bd90d02856a2dcb04014205a1c490e2c8713071708858b7f41005663235231a7a040b996834d48537a28b8091432f116e032f48537a1c4933348713028d028b80e5235163b93049e4537a1520149e13ae094b0401424f2d35069e8040b52afa1c490e28871652bca1c4c0e2a0e2e073701cf00e9a0eae039c81d941cec0775026a013642d9c84ae1a7da158085a417c119fc85fd4266815a809c28c6f69b1049e42f8233f90ac234d7438981cb80e70073a03b201dcc094a84d4026c8401808901a6f4264017f50ad413e8057b2405d0e9c8715039e8a799285c0641365b05f043a6868c16e941d792facd1960802849e4537a18a4189e101a43af23afd0ec2b2c54389838b80e340548039481cf00e9a0eae03b60397c1cec0719026c8102d0ac204790ee4a243c094a84480271250b80c8a066302bd22dd82d841005093c8a6f427206435686a33d2425801288121e053303e581f386702854e02a401468145c3493480d21d790ec28713038d01ca40e3211a63b930401424ea29b90be08cfe4eb68d19468840af642b1815a80bfa86361a2a8102d0e248714438b266450e2607150717031fc0e520eee0d2ba1cd80eea06814ee4a11340cc00469025ca1a2d0bc005d802f6a37791bbe8d3e035001ad81aec04a1429017d78200a1d790ec08761438981c600e34071b039481cc81d5c0eb603b601d580e321dc6081704790264077255ba4872a438981c540e4a0735039c01ce81cfc073d0928213583b7684e142dc813a825cc10050be0856002b0817f508168c7e038a2b7390e2a067105e701de4697c1005101e056b024481f2c0f9c0a6f5a0e8d08068529899428d1d6d8537a17c115ee8af642b00d0050bfa8533022a9dca8537acb150a906f56093c8a6f467f2313c2034875e475f23afd658a8713038a838b80a9007220394839b80e780736072f81dd43b9284cd047781128094a84e3422a8436cd5f4127914de85f0467f2cf910e2607220394839b80e781dc9596e2133411de05480252a112837aa0e5e4398a138d0bfa8715038d0190418de04d203b281dd8d96c127914de85f04397039f80eb2075c03af01d900ee604a542fea4018149e0c7e02690ccb95458747a663207ce0c86acf3465863e7a14dc8675028a01f2c14deb38142a281520145c3390438981c6c0e52073203a683ab81d6c076c0ee4accd108f83385471701ad91adc8d6f435ca39380e800d3e035001a880d4a045606ef01c280d8a06d3037201bd40e1214204200229b917be87c143d8074a9662cb2e6029d01429099c0613027722fdd09a0863a15fd0227c084a164e0802849e438901cb80ebc077303bc0102d094a85610224336f823e01f380f9607b066ff11b3080d19e18200a127914deb369438981c480e5c075e03b981de0081684a542b081120149e190d4537a4068200c1a6f4cf0a1514d32429bd0e360729039901d341d5c0eb603b60cb710a9c054502a4014680f828400424ea127914dc8fff07cf21f3166688e2e072f81295094c04a142968179408a22ac74a1aa34f81afc8d7f4360a37780e1406a0035101a94284086f4070701b501b6e07110d7d8cb9858041a574285210942b4c10050e2c0755075f8102d2034771a093c8a6f42f8233f90e5c0e7e03ac81d700ebc076403b9812950bfa90060340a293c09a40c6f0e8f2323d0a8a414a11de04794abf070b65cd06b646b7235bd0d728d3e035001a880d4a0dde038181c281c3e06f50384ada18200a12790be0848904878102d094a8561023c81118083884cb4306818202dd216c214de901a556207ead0a94cb16313232c5080d13be8a1924019080287754fd1a38b8105c4732086a11cf65b532d90f7d05ce21110a6e45efa19f955940668066702fdd19fe8bb70290abf382e704eb9960417496d2c19d40f62119b6587074a43a5a1c4c1c5c072e0395b2c097e48a6f83af23afd0ec28713071701c681c9e0e5f038cad8291fa85f083af24eb087e429bd0d3a07c5657f199d093d07cb187522b780c5207c9657327ea094307ce655f0b2e141a0a20c14dca2f708f30793d28408a7e5387319303c981df40f9007c203d80c86464bc07ca171201e500f8607cd05372c9e113bc0542029d01df81e9c85d4193a2a6691f1e87c40ba4a17080b282ee417908a5015278927506ef2377d0d4405d9126d0178462be0d3e035001bac516c326b06bb01f0164fc84425b870400424eaab1d094284830efc9f0d83bf0c9cc63ac0f4e56e10f8e87c7a1f100b84059816c98a65d506812215e0f0401424f2b7945bde049c5779ab92d11dc047803898102d0e5c0486094b048c14c60c9040f880a6e5929a150814fc07ca03e681661609c1f2817be867e5921a16506488864d032703fb93c9e9f2d03552917d1a7c05dc4a2311e63ed707cd1911324083e6b23e972182cb94ba42f7d645685f903fb2c8d014dcb236453f249382cc0a609784429b90a801f5412490922d0d648d3e035b01b8d25ccc87d0f880a6e540f8c89114fc059853671f5402cc29408537a13d05c82c74a1f9c2dfe4537229f80a800b2e5f2d042d02cc3216841f080e83e201f3590941001081ac64214dcb1e142a1013c013be045b022e0c8040f863206571221f295f943e390f2807ca13fe8afc87a74176408008bdf433f23ffc63280bde46ef2377d1a7c06a0034f01b8c0dd406fe06df81ba00dfa22f707c7a1f280bc231e40c71a1038103c0b0f45a7a18088b4c100117be84205f5307ca18ee2123045eea98c51072e2418ea8c7580f280f4e52e10f8e82ea2dd582ec8c6505068c7462a3a29be0800849d453722f7d1ffe318f17aa8c57c28408dde46efa34f80d4006b6035f01b8c0dd406fe0357036fc0e00070b18d121108088004590a710128531c685e50210020f8096a859042c9a14e00a60224e457f016040c7a86140342216e0195c123d02390b4e82002127517be9b0b045f2c63531c6845102070207809428b4f4587a18092a2c17087c7c16c8173c07c36301081e0b0b0a6e42a0314e86ef2377d0de28d3e035001a8c0d6c0d760356b13b837caa2746fb4b710537c4f543c941ec00f2607cd03e201f200f8407ca05372c581143e0a7e029c829dc62d6077e03be81e50623e859818b10af74f53c29bd09e8079403be81df81efcade8176ea3d3945ee849155a5077d62b50dcf4374234f80d400ddf529730fb03ca314f85c78a20c45ee312702ec82e3c17bca883141a29c383bf3126853721a6414ec053e02a1048854fbc0706470721c251a7c06a0035281ae81afc06b9189da1108561ac4da093a88be4d85811445bf0638e0800849d422c81108088004a14c71a20f825ac10014fbc1711045f26c2c08a41c51101d310114dd310e07c721764623eb12002cab11c82cab11d97120a6c87a7410b8bf64c45853640f4e4c3b87d50515e2f7a14de8a2f028d014645c4887c14c3b8b5b83e0429b914de8b3f1883a14685c48859862070a6e54d9016601e9cac0416b521a600d320a76029f015084fbc7d1a14de89de02a6013d009e40f7e43ca01df81efe8598176ea110c5bd00f4e517baab49171e62fe0802849e4537abf2060ac85c1185f01e4c61a284a3025201e900810040a03cda1e710b8605c903cea1e490a3429dd09eaa116053be10e6619cc332101cadc509432e2442e487c683e181f380f92077e03e681df40f8407ca03e323e390b920f4e57e5a10b56fdc29bd13bc0a9e02a3015240a9804f40279013d40f2607cd184481f200f8c85c302e481f240f84079403e701df414dc87c403e501f0c0efc07b007c723df91efe8f8f47a7216642d70ad8454ee810b41dbcadf7142b89cdd0e2607c04356a1d04147e06a304f7036b85be007c14296014402a1c31380f2807c642e1817240f9207c803e701df80b3227b443af23af90ec08713038a81c601cdc0743074701d080efa07c3182c83d390f840f8e4537245ed516e2dfa04f701f100f9407b007bf23dfd1f1e87c0542b89cdd4f780a3f0356a1f050d46052c02881712821683e3923663d3a6022842d03e701e4c6090303e42ea81e280f720fbf07e781fe41fee30401fbd051b03c181ed40fb807e003f081f8c0fbc859614082f22981829ed11f1c96b743ca01df81d7e8e2e072f810c45c480f4e42e9842088bdc1f340f900b2e180d81df46050ae24421887c683e101f280f2807c647c729ff5810c383d7b0410010862172a042f01e985020203a08008bdf42a90154c0f0c0fb703f4017d017de2f5c0fcb07c403e321e4c0f9a077d03e1011600b322ede14ac0b8900f920f8e453721f380f9407c303bf01e500f9007b007a72174c5fba862413da21d791d7c8ebf43b021d8523668713038a838b80e30071a039481cc80e940eae077701ce41cfe0779072f839d80eea0756038c842084e50bf6614dcafd707c7a9ec81efe89df532724cd05372a0b90bc20a76029f015000a8428b60b88af7985372277d2bfc970d23669ed20a3446ce5f7a864b03c701e880f7807e203f503fd80ffa07f042e32f7c97ca218780f8407cd03c981001093aafaf443b010f40940078b0787217197c341f2814dcaf9f42a101f205f4a1f1a107c059342dc21850feb417180f8807b017d0016654d4c16657ab41f100f9007b003e3217180b322f2117af8bc894924a5b852ee22fe5efc89de03e3217180f84079303e681001093aaf85443b010f40940078b02ccaf6a83e401f280b322f2103d801f105e44a55a5ea685c15ef705965edf2f780f8d0452117d29cf0801059903be81f280f9007c403c981ec00f9a07c217908bc89780434f80d3cbc8a4fbc22fa0bb2055802c2a36f91b7e8d3e035001c181bbe122144671221527906dc4bd5913c820f080e87ff8a6c00ae28620437caa6b86fb4bc8579141b99501c373a0f900b2e03e68bcb909180b8f179e0bd210f160fdf4218a94183be8bd110fbaa87c52832f21179fa10c40fca07b645ef294103f281ed94e4c1001093a84640232824f81e7e28850249a1ac90d688d3e035101c180de0979a0f262e24178b210b45e3e077d03e201f080f8c87ca179081ec0500610020d42a4d8524f0a6f42e301708501087de03cd83c3c1fbc28060fdb2f0d42e30a0210fbc079b07ef03f7c0fba0f0e5bfb07c403e501df40f842f010f8d08bf4230217642486044005ef2953967941ec0535629b01266829b90ab01e4f42ba215084466a9a256bf8dde867fa9fec5fbc2f7d0e520ede024da12710cfa867c423e011a4193e066405a7a16e10ab80acf17ef071248a7066455b9c8713033611af82e4a949856f0b9110b282ed803e5aed78b5b8f9e976a01ec40f9cbab608028a6f42f8219f91ffe0556055701fa50fd8869d16c987cb450ae223457160110c4bb886aa4355a1f990b820d3e035001b184b3c06c904d78b928319007d5467fab049197e05e4076fa17b50e2a05d8075785ae83e483ffc5d4e87cc4537a1a747cf43e790f860a6f47ff8ba6d0f9884f2142b83dfd446884430818259e87ff81f3114deae8b1734a287c2d580a2f028c8b89150e687c143e022e3c4468a85758710401424f219f9119c0468142b87dad08861f2d111a2b64c5c5805c1035521aad0f388d3e035001b184b3c06c904d78b92831900796467fab049197e05e4076fa17b50e2a05d807578b5f833f21df850e6a23456c98b8b050ae04430f96817040d5486ab47c7234f80d4011c0035b01af80d8c259e03648972c135e0f4e54c6263200b8a2d6c467fa247956e4b79424dc29b9147e1fad4c62218c40c646cae5c823e7a14dc85405beb16b70c86a29bd0d3a07b103e281f2c0f9c2e22171201df80f86079403e483d390ba8299256f40b7081f1e85c21f1d223442218b64c50ae1f2d03552a0d131a258f614de851a1e9d0a6e42460b839143e054003ca01df814deae13427903dfd53268b8f02e2816614c6cb83d0b820b8f12e08f8e82cc2bd383e481e505bfe07c314e721704171e05c503bf029bd5c0284f202cc2cfc87c7ab5e8c3bc166142bca2bd6bec17045bae1f1a0b329f0208f40cbf0a0927fc09430cbf023d29fd853721a600d320a76029f298483382dd88394a1cb50e26071a03af01dcc0ee48cb214dea9b2454f2dd38537a2a380a940a9e084127eac4fba073156ed87741196417c10c4c06280bfb2d7e4f7929e014df2da64afb0f5f42e887ab8f98294c838d81ca41d5c0eb633d10cfe438921c590e260e2e03b481dd4d5fc17f518fc760611be822a0a34a6ca08e2b5f214de869d45f90a6f467f250a8286411b309d505ad121100729439521cad0e260715071701ce80e820746076781d2c0ed604d90a1781a050a500c6f0a0629e68447257792bc849ac2366142a44d30bdf433f2b66017ee865415fd033bd0bda8cce2335067e5601219a00bc8207e19df0400424ea1c191c1e8709469f01a880d4a06aa035081ae4117e92430230277e8250c435d3bd8a50e14de84f3093a2d76869f06e68fc1067c8faa299485372148129d416616b3c33f91cfc07734dff20970231211850802849e44470223c204e102e55962883462b077d03c981df80f602abf4537229bd19fcacad476f23b7d0e260715039701d040ee6077803a203abc1dde2cf31692a13c013be174943e023dfd0a4a0cbf028c898745a6c2d45434102edc0d02abbd4336831fd65e419f95a5e0cff4383234f81b7c0dde037e0b4dc0bdaab0d4221011790b1caf860bd2aeaa19fc868c02f201a05577a8c6f02ec1375833f233f90d5486ad469f01a8c0e0c06f1067fa1a313f0c29bd0cfc8cfe4f27aa7643e5a06aa4355a1ab51a7c06a0035181a780d6c06c6036601c181aec06c906df81c000e160dae03e0232fc0a3225c1567d833fd0d1805e40340aaef5149c25d942ec098680c820c6f12e503df9531a3dfe176e2cc51573a603d1efe84420a4b0227ca97413e1675c1001093a9fcd0250a17b5089c16eb1bbd2cdd160ea793d3e5a06aa4356261151a7c06a2035b01af80e0c2c4543771ee38537229bd0cfc8cfe429e0277c2e92ac4547bfa34f80d740dde165da1ae50d4a070916628adc419feab0d03460aef50d0285d851550a6f467f21a08176e068142f6a19b418fe053402f00d2f824eab2e1176e7b9e093a849e4537a33f956e22b0d0250aaef5096005d80bbaabaa82002127514dc8a6f560909f7d145e2c3b429d014f00f8087c15622a34f80d5406b2035d0367c1bbc0dee037c81c284fdc2c6c15b88ad98561a2bbd55d52b1ec0942847e02288124955b8845e440f835f91afe86c042c001a800d4406a3069f81b500dca080e4285210942c842f7d1adc8d6f435ca1a800d4406a503698387c0dea0709160102fdd57201f013e130400424ea2f7d0cfc8bb702f6a7b900bca04a146b7235bd0d7286a0035101a940d5006f8035081bd40e122bfa05fbab124101cab090220011b408bc9f18424922c78163e0683030c228384ff4227c11fe056804cf8426834f01ad80e0c2c4045dbab02833f233fd56e22b6615c3aae783e021f053c9e8400424ea29b90d5486ab435621ab51a7c06a0035101a8c0d3c06b6035f01c181aec06b4037701bc4584216d9429007b8cbd9429b9176e05210f7227f8853721f011efc9e4f4221862fc147e1d214fd6a18c8da04a62d607c29bd197e05190cfb0400424eab02510ec087715e6078994418a0d00f6029c30fe40f8f83be81e4d5f9429b90cfc85ed45db833fd18ec0669029706908537219f90bd205e4067fa14840cac06300d09042e042f8af91080087b0040721a850d440d6f070785fb1176e05dc08f6176f82002ab480f60203a17be8fff05872491c2c2c1240123c1e4f435521aad1a7c06a01563a35d80bb85f5e55a422f73ed7067845ff867982f7237791a7c887a08bc86aa435621ab51a7c06a2035181ad00de2049545ef217b9176e05b502da2ad58200229b9562485ed4221037791bbe86f14f96a34f80d4006a3029e01a781aec06ad02552117908d47aa208008a6e433f23ffc19fe91a34383238391c1e8451069f01a800d4406aa0372037f80d421e4f422f2acd113be044002c0018f5101c85680b21089f047f8942d08bc849244fb013e80b060582181f0400424ea29b917be86b6035f01bcc0e0c04a14228814c03d782ac75444220393d880c76022002fdd08bc855d0262971d8537219f90bb805200f7221ae91aec8d3e035001c181bbea002093a8a6e433f2ac345624ab21469f01aa80d640d9f0f27a14e80a782b4d469fa1a850d4006a20372035bc1c1e04a1467fa11440d1aacd20800849d45efa19f9566411a34250a1a341adc8d6f435001a880d6006e4037a8acd1113e080e423681249090a8669050782fdd098a13f608bc85800b250400433f2114408bc844002c00203908fa143546bf21b010d4006a3070701b9419fe868d0b25049d45efa19f90d6c06be036d01b8c0e0c04a1467fa11440d1a1ebc02c9a18582b4c17b51bbc8d3e034f01ad9573c12750cfc85e502f2119f833f211b4088004924f8c2283c0d0627fa0800867e434f01ad855ce846b022107b911aec8d77435e21a800d4406a303558377c0da206e1022f217b50b1c089f0fe7a2c39101c84130341850082002127514dc84a142f287c350bda84400f96a20390a747bbe093a8a6e42f2017b50bb804a14228a53983730167481c48bdd0b30a20e17be867e43330333c19fe865017ef28d90d650bdf52ad867e834d0f9e824ea1ad849665c6a189e0c8e0321019100c4a889a41601f1b53890fff153c0aad50e2c8e2e03ba8a9e5200c1f320802849e4537a33f924d611b309d70127121100729439521c4c0e2a074103a301d640e66074407578a9e5151e2a89154781a050d2406911546216f50912090f02450102d094a89ef0280a1409083205a850130cfe434281a182d8c33f90d2406910b81040142f8233f90ac0056102fea102d09122a7a04f7814090cc205aa0340a1a482df419cd2a7ca990c86c15a854e4126b08d9812714490a8ce0be08712438ca66690e26071a02bb01ca41d5c0761024ca17f516ec06620b612a541501a49ad086a086f0389288bd239e07131262895e40e9a07661432015e50ac0894e08028a6f5514846cc3334049c4a150422020340729439521cad15ec8713038a838b80ac2074103ac81d700e88074b0205a15450912049e467f217a05458068143308952422361702080285f042b5015ac0bfa840b4331140a867f234b80d28170214de85f0467f249ad086a0578057701c490e2887164717a1c650e260715071701c600e34072903a181d280e720765072f81dd40e840761024ca7879091409ef0281219840cc4068142fea14d00d2c069426ff11b30ccd050a8203448ea08a418b82ddb0401424ca1271091229f4438981c800e86255008730401438901d040816841813e321d110e8a8715038d03b7c0eb00cf745bb85b08200a39bc0e7a04e24270a1064266c14693e041c8153b6a62a0e52a7d2438981d793da410010de686f5437b234f80d4406a50355035bc0d482959117f05980fda0a5a450687afa0b8aa04a165c11e612668a6e44160142042002377d0de092690faa01a800d4428b6035701ad141bc29b914fc7dae3d3e25380587a207c2394a20d4bcc29bd3e60a01a0db886dd469f01a880de0a6620de6a80e0deb113c14938a4b548ec2f7d0ab80bff0b4d207a448d0bdf42ac015c90ac80565110482fdd17fe944214de851a52ed059652970598141a08bf8328a54d85972930859727e283e501f340f260598141a8f7e822198bf87a7217147c7c1c810e428713038c01d780ee2435e463224b248bb049d435521ab51a7c06a3035b01bc417bca0e20bdd040054b3849d8fa3a93092c0a17511aec12753c9e9f2d035522f79513e17ba0d5486ad469f01a8c0de2848a0d6491c70d6928340921822fd08c08440040721138094286b6545b234f81bbc11ca17bd08ae097324eb3d5109de03e5029bd321a84f2027a01f200f8407b007bf23dfd499a9cde0ba09ffa0d6c070649ab07c814a223edc0fd011e6513307c2514f0cfe42e6907a83e4293a85ef217b90bb40bb64a9b0d6f037824ff820022f7d524a855202a983edc0fd00572436e2a27436ec2f790bdc85e4517106f3437aa34f80d440dde0707a5e58350a401d283c1f0948ac1001523a85744379a2adc1a7c24cb101d040045efa15d10ae68ab7055b02039159c2fde14dca8c8146e029b917be867e5473a18a80c56062c03ff21a680a2a20b01481083190d6a86a3036f28d882002a24c1abe06b603718a3c451ea86a2035a01b740ae485661267a191824ea1b800de0219c0b090400424ea2b7c0ab4059144072114c084204a1528a849585372a38550f41f72110d8955d4314a36914dc85400a1029369273c1ef50d34883a51a6a3464a341ad20ae685744200215680acc203a14dc8a76519b20b01261a34f80de6961e14dc8698034c814f80a84a2920cea28ae12df229b917be8fff02fd017c80bec07f35107215000a8420df1070a921c31041794926c9570200c1ad90d728d3e0352837780e1212210bdd1f6114dd0b3f12df22f7d0be4a1420cb80c6f0294068b85372a1e50a84883a0cfc8cff4b8881c191a7c930e0bb805e531a50d3e035101ad80e0c9f9e08008bdf42a90154c1f6e20ab0ae50d3e03590828d092a8d6e435001b905112080e50c8a4d482ad24f7833f233fd0bc888920f2284310f35069e4350a34f80d440dde06b78383d26ec1f7508621ea20a2aa18a0f8c87cd03e501f200f8807934b1307c83d4f0401472f2397d0e608715071701c601cfe0716073ba09c875fa94fcb8541c900e684d120cc406610c73285a0fe3079e03dc01fe00ff407fc5269a82183f741e941ebe9f72441d0a6e434c01a6414ec053e02a009f791ef4100114dc8bdf47ff888390a80054208f32837c0bf405f61070a18810df286fa46fb237dd1a7c06a0035101a8c0d6c06ae035601ad4440a2156101d124b435521ab51a7c06a3035b01c192bf42f7d0bc2056402f7237790de08d3e035101b980dd406dd0907216744a1486110ae70a6e453b014f80a8005420910a5c440e0c8709469f01a940d6406b9024aa9f9824b41a790d428d3e0351037781ade0e0f49ab08f612bf05c605c787aa93e909f2d0a949f5a0860085e101d1b0b101d0cff42f205ed93e927cb82e9a5c3822218738318019543424333d036c12750d5486ad53ef234f80d4606b6037881285096817b617be8fff0311217c4311c29b9088a0522095506f049ab0400424ea89a844ae1286499a88660d028c6f4bb7141f21af27ba14dd0a6f476f21dc10e260e2e039701d2cfd2429bd151c10824fd593c48394a1cb50e26071a03af01dcc0ee4446226a2049b4244843f0222c44620802882e0417812650a02848a13df05c602e48170c0efc9ece0ce0048a0a1b06aa4356a34f80d46070606d716ca88e885f083e4279b8a0f8435d49e413c4076f23b7d0ee09082038981c541c5c0725039d039f80ea0077303bc039bc0ea20763077781d2c0ea698ee0be0a6fb4627018900bfa875e475f23afd0ec08761438981c541c5c0718038d01ca40e640e6e039e01d0c0e940eae076f03bb80e720e7f074701d680ef20e5f073b01dd40e840756038c83e391e9c849e4537a33f9210411b352ee89ca009b2208f13a9228f80a88275d4ba4a14a0149e06814252a3e3d0cda0bce0487833dd093285ac16fd0a6e47bfa3e3d3c3c09ee03e029bf80f828510029609cd510cc29b914de8551429589cd013dc27310ba483e3d0f600f7f47bf21f01147e2737435521ab51a7c06a30383036b824420543428801f050ce0048a0a1d08bf422812298b8b0a6e865f811e84a9233de0802a5c50205a1334109e04e1424ca18e011de5bfa093c8a6f467f29c740aa28534029981a05094a8bbe0477a6fd8200a127914de8cfe42a2077980816882e020c012654e120b3e02d822d7919ec0d0f0b9d81a05094a8c7f411d049e4537a33f94c60090f024501360094a84d6029488950340c122929ec10053bd4257e0bd026e743af23afd0ec2a4044389838b80e34072903a90397c0e3226e803d5a1fc9210418874fbf25e78a0f8f8f92f783e3d278826364841093c84cac2665088c23b791dbe877043b924d450e260715071701c683efc073a03a081d400eb20ecf03bc01c8c0e660e6f039e81d100e900751075781d8c1dde074b03a981cb409b2057d135ea97d47c74127914de85f0467f217a01f1ca5c142ce29a0c4d228544134f0323d2e8a26a00b6f81a050c8085de0294833780c341f810252a1124121e058b45bfa16ac24cc1005105e132a0be08cfe52c121a240b12063502c4023bc0d0285fd424ca2d790b744902093c8a6f467f215454d0a0681434b014d4191e84a542c4816292aec17780cb8891e14de85f0467f218e0191ea67702a8a13854b8a06960266a17f03204127914de85f0467f214a0149e06814252a19b40d2a063e0b6fa243c0bfa89bf030702df93bb812660ee68774438981c540e520ede03b40621d0cfa867c4fbf08db519bc066d083113b0932821dcd0e260ede086b8f8e910c0a6f888c23b791dbe877049a8a1c4c0e2a0e2e0fbf01c940e740e7e03a801de01cde075103b183bbc0e96075307c7217a04b82a63002ce2136130b41ead4b8290d743b8238b80ea69862093c8a6f467f298950a880534029981a05094a865c06379346824f229bd19fc85514527814a0094a9eed0d03049e4537a1510f57462ec11ee16c60bd004584bcf04014537a17c119fca604432085d144bec8c7e063f817f50d028562052701778183c9de7420c84ca8537a17c119fc8c8f431a831b80bfa8681466f014d01a5ea09a4b7c82f3822b4773c2f8429bd197e1e1e423d094dc0a8862d60e24871648e001c4c1c5c07f2476f01dd488c415f82ce448840cfc8bde42f721768894417840ac805ee481305908fbf11b38fba867e8537a973433f4127514dc867e4341033fd0bc805ed42ec017700d1684a1451f1eeb8341014a0e6a4123112fc29bd4140a0a742a2014c4f5541005082c824209185bce0f865bce0f92259d4216a5bd88f3220e853721f0c0f9407c403d801e4c0f8407c803e681df4497e24041131012f02e920f7e42cc019290c928443111a25cd90d548ede469f01c4c0e0c07730910840841efe84522d4907c3125f88988469a06494b9b24f782336059803e501f100f2607c203e401f340efa07c647a725d24086205c90c2ba22592738930d17bc85ee469f1ff888b50cfe8537a146926341660be6c1bc526ec29bd098005d212b20462838b27d89035c10050ba42564023121185111e256c4215810a408a81bf515ef0401424f229bd0816a55f5035a12d80a9c62461c9e87284389838b80e2489f6080290ab093d08ef12bf082f09990652032a033fd0cca2fde17be8c3f061f0bf7824f233f91a5c04b80a6d082f0a0904d3143d18d11bbd049d433f217880bc6467e14de855142812142c4f7c127514dc894f05db014900a4092ea1c5c0e7609b1073907470823c28642ed8255414c025ac48f853741005093c8a6f42e9832fc08f411c0033ea3b791dbe8772438981c540e34072e03aa01d101d5e072d084101265121c048a024401295167c040b4293062ec2d8434f80d4406b6038301bc126ec1ad10d4406f002ee0bde9287049d9119a446927c41ad80dd42508094308ff0a13056402f08b6e847f2268834f21a851a7c06a206ef0383c17bca4d70bdd0e0f05ef217b9093a867e42f10178c8f441561260410010d640dbe024b2207c2c341da50ed68713071701dcc0ee005d02231049d4230222fd10fc92ce17be8dde4378234f80d44069e036e882480ae8855917ef049d433f24884fc9c1bd53f3886a230e9049d4898067e8910985982108591824ea19f90bac0bae0bd721ca11069334835525ead10ac10010d5406dc045fa10882b9c1751260c1c652016919a0d6406dc418b126b469b05d90b4d2404113101925202e97ed2e6d0658169f049d42f082cb80bd6933445db01144250c926c0fea87bd07ff05c44244287064384a34f80d4a06aa0359037780d721f4d07afa2e7c1fde85e10597017ad117e8451249b0bdf45cf0175049068bf603fa21eb91fdc9f5448c1049d434f21a851a7c06a20359035bd23ac1001092c84954237122b837ca37dd1a7c06a34451049d4b88848850e0c8709469f01a940d640dde035c891c51edc87a647b7a1259092a88fe023604a182002127548d08496424aa7d340fe48480047f227083d5a91803d641c490e2c8713071701da40eea48920bb2059502f085eb82002127514dea41e5227090fd08c8093e079f81e840f4a9221428d01c1941181e46093a8a6f449f81e2c0f1a078843c8248850a340519038323bdd0f008d3e046f208b83e101ec0485607ca0537a90d5145e051911ba21f351bac3ff81ebe97110910a1c190e128d3e035281ac80d7289ee14de851a051701fd51ffc07fe07db248852db207064384a34f80d4a9046481e07f543f201e400f4a0ffe03ff048850e0c8709469f01a940d540dde035ca3db91a8a8d7446d823f4120208f6108c6077a03cc01e800f46900e469633fa244287064384a34f80d4a06aa06ef01ae447ee23f811ed87ab859711e68935a8f6c3ce41834266c1001093a843a077b01df00f08078c078f05c44244287064384a34f80d4a06aa035c82cb808c088bf444f81144440c203a08c0887f02209ed182ec816603f9a17ae24d623af476f21dc10e260e2e03b981dac0c92864a480b818e820420c5f02cc08edc0f6023bc03c988f0c46208ef60fe887ae4faa017643e8685e50bd711e624eb0400424ea10f40f10a2381dfd049d433f214781f3e87d14925a11482e8e273e0cfa867c464f8199046da8769438981dcc2230232c118e88e584740878203da238d82002127546fc87b011c6a21d810ee078b03c685b6422ec1001093a84640232811981e5c87954284a5cb44ff48df50d3c8d3e035901f0846fca38403d701eb4b88c12550902047e07f701fd82e501f5a0fb28dd20f8407ca03e681f011e9c87c14910a49a918ac5b6513741f4d0fb407d847a7a23782442926a092d23500be1051b03c181e141e5e079903da81f840fc60fbe4910a5c4424d607064384a7d683d4c17c10e2487195117a1c4c0e340769076f01d840c92867d51a7067c83e1a34d8324a19290c327cc619fca33f43af23afd0e260e2e03b483b780eea06494325219f50cf88d0e209305f0519421c4c0ee6233443b821dc51c5c071803b583a7c8b4419f50cf8907b1197a5be8324c17c10af8a32115ef05f0467f219f5463e19f20be0874d076f015f115ee867d433e218300c3617f6197c065d218d05f0467f219b819be433e167e190d43e201f09188c1001092c84954236a08d83e5230f8c5b07d282002127514dea2fa42318119008ca0ef6079783cf80f4207a54910a17440e0c8d3e0359012500f22851a115116f39157210b445ea3e7a0800842e456f05d103e481001093aa2e2421d021dc0878077a03c181e34457e12214383238391a7c06a0036401b3514741f0c0802a2d91131019252e6ca29d420481029156c29bd0a340a2f028c81f3408008bdf4910a5c440e0c8e0e4384a34f80d4006a503590367c1bfe0d7e035c88b01098204c302fa85cdc3d948af47a741da53bd68a06080087c143e028ad8092888ff042f880e820021275091a046d0235820390942841e286b07cd454312161131019252e6c8ede43b8a1c4c0e30074c03af03a7d133c4858935c48850e0c8d3e0355229382f823b790ee28713038c01d300ebc0e9f057ba4ed1131c1001093aa26f443b021dc22ec33f90c92864a431d0317c139e225e077fa3bf918fe0c6f031b07da8340c1da50ed68713071701d781d3c89a60800849d4537a820c092a849647d7214581f6c88ff023f0824c40741ec044d88598248705980f751ed1847f04958917040182f18b6f82f822bdd2306123a030d056e883584f2922aa82f644405bce0800849d443b010f04dbc1ce00eb2077844ad046a24570bce0245942d863f84ec873701d0c099814120bc81a42086a473e093a8a6e433f212d00a6016e40bd914140e890c6e0d170bdf433f219e50cf48653032882fdd0de686f5469f01a881bbc0e0f08c205ec82ec8110c0b301f5602cc124b82ec82cbc5ef41ce81cfc76ae0e248719438981c680ed20761080d064a835b01ad4fa6c831c2f844725100c19f90e0c0e1e03480cff83d881e5093ac1b980dd4059d16df06f3505706f5822908bf8270a13a42a8c39d826cc1aa90d5a8d3e035181ad80de2121d0bdd20ab4403049d42f0817944126480e17be867e4327059e843f04a18200212594394081f08bd0a6e45efa3ffc421ca17102b9218484370a1c510f3a1aa90d5886ad4f8da34f80d4406a3028a81c181bec06f1031022f790bdc85f202f991ec82002127514dca1db453f022fd08c0881f043f01285096204b3309121d910e7845e820021275103e087e024b212850d6886a20378017942f7487290d6886a2037802c782f741275092c84954235012c4250c100114dc86b6469f01aa80d640dde02f7286e514fc0496440fa01c858f08bf853722f7d1ffe21a5435521ab10d5a9f1b469f01a880d46051506fb01bc40c408bde42f7217c80be67fe2093aa19b435921ad11a7c06a2035b01bc017bc92550bdd0400453722f7d431c85f510c8a29f83f6808bf4211080e8200282c0416412560800a1821058012550848080e43dd03ddc284086f04351037d90a84100114dc8fff053f014543f6808bf42302188108440442037ca2039426a0d3e03dd03ddcffd4100114dc8bdf430002b7c4240055802ad085291bbc8ddf4378234f80d4006a2034f01ad80d5c06b406fb08540101ca156453f022fd08c08442426b0400424ea1259092aa08302109eb185efa3ffc0f740f7702fc0818831041001093a8a6e45ef217b90b0405dc02302117914fc04b31058012850d6c8d3e0359012550842080e43dd03ddca1041001093a8a6e45efa3ffc1bbc86f0469f01a880d6c06b406fb01285089c04b10407212550bf005150c410bde508805ee853722f7d0d5486ac4356a7c6d1a7c06a20351814540de2120e45ef217b90bec0bee3ff10bb602ed1fd382b9a15d10f6004004537215600ab420fb1073229f8416020c6440721ad1084406a2022f21bc00b042f7a08008a6e435521aad0d5886ad4f8da34f80d4006a203518144c0d3c06ae035a01bc4101c8bde42120177008ea124e08009fb4045fa833823042ed88154166441b4869e4350a34f80d440d6f242104005066a1ad10d6a86a2035181ab00dbc08bf4230215cd0ae8842241630496424aa48550d5886a2036ea0c5905e85fd9061815cd416c15d20db886dd469f01a880d6c06f04143075e475fa1c4c1c5c076903ba8401832441001092c84954209010904074104040741a790d428d3e0351035bd051c1b7523fe06a2037805ee824f229bd0e5c1d82414106b206ef081f45ef410050e24073a073f0102d09b05be60e740e7e026c04ed824f229bd097c097f094b046a0943040045979fba841784e0903f840184b70d2f847f880e869f01ac824b429b90a4005dc022204aa86ef27f791a7c1bce092c9ec4092b0a6e428a8f4e821404d583290cff88f885ee8381a7ff4382419f90bb20bde46ef21bc11a7c06a2038301c100cf2867a43328194467fc1784159e2dba0e248716438ca1c4c1c5c071a03b481dd40ec2405e0800849d453722f7d0cfca04042018101010ec0877022f21aa90d5686ac4356a34f80d4006a2035181bcc0e0c0700036e81c100de21fb605ef217b917ee85d905db830f819fe868e4037040045efa8019080a0406101c880d82f742f7d40580bde46ef21bc11a7c06a2037981b743f6c0bf7461f015942b9c2f7d0cfc8bb7100a215640b042024461f200a85efa80680ae6856505fba1bcd1a7c06aa058f045e8ff00679853721b753f8c86a2053f01ab0230419f9401c0574436e234f80e0c44a217be867e461f030fc17ee86f543510383c8944100117be9f9c0ffb215480aa60572436e21b751a7c06a2037802f790bdc85dc05db9fd3853722f7d0f601fde05ef217b90bb205dc05db87f4d1a7c06dc06ff81c0c3f6c0bf7461f015d10ae6855a030b07f1519dc85140cb5040045efa37790de08d3e035101a780dba7ef60cfc8fff0346863d824ea19f90d6c0706225d049d492311cb824ea1181117e8442025984a185ef246942f747e3c33f4100117be8ace030b020390cf2869e469f07038fdb02fdd187c057342ba22b380ab4203a0ab20c3f0ae9069e4350a34f80d4406aa06ef035bc8e14492d08867dee14de875e475fa1c4c1c5c074a072f842082a8c1dcd0eec8713038d01ca40e6210820933049d433f21bcd0dea8d3e0351037781ade0e0f05ef217b90bb80bb7225d06dc436ea1b791a7c06a2035181c180de0070505ef217b90cf28bb723091ef00e8d04014417010602d8c100508660436081706aa4355a34f80d4006c60364936e85ef217b9176e44a214dc869a02a103d7d0fc80ffe03ff18578f96942082f821dcd0eea8713071701da41d7e101b0c93172e200d0a76029f0150824429711038321c251a7c06a5035901ae4fa6c1aad20622c3a1bbc86f0469f01a880d3c06b6035a01001093a8496424aa11b008dc7b0208a277b608c0844002211ed18f9fa1ee81eee18570f4d049d4f27a1aa90d568d3e035001ad81aec04a14221012a90f94046c03d71750830485fd8537a49ad0a3445160800849d46ef21bc51a7c06a3034f01ad80d5a0460445fa110008840451044f812850f680fb7101d06ad4bca81a8cb95c12753e1a04a1435b234f80d540dbe06ef01179161c858e0bdb05e50228817b5265e117a0d4c06aa022f21144201e846d02628157420ac100108b4044002c00403d101c85e5034f234fd1a7c06a006ef036d80dc8142042c8217142b4c1c4c76f4114c08fa5c6a179c0c7f253505300a87044008c105b142930bbf82f6a17940942846b2faf049d4537219f90a7c05380290814800942844e0f69833fd0bcc05ee425aa11f40906172e0f5c847d286b0400424ea19f919fe9711038321c25101c8d3e035281aa80d72193c117f0400424ea11b408d6080e423e84a1824b2485424ac127514dc867e48f601770176e04a1467fa14c008fa12d63d583d3a08bc894e08eb0bb70d09053102999eab82e50f9e8252a27bc11ec140a113e203a0f84077d03e201e4c0f9407b003e685d40f27c29b90ca405210d090a6e4537a17c119fc9e4d0340a1a300a681e1e0efc2287c145c092f028d076b5183e05fc09202198c0bc005b142ec079c50a820542029e017b51bbc8ddf469f01a800de60706038581ec017be867e43e101f100f900f9e43e501f349be429b93cd487b403dc01ef50d3404bc3c8107c80537212f03cb6849d4537219f90a38051d03f221a680bda8543437921a946d7c29b93c808699034d014f80f2007fe03f581e941ffc0fb64b6c822fd113e618e093c8a6f42f8233f90c6806880687031bc0bfa85b1426c023bc3b0476d60800849d4537a2f7d0be08cfe4340a14d03c3c1df84517024bc0a341dad42fe049010cc605e002d8a17600bda8ddf4378a1a800d460dbf0356822fd10ee07b00f0fa15480aa816120f26785e093c8a6f428c011e80aa2849942931127820021275093c8a6f42f8277e1145c092f0ed6a17f02480866302f002f380b6284a542ec012980bda8dde4378a34f80d46069e035b01ab4094288bf4230211380880203a14de85f042a8a77c50c1206360ba0852a82f8217f50c7284de3b6b089f30a916ad0eeb07130e250416024ca213c205c15f42c5c100514de8cfe42140213830b884eb463f813610a501a060b52162e14de8cfe439701dcc210412574340a1cad0a680e2e03a58551838d0776880da33f90c6a0c8f463f934982b69bd78537a12690a9a12620ac20479057b215f109309daa08c5a2dd80b608b5e45df06638277213b108ac84d84487818d8dfbc12790be084ec4276a187008ac896f048785c08cc88135809b013b2093c85f0423c8126116ec118642d822d790c1a04ae2ddf04014537a50c833b40401424f229bd0be08cfe438901cb80ee6040b48410495d0ac20479089301ca90e568af6438a838b80ad40eaf03a5817f5319c8c7f085d0681829984a58537a33f90bd0072903b301da43860049a492ba126d191e863942d583979097a0680038a81d680eba0bcf0b7d0a6f42f8233f90e9a874e474fa62650e260715038c015340a9c054502a4028b80e240725039701cd40e70073a073f01d640ebc076d03b981de00e380eef0396075150ad604890dfaa115437ae10db02fea1a050c6862920802849e4205a158408f20498448781158094a9d38426c269900890107209d696e22ded0a6f499821d353132871302a701d789db429b90afc07c0428a01f3408009b7d42010103008801bba03e4864353a3e1f1a14dc8a3f31891d081e9d0401424f217c119fc85e802b0017f518fc061d4277219c4085204550340a2f3c094a8c6f02df22ef8191e85aa09b6876a8200a29bd0be0867e467f27345085a0435023021f0c0f8a07cb03e701ec431128f7f43bf01e5008169c51035521aad0d5a84f2038921c590e328f7e469f01a800d460713071701c680de6070606df81bc40ed20eee03ba81d8430e410060647a31fc18fc068142fea1a080a500660067fa1a2d0bc84ebe0f280401424f229bd0be08cfe43e181f140f9607ce03d883e3d31128f7f43bf013c838a20f7e4e298102d33c28712438a21c590e32854d02a7015140a900713038a838b80e340729039901d340ea40eae03b101da41ddc0726039b039fc0eb40779072f81dd40ec213b44e40a243c125c04a5422b0722015ec8aaf02b0017f518fc0c8f4276a317c18de09be0340a257d248085d802f0017b5223a2c3e0be0856a02ba82dd80bfa99ef430685b08200212790be08cfe47ff8126111de04a54258071790ac6056a0d2ba17f5332299ef4226817f80c6c0c7f0306812e50d0285e0034101a2d0bb005ed46efa61510d40081e06df81bf40c662c3e093c85f0457b215800b5605fd45bfa16f918fc061c04b784ee8244815ace2341001093a8a6e451f8631009881863445f262ac081c0451316905f0467f27084236618990a1902bd90ac005fd4269031f838608713038f01cb80ec807730216242080c3a845508291ac0867f21ca40ed21257424d2323d1cbc873142d5831bc0e2a071a03ad01dd836582dfe093c8a6f42f8215340a9c054502a4028b837aa1bec0dfa82bd90ac005fd463f06f5d089a08be435521aad1a7c06a0037981c181b7e1bfd438981ca40ed204984647a23bc30e484a543bb21c68398c12790e5c07730252a61c811de0c8f4a098498824f21d351d3e8713038c01cb80e5804a54477849882f82115437ae05fd42b0018d815ec874d43a723a7d0e260715038c01cb80e6a075903b681dcc1dde072c086d98a48269031f8c664127919fc875e475f23afd0e260715071701c880e520e6e039e01d340eb40e5f03ba8126115ec88ef02b0016ac094a844a0266816f909c68bce357d0401424f229bd0be08cfe47a721f24321a87c64627818940f8607c503e581f380f620f8f4c44a3dfd0efc079402fea1d791d7c8ebf43b0a1c4c0e2a0e2e038d01ca40e9a0eee039b01d680edc0e5f03ba81c642104100609358102d2366848902b581520145c049844778129508aa10db033a01a0516fe85ac02d5816a40af486450d1704004dbd0638cc684107436108676032a01948363a1b400c86a6cb80f8c87c907a72100108028a6e4537a1e500f8607c503e581f380f620f8f4c44a3dfd0efc0f7e42790227c365699e1441f010800a9a054e02a281520145c1a5743e0a1c4c0e24075e03b981de008169a6402b0811e434de843e0d85a1aa92db28d3e029c013e40da41426093a8a6e433f2110c147e1b0b435521ab51a7c06a3035b01c181b5c06f1067fa150d1a3e053020fb042d3657061d4338868185efa19f9113e08bf4355234f80dc606f3038302fdd19fe856802f2031d82c9c3d390f92190d4d8921f190f8a07cb03e701ec40efc0794239f0a6e4d7e2110c147e1b0b4b6c864dc3e34100108c0841e117d04004cca210b4107c041e0210020fc33701ac547a721f24321a87c303e323df90802849e4537a17c119fc8c4f031281f140f9607ce03d883e3d31128f7f43bf01e500bfa875e475f23afd0ec291b3438981c541c5c071a02a6815380a8a0548039481cc81d5c076c03bc8397c0eea07190205a158408f204984487812950890095f45df0198c0d0285b0463f82ddc841c1f190f92190d43e186af47a7419c4191e8c6f0d030401424ea127914de8cfe43ca066e00f8a07cb03e701ec41f1e988947bfa1df81efc84f10cf0a15340a9c054502a4028b80f829a57438981c480e5c075e03b981de00816847902b08699034de843e0224022f9094a86aa4355a1ab10d5a84b00487834f80d4006a20351812610d6c06be06cf01b480dc60706035701b400db00dbf038581c100de2072b4250a64cc320a055e0717017702db2876b0587a1a0818be0681463f8c8f82f8210710e38871d438a838b80e9c073e057b2138d0ad440ce0be08cfe4264017f50ad40c7e09f40323d18de04dd0340a5bd9179c490208028cfe438d81ca40e640e6e03a681d481d5c0eb603b101da40ed80eee0d0c268f40816847902b08132009308af645bb016c116bc8d0f0cc705f0438a21c590e328715071701c680e6c0e5f03ba81d84345c856102640492057b412790be08cfe4266a17f00c6c060d0cc8a18e818fe06814345a1760177c04a54b7f2243c09d404b942f00164d204c17b60802849e467f23ffc33d0040b438a21c590e328715071701c680e4c0e7f03bc8397c0eea07610cf7a307c18fc0c8f463781a050d18124042f002f3808ac04a54276a23bc137c095f42ec017b51bbc8d3e037181bf80c7a164e0be08cfe42fea66450c6c19b92e0506600d03047902b08107109308af6422402dd88c34100514de942a08d9850c8277c99ce438981ca41d5c0eb6092ba42c91cbe897e071701c580eaa138b0817040142f8233f90e24072e03b98102d2104125742b0844980e548af6438a815a80ec605fd4264018d8183c8c8f4330188a8537219f908860a3f045f21aa90d5686ad469f01a800d4606b6036301b8c0e0c0d76036101b241b7e070b06d7026bc319012d702a1a33fd1a3c164e0938849b44779127838921c590e260e2e03948397c92bc2f7d327685f1330d05f0438921c590e328713071701c680ed2077503b0840189f04227c0ad0198144cf86514cae429b9113e0568045fa1aa90d5686ad469f01a800d4606b6035f01b181b3c06e3038301ab80d8406c9036801b601b7e070b0378826bc09ec195f42632110c147e135a04dba17b515fe164214dc98ed429004fe824ea29b9117e86aa4355a1ab51a7c06a003518353c0d6c06be038301b080da00dae021326430098c04a14290013f90a0c150e14dc8a3f0925a1aad2db286a005db818c80e161a12089c1286325a8d3e03550227c45fc1f0c0f92077e03ca19178537219f90a70052102852333867fc2f7d0d6c06be06cf01b8c0de6070605fba227c117e86ab435621ab50d4006a2035181ab80da00dbf038581c100de2641614de87c503e581f380f62188943e0a473c20348a2e23670fff0f990a6e433f214b409040543425aa1484896c12750cfc98f20677a63e0094285e502f6a2edc19fe868d0667013d8c6e429b90cfc85dc0290017b5248444a217be860105ff0180031bc049d45372128508e605e504ffa140109ec8538024104b58200220390864869e469f06a982ee01108587c1001093a8a6e4250a11cc0bca09fe42c9a14e0084850d609428d3e0d6d080e4ba318638647a18d0853c10b109dc8e3f471707408537218c80a4626de0b562dfe080086aa4c3fa34f809885e9e08a414600a3a234f8b52410050834041b0a090452314b04522ac1045226d709ef0a0504a142ee012a90d7486bc469f01a8c0d8c06ca30eb06b6435c234f80d4606c806c798758a24950c824f233f90d028674033001a2d177c04a54487812610b522dfe0e9a8e9f438981c600e24072e039604208c43c1c490e2c8713071701ca41cbe108209370c7f0d030f8e45c70f9e8200a12790936849c448781224094a8476081706aa4355a34f80d4006c603649875851f85b6445f43d39171e3e3a135e26da1c1e488608e012aa17be85f0433f233f918be0c6f031b01a050bfa868c060f833fd17ee8bb702ae8b0f82002127508c088bf42200110808a2402a0802884e021404ee85ef247b02f7429b90a8011df24430400424ea37790de28d3e035181a780d6c06ad04072128510fc11820bdc849349a286f082002127514dc867e4c1201f190b9204310c12a2edc0bb817ae42a0060b11a7c069e035b01c18101c84a1467fa11000bcc0460499785ee824ea1aa81bbc0460445fa17b9088060623042127615bc17d50bf6180f8c0ba34f80d540dde0230222fd0bd684400221012cc807c10010d3c070604072488408800bde49978460824ea60082ea886aa4356a34f80d4606b6038301bc40942922102f285ed8200229b90cfc8442023021aa90d5686ad469f01a800d46069e0383035d80de2080e4910811a80bda84aa4292112888710ede8200229b90cfc885f040721a790d428d3e035101ae81bbc0e0f091082f790bda891f02f20179419fe900f42920110825541c4c3a6c29bd0bb005d905db817701f1c97ca434e97a58230222fd08804fd20800849d4537a5e982ebe85c102f4817282f46976f07cf2287c2ea88519051781aa90d5887c043e0a34f80d44069e035b01ad0101c84a14236811f824945ea50d549795469f01c18910c10012f3c12760d3c203a2d6e0f9e42e5175f8bc8a5d7d0b8a05ca0a8d8f8f8230222fd0880080e4807a1a7909620d3e035904958356a49c40d4606f10bdd049d424f229bd0cfc8cfe4bafa17140bd205ca07c7a3e7921ae93c4076f23b7d0e26071503b983bbc2ede17544355234f80d6c07060250a33fd0960068c0252a1a05149e065c0637868b8200229b90cfc885f024702039201e8d3f4350a11440d4006a206bf0383c096a853019ff04004ba805d5110be080e434f21a851a7c06a206ef0383cba541181117e84400228900f835521ab51a7c06a3038301bc42442508214dc84f01efd10300d9916ea0d5505f0467f219780cb84046093c8a6f4b9d816c5095a04ab0aa3049e4537a12b012bc1546195e13fa19fc867d433e243050cb80693075fa1a051c5c1dd60da48d3e1b3f06f117bd0430042f87aa824ea29b90cfc86a14351035bc1c1e04a1467fa14800a5c5c46082a86ab43500d4e824ea1ad80d7c1435094306ad4b6ca1a8c0d320dae0a870a6e434f21a851a7c06a2036a8383cb65410051d7c8761438a81c681cfe07190b7c840b82f401929183c85600b390722073701cf008945b3a24541dae080284ed421504ec8392839f808ac13b62dd016f0478f96a983e596ec820e216b44afc5124a1041df8b5c420391a7c1a7a16ec2bda14de8a9e03bf16c98a0385fd867fa44706ef431f826b418e40c7c323e0be08c8f431f017f50cbc0562183d0a6e433f21aa90d5a8d3e035181c181b5c1221067fa14b82a1c17c109c084e2430584cd8910854382f8233f92d5213de084121cb91cbe87314389838b80e340769075f81dd82198862e062f0c8f88bd932387ff81f310c521f1a093c849b424e21220121c08ef08d704a587170ebf8537a14687cf440bc3af417c119fc8c9e07af24f7833ec1001093a8a6e45efa19f90d3c0d5f035b01af80d8806cc037181bcc1bde07020383038782c988ddf437921a800d4a0d760364836fc0e00070b06d78596c2cde04a14291012a92cee0cff42f20297c0c78069042a1a164d09d08616021281414268c2f7d0c6404dc4587a1a1109f8060602d286598200229b917be867e42f282978286a965e067fa148c0c6404dc4587a104c0c0c080e4212141185efa18f02c9e1a42093a8bdf433f22edc0bb8137408f6033fd0942863c0348250d50b2684e842db1561824ea19f92840963d0b13217840bda8bb702ee04dd019fe84a1431e01a410b6650d6093a867e42ec817b50bca05e40250a33fd26f406320b14a1a8c0dc20b0f42d18168809548684435ea1a9438741af00e1a134f09550400424ea29b90cfc95ca452f014e00a72052c052f84dd00942866a067fa17b50c6415db0587a2c390b18058d0af1857992c0c8402023502078090a04aa4249235d90d401ace08008bdf47ff820392bde15f803422181017ee855e430c21b610c4686a00df50bdf438621c350d4406a3036c81b280abc860609b90bdf427282678136e8bf74365218100d46070d0d09159b42e5a1a80376c100117be857002ac8156817ee880e44cf0618820022f7d0dc086e1437121a880d4606a5036181af00e1a06cb025521a1109b88605027e15a682002127514dc8bdf433f255b0094285dc0291017b50bc80cff4319056402b3686a0036b01bb40a8685cb4ad2a1b810dc286e2435101a8c0d4a06c3035e01c340d9604aa4342213710c0a09f70208898e820022f7d161e8b0e42ac815680b1a0bf744072267827441ab81aec06c906df81c2c095484dc4587a1a11082804fc08e90a6e4abd012a91aec8d77435e21af50d4006a2035181a940dac0701036501b840e1c0543426e22c3d0d08851306070659853722f7d0920046a02358150d0dac86a0036101b240e1604dc4342218144c742f7d0cfc85e50a1aa17b5176e0cff431e01a4109d085934284152f824ea2f7d0cfc94490a30050812a181474469f01a780d6c06be036301b300dc606f3038101c181c3c14e2045f21aad0d5886ad435001a880d460d760364836fc0e00070b0377036b80b96952e4a4b05244094285e50a1aa17b508fc0bb7067fa18f00d2084e842c9a30bc335c1001093a8a6e4537a26b829188a5e029c04dd0094284aa4234811a808d6080e420e8547109e83dfa2a34941f1f3d04014537a3e790f808f7e486ba47000a4a0cbf076fa102d0e2a098f03a2050482002127514dc8bdf433f21728296814df42200110829c48d3e035481aa80e1408bf4219220fc107c14e50250a35b91ade86b8435ca1a800d4406a3035281b340dea0d8f0384826b809cc89ce429c0297c26e84df614dc85e5052f13df834f01ad80d7c52020800849d453722f7d0cfc88be435521aad0d588d3e035001a880d3c06b6036301b300de6070606bb036fc0e16070404d70523114bc0538029c8297c26e804a14255233fd24840bf7463b82739133c0c2e03098203919de841203418b0f82002127517be867e4221822f90d5486ab469f01a800d6c06be036601b680dc60706070f035d80d8406c906df81c2c25ae05ed45db8177026e80cff4250a18f096ec29b90bb813434291012402554127514dc8a5e029c84d0c250c2f7d0cfc943444e7a18540c780bf7467fa18c0176e05ed42c68b0e82002127514dc8443022001108101c84a142f282978096a842328690400424ea29b90d5406ec045fa22f90b96848e022001108085c080e469fa1a850d4006a206bf035bc286e128608008a6e453b048850e0c8e0e4707a1c211a7c06a0035101a8c0d5406cd03508363c117e88be422181100135c080e441f84e682002127514dc8dde4378a34f80d46069e035b01af80d5a08bf445f211000884080e4250a20f80bca0a5e096b05e5096b06c6036613cb8537a15402110401a0914509a285029be14de86720299141083a6a430c996c31bc0a50138a14de86720299014350aa2852513dd12050bdd0cfe43af23afd20ee8713071703b780eea067c433ea19b4820c1c5439541cad1c5c1dae281219fa248005c0450f215ac26ac17c10bf8501e0992141227f8119a28090cfe4340018d09d842f7d27f8122102f6a37791a7c06e3037993f585efa38391c1e86a0035101b900dea13240b270400424ea1140113c080e434f21a851a7c06a20355035bc206411820802876943b5a1c4c1c5c0712074f041f0205c40cc647c4f4425ac10051dbc8772438981c680e24072e039684208992c1005093c88ce0467849a86bf21b010d4006a306c701b38135c139a0ed2876b4389838b80ee607702199072e4398a1c4c0e340ede03bb111882f8215f115ee856b02b5045880bfa860a0c95059a091a134e82f8215f115ee856024910640191f05d80bdb072e48d721c4c0912421208028a6f42f824209097a097e0397239791cbe8713038a838b80e520eae075b038f80e4c075a038b01d54115e138b0205a12240ad6042c424d22bd90b56056009270b7f823c8462c24d429bd13bc04f2027a02a78153e054602a4815300efc4dfa09a818760f924c8218ee0cff49210bf7824ea29b90cfc85220291919f8330868b85372297814be468e136c86ab435006c984d789b7838a83bbc345c29b917be867e4315018ac0c5a07d04221822f90d5486ab469f01a800d9806c904e7a14e04dbc29b90cfc85e902f2033fd0a460632092101578587c1dc921ba442e0b481a120b3405f042be22bdd157e49220d02866002ef068b85df068b835106b48225895f8222829b917be867e4291017700a8684aa452f811ac19fe86320342213710c0a196617be867e4315818b02c94166891141ab50d461bc60802874d474fa1c4c0e300712039701cb022fe469e18ee2fde23761191094304018200a29b90efa079307bfa3df90f8407c403e401ec00f8607ca03e681e500978129942ca019180c8604520221822f90d5486ab4356a34f80d4006a3034f01ad80d7c06cc036d01b8c0e0c0e1e06bb01b080d920dbf038581bc4244212ed07c7a17080b8a05c407c723d3925103e7a0800849d453722f7d0cfc85b2096303e7925ae05ed45db8177019fe84a1431e0297c09d085934348212d508460c2e0ad3049d4537219f90bd205e502f20128519fe85240255218c8248404dc4587a1a11082804fc131d0400424ea29b90cfc92b207c721764171e05ed47a7217940bc811024885a128519fe841d0292012a908e0203a0cfc8cfe486ba3b791dbe8713038a81dcc0ef00eef0950817b50bb00bb7067fa1a3021b01a060cfc8cfe42f00179019fe86820340a19b4697c4a0c1f3c928d07a722e3c0b8a0f8e47c7a46ec21ae923a481187718200a4a141f1e85c207c7246ec23221199234f11024870910b82e202e380b940f8f47c723d3921c210b24394a1cb10e260718038903a7c91d449ac7a74100510dc0434081706aa4356234f80d4406b6035a11f188628401888e06b28200212751bbc86f04378a34f80d4406a3034f01ad80d6806ad024aa1259096404a1423502538903c420822fe42ca0bca40e61ffe0df603820188467743abc1d6e461a0c3817f6093a92360cfd0a6e4221813c0230415a82fec180c319c110808bc858e0b0b044208c10630032806848338818f8697c14903424100117be85550b3d05cc02be210050b9848b60bb40bb6233f074d474f21c4c1c5c077303b5922482be2460c0ac2102e0900203a1c5c3a7a117e8460444f0110410fe403e0c94902e0c930abe0af90a6e433f21a600d3233fe0d5486ad469f01a8c0e0c06f108f60bde82e891c0820021181117e881f0210880e835501ac88ec42f7d1ffe06dd06fb015cd0ae486000c41080e4210845e85ef217948e5429b90926849642888485853721b710dba86de469f01a880d4606b6035601bc00d6a0bde48f8a29f88df41275092c84954254012c8250c12750cfc85e502f2012850bba33fe14dc867e434c01a640a800542067fa1c190e128d3e035281aa80d6406b9024b21255093a88bf4230212c4129c1286189c06240bfb0401480d221bc80141c58205c1794250c17908d1c1b710dba8d3e035101ad80d5806f005ef246f82f741c65201646ee093a88bf48da8460838921c590e260e2e076f01dd4866412cc095212861d7e917b47170397c84143b7833e410050e5c8e5f4389838b80e520716024e211e4205c178c0bc4049d433f21770176e04a1467fa1ae50d4a1c26097829ba176e33fe2322049b48bfa12180e5c905a038983b7886641ca50e5a8713038d01dcc0ee443320b340561057b2461916ec2cfa19fc85e8217b068e19ff05f0457ba15f10ad84336093c849b424e21218829c1005093c875e475fa1d850e260e2e038d01ca41cbe0719024da127111de04790252a1218205c1a2429541a0c319c2bdd0af886494325218680c1417f60802876943b5a1c4c1c5c0712039701cac1d3c057c4205a4208083412720ed2876b4389838b80ebc077303b8107b838921c590e328713071701c681dbc077503b0907b838921c590e328713071701c681dbc077503b09118824ea19f90db886dd469f01a880d6c07060378044b017bc85ee45db01768094285e619ff049d4537212e812ec12860bc833fe121e12960802849e43b4a1dad0e260e2e038901cb80e5643c62062377e1a7c1c1a09702f3e0dd086a01bbf05f048698cfe8200a12790ee6877543bb21c4c1c5c071a039481c580e6243c60802849e476f21dc90e26071a038901cb80e5a43c60be0867d433e219b419bc10ed0bfb0401424f21d791d7e87614389838b80e340729072f81c640936849c4205a243c83f417c119fc860c032d81a050ee68713039481d34093685bc15ed07130ee7048902b58126d20482bde0e34048920450a6f429a82f3825cc1970345c17c10cfa867c432f105b833ea19f10cda0cde0340a196c2fec15802fec17c119fc867d433e219700cbc103c0d0304350437840b838981cb8841417c10cfa867c432f104485af216c11a1e2efe0cc005b145df01a28094a85330aa30af645bb0b5e8200a12790936849c4487823bc08f204a54205a397d1c5c1c5a0802849e42f8217a00e52872a4395a1cb10e260715071701c600e24071c075783adc0ed60e9f0205a192508f2056102cd02bd90ad405fd43048182c0b62841c42570bbf83b9a41690e26090f0394849b82dd0d2f824f229bd097a097e094b0476094b10390bdb056115ed104b19fd067d433e21970831c33f90ebc8ebf4389838b80ed20ede03ba8323d0cfa867c432e1049867f21da50ed68713071701d780ee607702087066d0d0305f042f401d481dbc059c433e218d419bc17f6093c877343bb21c4c0e3407290398903b847784a5824f21da50ed68713071701cb80e5640ee0cf890480349868182f8219f50cf8865b030c85fd833ea41001a1c1a060be0867d433e218240cd817f6094a88ef093905dc0943067e437501c1816dc85e219ff06360bfb0442094306a01b7f0d3e0d5507130e5305f0467f218d418dc40460bc612860c9490210c930454094b0dde469f06e3839621c6074fc1cb424dc17c119fc8c7e063f817f50c681a0618fc17f60be08c4f031285fd82f8233f90c948649431b031bc0bfa863e0d030400424ea1f100f90402a0e341d86101c84a14350a1a886b7c29bd19fc869b034e06818205a1d850e341c66

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 10909 15004 == neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| pos 84 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 10909 15004 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| pos 84 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b48 : f 48 = true) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 77, 79, 97, 168, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b39 b48 b84 b103
